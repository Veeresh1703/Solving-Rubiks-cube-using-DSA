// C++17 single-file starter project: Rubik's Cube Solver with IDA*
// ---------------------------------------------------------------
// What you get:
//  - Correct cubie-based model (corners+edges) with fast move application
//  - Parser for scrambles in Singmaster notation: e.g. "R U R' U' F2 ..."
//  - Heuristic: max of (corner twist, edge flip, UD-slice) via pruning tables
//  - IDA* search with iterative deepening; returns a solution for many scrambles
//  - Pretty printer for solutions
//
// Notes:
//  - This is an educational baseline. It can solve a lot of scrambles within a
//    reasonable depth, but not all (especially deep/"hard" ones). For a
//    production-grade solver, extend to a full two-phase (Kociemba) search.
//  - All 18 face turns are implemented (U/D/L/R/F/B with ', 2, and no suffix).
//
// Build:  g++ -O3 -std=c++17 -march=native cube_ida.cpp -o cube
// Run:    ./cube --scramble "R U R' U' F2 L D2 B' R2 U"
//         ./cube --random 25   (scramble with 25 random moves, then solve)
//
// ---------------------------------------------------------------
#include <bits/stdc++.h>
using namespace std;

// ------------------------- RNG -------------------------
static uint64_t splitmix64(uint64_t x){
    x += 0x9e3779b97f4a7c15ULL; x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL; return x ^ (x >> 31);
}

// ------------------------- Cube Model -------------------------
// Corner indices (cubie names):
// 0: UFR, 1: URB, 2: UBL, 3: ULF, 4: DFR, 5: DRB, 6: DBL, 7: DLF
// Edge indices:
// 0: UF, 1: UR, 2: UB, 3: UL, 4: FR, 5: BR, 6: BL, 7: FL,
// 8: DF, 9: DR, 10: DB, 11: DL

struct Cube {
    array<uint8_t,8> cp; // corner permutation
    array<uint8_t,8> co; // corner orientation (0..2)
    array<uint8_t,12> ep; // edge permutation
    array<uint8_t,12> eo; // edge orientation (0..1)

    Cube(){ setSolved(); }
    void setSolved(){
        iota(cp.begin(), cp.end(), 0);
        fill(co.begin(), co.end(), 0);
        iota(ep.begin(), ep.end(), 0);
        fill(eo.begin(), eo.end(), 0);
    }
    bool isSolved() const {
        for(int i=0;i<8;i++) if(cp[i]!=i || co[i]!=0) return false;
        for(int i=0;i<12;i++) if(ep[i]!=i || eo[i]!=0) return false;
        return true;
    }
};

// ------------- Move tables (per-face quarter-turn) -------------
// We'll build six base quarter-turns: U,R,F,D,L,B. From these we'll produce
// U2,U', etc by composition. Orientation deltas follow standard cubie model.

struct MoveTables {
    // After applying a quarter-turn face move m in [0..5], the cube transforms:
    // cp' = cperm[m][cp[i]] with orientation added by cdelta[m][i] (mod 3)
    array<array<uint8_t,8>,6> cperm{};  
    array<array<uint8_t,8>,6> cdelta{}; // 0,1,2 added to corner orientations
    array<array<uint8_t,12>,6> eperm{};
    array<array<uint8_t,12>,6> edelta{}; // 0/1 added to edge flips

    MoveTables(){
        // Initialize with identity, then set each face explicitly.
        for(int f=0; f<6; ++f){
            for(int i=0;i<8;i++){ cperm[f][i]=i; cdelta[f][i]=0; }
            for(int i=0;i<12;i++){ eperm[f][i]=i; edelta[f][i]=0; }
        }
        // U: cycle (0,1,2,3) corners and (0,1,2,3) edges, no orientation changes
        auto cyc4 = [&](auto &arr, int a,int b,int c,int d){
            auto t=arr[a]; arr[a]=arr[d]; arr[d]=arr[c]; arr[c]=arr[b]; arr[b]=t; };
        // We'll fill by mapping destination indices after a clockwise face turn.
        // Helper to set a 4-cycle on permutation table (clockwise): a->b->c->d->a
        auto cycle = [&](array<uint8_t,8>& p,int a,int b,int c,int d){
            uint8_t pa=p[a]; p[a]=p[d]; p[d]=p[c]; p[c]=p[b]; p[b]=pa; };
        auto cycleE = [&](array<uint8_t,12>& p,int a,int b,int c,int d){
            uint8_t pa=p[a]; p[a]=p[d]; p[d]=p[c]; p[c]=p[b]; p[b]=pa; };

        // U (0)
        cycle(cperm[0],0,1,2,3);
        cycleE(eperm[0],0,1,2,3);
        // D (3) — we'll index faces as U=0, R=1, F=2, D=3, L=4, B=5
        cycle(cperm[3],4,5,6,7);
        cycleE(eperm[3],8,9,10,11);
        // R (1): corners (0,1,5,4); edges (1,4,9,5)
        cycle(cperm[1],0,1,5,4);
        cycleE(eperm[1],1,4,9,5);
        // Corner orientation changes for R: affected corners twist: 0,1,5,4.
        // Rule: On R (and L) turns, corners on that face change orientation.
        // For R: add +2 to corners in positions 0 and 5; add +1 to 1 and 4.
        // (This convention matches a widely-used cubie model.)
        cdelta[1][0]=2; cdelta[1][1]=1; cdelta[1][5]=2; cdelta[1][4]=1;
        // Edges do not flip on R/L in this convention.

        // L (4): corners (2,3,7,6); edges (3,7,11,6)
        cycle(cperm[4],2,3,7,6);
        cycleE(eperm[4],3,7,11,6);
        cdelta[4][2]=2; cdelta[4][3]=1; cdelta[4][7]=2; cdelta[4][6]=1;

        // F (2): corners (0,3,7,4); edges (0,7,8,4)
        cycle(cperm[2],0,3,7,4);
        cycleE(eperm[2],0,7,8,4);
        // On F/B, corners twist; edges flip.
        cdelta[2][0]=1; cdelta[2][3]=2; cdelta[2][7]=1; cdelta[2][4]=2;
        edelta[2][0]=1; edelta[2][7]=1; edelta[2][8]=1; edelta[2][4]=1;

        // B (5): corners (1,2,6,5); edges (2,5,10,6)
        cycle(cperm[5],1,2,6,5);
        cycleE(eperm[5],2,5,10,6);
        cdelta[5][1]=1; cdelta[5][2]=2; cdelta[5][6]=1; cdelta[5][5]=2;
        edelta[5][2]=1; edelta[5][5]=1; edelta[5][10]=1; edelta[5][6]=1;
    }

    inline void applyQuarter(const int face, Cube &c) const {
        Cube t=c;
        // corners
        for(int i=0;i<8;i++){
            int j = cperm[face][i];
            c.cp[i] = t.cp[j];
            c.co[i] = (t.co[j] + cdelta[face][i]) % 3;
        }
        // edges
        for(int i=0;i<12;i++){
            int j = eperm[face][i];
            c.ep[i] = t.ep[j];
            c.eo[i] = (t.eo[j] + edelta[face][i]) & 1;
        }
    }

    inline void apply(const int move, Cube &c) const {
        // move in [0..17]: for face f = move/3, power p = move%3: 0=quarter,1=double,2=prime
        int f = move/3; int p = move%3;
        if(p==0){ applyQuarter(f,c); }
        else if(p==1){ applyQuarter(f,c); applyQuarter(f,c); }
        else { // prime: three quarters
            applyQuarter(f,c); applyQuarter(f,c); applyQuarter(f,c);
        }
    }
};

static const char* MOVE_NAMES[18] = {
    "U","U2","U'","R","R2","R'","F","F2","F'","D","D2","D'","L","L2","L'","B","B2","B'"
};

// ------------------------- Coordinates -------------------------
// Corner twist index [0..2186]
static int twistIndex(const Cube &c){
    int idx=0, mul=1;
    for(int i=0;i<7;i++){ idx += c.co[i]*mul; mul*=3; }
    return idx;
}
// Edge flip index [0..2047]
static int flipIndex(const Cube &c){
    int idx=0; for(int i=0;i<11;i++) idx = (idx<<1) | c.eo[i]; return idx; }
// UD-slice edge combination index [0..494]; we only track which 4 edges among 12 are in slice (4,5,6,7 are BL,FL,FR,BR). Here we use the classic
// convention: the UD-slice in Kociemba uses edges 4,5,6,7 as the slice set.
static int sliceIndex(const Cube &c){
    int x=0, r=0; // r = rank
    for(int i=0;i<12;i++){
        int isSlice = (c.ep[i]==4 || c.ep[i]==5 || c.ep[i]==6 || c.ep[i]==7);
        if(isSlice){ r++; x += (1 << (11-i)); }
    }
    // Map bitmask with exactly 4 bits to a rank 0..494.
    // Compute combinatorial number system index.
    int idx=0, ones=4;
    for(int i=0;i<12;i++){
        int bit = (x>>(11-i))&1;
        if(bit){ // choose this position for one of the 4 edges
            // add C(11-i, ones)
            int n = 11 - i; int k = ones;
            // compute C(n, k) quickly
            long long C=1; for(int j=1;j<=k;j++){ C = C*(n - k + j)/j; }
            idx += (int)C; ones--;
            if(ones==0) break;
        }
    }
    return idx;
}

// ------------------------- Heuristic tables -------------------------
struct Heuristic {
    // distance tables for three coordinates, using quarter-turn metric
    // -1 means unvisited; we BFS from solved coordinate.
    vector<int8_t> distTwist, distFlip, distSlice;
    // move tables for coords (coord -> after move)
    vector<array<int,18>> twistMove, flipMove, sliceMove;

    MoveTables mt;

    Heuristic(){
        buildMoveTables();
        buildDistances();
    }

    void buildMoveTables(){
        twistMove.assign(2187, {});
        flipMove.assign(2048, {});
        sliceMove.assign(495, {});

        // For each coord value, realize a canonical cube with that coord, apply moves, compute new coord.
        Cube base;
        for(int t=0;t<2187;t++){
            base.setSolved();
            int v=t; for(int i=0;i<7;i++){ base.co[i]=v%3; v/=3; } base.co[7]=(3 - accumulate(base.co.begin(), base.co.end()-1, 0)%3)%3;
            for(int m=0;m<18;m++){ Cube c=base; mt.apply(m,c); twistMove[t][m]=twistIndex(c); }
        }
        for(int f=0; f<2048; f++){
            base.setSolved();
            int v=f; for(int i=10;i>=0;i--){ base.eo[i]=v&1; v>>=1; } base.eo[11]=(accumulate(base.eo.begin(), base.eo.end()-1,0)&1)?1:0;
            for(int m=0;m<18;m++){ Cube c=base; mt.apply(m,c); flipMove[f][m]=flipIndex(c); }
        }
        // For slice index, we only care about which four edges are in the slice positions, regardless of order.
        // We'll construct all 495 combinations by combinatorial ranking/unranking.
        // To unrank: produce bitmask with 4 ones across 12 positions.
        auto unrank = [](int idx){
            array<int,12> pos{}; pos.fill(0);
            int ones=4;
            for(int i=0;i<12;i++){
                if(ones==0) break;
                // count C(11-i, ones)
                int n=11-i,k=ones; long long C=1; for(int j=1;j<=k;j++){ C=C*(n - k + j)/j; }
                if(idx>=C){ pos[i]=1; idx-=C; ones--; }
            }
            return pos;
        };
        // Map bitmask to sliceIndex by placing slice edges (IDs 4,5,6,7) into selected positions
        for(int s=0;s<495;s++){
            auto mask = unrank(s);
            Cube b; b.setSolved();
            // place slice edges (IDs 4,5,6,7) into the 1-bits in order 4,5,6,7; others as remaining IDs 0,1,2,3,8,9,10,11
            int sli[4]={4,5,6,7}; int si=0; vector<int> rest;
            for(int id: {0,1,2,3,8,9,10,11}) rest.push_back(id);
            int ri=0;
            for(int i=0;i<12;i++){
                if(mask[i]) b.ep[i]=sli[si++]; else b.ep[i]=rest[ri++];
            }
            for(int m=0;m<18;m++){ Cube c=b; mt.apply(m,c); sliceMove[s][m]=sliceIndex(c); }
        }
    }

    void buildDistances(){
        distTwist.assign(2187, -1); distFlip.assign(2048, -1); distSlice.assign(495, -1);
        auto bfs = [&](auto &moveTab, auto &dist){
            deque<int> q; dist[0]=0; q.push_back(0);
            while(!q.empty()){
                int u=q.front(); q.pop_front(); int du=dist[u];
                for(int m=0;m<18;m++){
                    int v = moveTab[u][m]; if(dist[v]==-1){ dist[v]=du+1; q.push_back(v);} }
            }
        };
        bfs(twistMove, distTwist);
        bfs(flipMove, distFlip);
        bfs(sliceMove, distSlice);
    }

    inline int h(const Cube &c) const {
        int t=distTwist[twistIndex(c)];
        int f=distFlip[flipIndex(c)];
        int s=distSlice[sliceIndex(c)];
        return max({t,f,s});
    }
};

// ------------------------- IDA* Solver -------------------------
struct Solver {
    MoveTables mt; Heuristic H; 
    vector<int> path; int nodes=0; int cutoffNodes=0;

    bool dfs(Cube &c, int depth, int bound, int lastFace){
        int d = H.h(c);
        if(d==0 && c.isSolved()) return true; // safeguard
        int f = depth + d;
        if(f>bound) return false;
        if(depth==bound){ if(c.isSolved()) return true; return false; }
        int lastF = lastFace;
        for(int move=0; move<18; ++move){
            int face = move/3; int pow = move%3; (void)pow;
            // Prune: avoid same face repetition and face inverses like U then U'
            if(face==lastF) continue;
            // Additional prune: avoid opposite face ping-pong rarely helps, keep simple.
            Cube nxt=c; mt.apply(move,nxt); nodes++;
            path.push_back(move);
            if(dfs(nxt, depth+1, bound, face)) return true;
            path.pop_back();
        }
        return false;
    }

    vector<int> solve(const Cube &start, int maxDepth=22){
        Cube c=start; path.clear(); nodes=0; cutoffNodes=0;
        int bound = H.h(c); if(bound<0) bound=0; bound = max(bound, 0);
        for(int b=bound; b<=maxDepth; ++b){
            Cube cc=c; if(dfs(cc,0,b,-1)) return path;
            cutoffNodes += nodes; nodes=0;
        }
        return {}; // fail
    }
};

// ------------------------- I/O helpers -------------------------
static map<string,int> moveByToken = {
    {"U",0},{"U2",1},{"U'",2},{"R",3},{"R2",4},{"R'",5},{"F",6},{"F2",7},{"F'",8},
    {"D",9},{"D2",10},{"D'",11},{"L",12},{"L2",13},{"L'",14},{"B",15},{"B2",16},{"B'",17}
};

static vector<int> parseMoves(const string &s){
    vector<int> seq; string t; 
    for(size_t i=0;i<s.size();){
        if(isspace((unsigned char)s[i])){ i++; continue; }
        char c=s[i++]; string tok; tok.push_back(c);
        if(i<s.size() && (s[i]=='2' || s[i]=='\'')) tok.push_back(s[i++]);
        auto it = moveByToken.find(tok);
        if(it==moveByToken.end()) throw runtime_error("Unknown token: "+tok);
        seq.push_back(it->second);
    }
    return seq;
}

static string stringify(const vector<int>& sol){
    string out; for(size_t i=0;i<sol.size();++i){ if(i) out.push_back(' '); out += MOVE_NAMES[sol[i]]; } return out; }

// Apply a sequence to a cube
static void applySeq(const MoveTables &mt, Cube &c, const vector<int>& seq){ for(int m: seq) mt.apply(m,c); }

// Random scramble of length n with no immediate face repeats
static vector<int> randomScramble(int n){
    uint64_t seed = chrono::high_resolution_clock::now().time_since_epoch().count();
    uint64_t s = splitmix64(seed);
    auto rng = [&](){ s = splitmix64(s); return (uint32_t)s; };
    vector<int> seq; int lastFace=-1;
    for(int i=0;i<n;i++){
        while(true){ int mv = (int)(rng()%18); int face=mv/3; if(face==lastFace) continue; seq.push_back(mv); lastFace=face; break; }
    }
    return seq;
}

// ------------------------- Main -------------------------
int main(int argc, char** argv){
    ios::sync_with_stdio(false); cin.tie(nullptr);

    string scrambleStr=""; int randomN=-1; int maxDepth=22;
    for(int i=1;i<argc;i++){
        string a=argv[i];
        if(a=="--scramble" && i+1<argc){ scrambleStr=argv[++i]; }
        else if(a=="--random" && i+1<argc){ randomN=stoi(argv[++i]); }
        else if(a=="--max-depth" && i+1<argc){ maxDepth=stoi(argv[++i]); }
        else if(a=="--help"){ cerr<<"Usage: ./cube [--scramble 'moves'] [--random N] [--max-depth D]\n"; return 0; }
    }

    MoveTables mt; Solver solver; 

    Cube c; c.setSolved();
    vector<int> scr;
    if(randomN>0){ scr = randomScramble(randomN); }
    else if(!scrambleStr.empty()){ scr = parseMoves(scrambleStr); }
    else { cerr<<"No scramble given. Example: --random 25\n"; return 0; }

    applySeq(mt, c, scr);
    cout << "Scramble: " << stringify(scr) << "\n";

    auto sol = solver.solve(c, maxDepth);
    if(sol.empty()){
        cout << "No solution found up to depth "<<maxDepth<<". Try increasing --max-depth or use a two-phase solver.\n";
        return 0;
    }
    cout << "Solution ("<<sol.size()<<"): " << stringify(sol) << "\n";
    // Verify
    Cube v=c; applySeq(mt, v, sol);
    cout << (v.isSolved()?"✅ Verified solved.":"❌ Not solved!") << "\n";
    return 0;
}
