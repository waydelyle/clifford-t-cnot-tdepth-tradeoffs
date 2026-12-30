// Exhaustive Hadamard-chain enumeration for a frozen signature (see flags.py for the rigidity lemma) with a certified T-depth floor per chain.
// The floor of a chain is the best sum, over disjoint segment windows, of the exact matroid-partition number of the labels that are only
// available inside the window (plain linear independence, so a relaxation). Input: same signature file as anneal. Output: histogram.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <random>
#include <unordered_map>
#include <vector>
#include <chrono>
#include <climits>
using namespace std; typedef uint64_t u64; typedef vector<u64> VS;
static int n, h, N, NT; static VS fin, lab, Qr; static inline int par(u64 x) { return __builtin_parityll(x); } static inline int hb(u64 x) { return 63 - __builtin_clzll(x); }
struct Sp { u64 p[64]; int d; Sp() : p{}, d(0) {} u64 red(u64 v) const { while (v) { int b = hb(v); if (!p[b]) return v; v ^= p[b]; } return 0; } bool add(u64 v) { v = red(v); if (!v) return false; p[hb(v)] = v; d++; return true; } VS basis() const { VS r; for (u64 x : p) if (x) r.push_back(x); return r; } };
static u64 qe(u64 e) { u64 r = 0; for (u64 x = e; x; x &= x - 1) r ^= Qr[__builtin_ctzll(x)]; return r; }
static VS nullspace(const VS& cons, u64 mask) {          // {e in mask : e.c = 0 for all c}
  vector<u64> rows; vector<int> piv; for (u64 c : cons) { c &= mask; for (size_t i = 0; i < rows.size(); i++) if (c >> piv[i] & 1) c ^= rows[i]; if (!c) continue; int b = hb(c); for (auto& r : rows) if (r >> b & 1) r ^= c; rows.push_back(c); piv.push_back(b); }
  u64 pm = 0; for (int b : piv) pm |= 1ull << b; VS out; for (int f = 0; f < N; f++) if ((mask >> f & 1) && !(pm >> f & 1)) { u64 e = 1ull << f; for (size_t i = 0; i < rows.size(); i++) if (rows[i] >> f & 1) e |= 1ull << piv[i]; out.push_back(e); } return out;
}
static unordered_map<u64, int> pcache;
static bool indep(const vector<int>& S, int skip, int extra) { Sp s; for (int x : S) if (x != skip && !s.add(lab[x])) return false; return extra < 0 || s.add(lab[extra]); }
static int partnum(u64 m) {                              // least number of independent sets covering the labels of m (matroid union, augmenting paths)
  if (!m) return 0; auto it = pcache.find(m); if (it != pcache.end()) return it->second; vector<int> E; for (u64 x = m; x; x &= x - 1) E.push_back(__builtin_ctzll(x)); Sp s; for (int e : E) s.add(lab[e]);
  for (int k = max<int>(1, (E.size() + s.d - 1) / s.d);; k++) { vector<vector<int>> L(k); bool all = true;
    for (int e0 : E) { map<int, int> prev; prev[e0] = -1; vector<int> q = {e0}; bool done = false; for (size_t i = 0; i < q.size() && !done; i++) { int e = q[i]; for (int j = 0; j < k && !done; j++) { if (count(L[j].begin(), L[j].end(), e)) continue; if (indep(L[j], -1, e)) { int cur = e, tgt = j; while (cur >= 0) { int src = -1; for (int z = 0; z < k; z++) if (count(L[z].begin(), L[z].end(), cur)) src = z; if (src >= 0) L[src].erase(find(L[src].begin(), L[src].end(), cur)); L[tgt].push_back(cur); tgt = src; cur = prev[cur]; } done = true; } else for (int f : L[j]) if (!prev.count(f) && indep(L[j], f, e)) { prev[f] = e; q.push_back(f); } } } if (!done) { all = false; break; } }
    if (all) return pcache[m] = k; }
}
static map<int, long long> hist; static map<vector<u64>, int> pats; static long long nodes = 0, chains = 0; static vector<Sp> V; static double limit; static chrono::steady_clock::time_point t0; static bool timeout_ = false; static int want = -1; static mt19937_64 rg; static long long budget = 0; // want >= 0: random sampling mode
// exact scheduling for a fixed multiset of layer segments (matroid union of the per-segment linear matroids), hill climbing over the multiset
static int fit(const vector<int>& a, const vector<int>& b, const vector<int>& segs, vector<vector<int>>& L) {
  int k = segs.size(), c = 0; L.assign(k, {}); vector<int> where(NT, -1);
  for (int e0 = 0; e0 < NT; e0++) { vector<int> prev(NT, -2); prev[e0] = -1; vector<int> q = {e0}; bool done = false;
    for (size_t i = 0; i < q.size() && !done; i++) { int e = q[i]; for (int j = 0; j < k && !done; j++) { if (segs[j] < a[e] || segs[j] > b[e] || where[e] == j) continue; Sp s; for (int f : L[j]) s.add(lab[f]);
        if (s.red(lab[e])) { int cur = e, tgt = j; while (cur >= 0) { int src = where[cur]; if (src >= 0) L[src].erase(find(L[src].begin(), L[src].end(), cur)); L[tgt].push_back(cur); where[cur] = tgt; tgt = src; cur = prev[cur]; } done = true; }
        else for (int f : L[j]) if (prev[f] == -2 && indep(L[j], f, e)) { prev[f] = e; q.push_back(f); } } }
    c += done; } return c;
}
static bool schedule(const vector<int>& a, const vector<int>& b, int D) {
  vector<int> ends = b; sort(ends.begin(), ends.end()); vector<int> s(D), z; for (int i = 0; i < D; i++) s[i] = ends[(2 * i + 1) * NT / (2 * D)]; vector<vector<int>> L, M; int cur = fit(a, b, s, L);
  for (int it = 0; it < 400 && cur < NT; it++) { z = s; for (int r = 1 + rg() % 2; r--;) { int i = rg() % D; if (rg() % 2) { int t = (int)z[i] + (rg() % 2 ? 1 : -1) * (int)(1 + rg() % 2); z[i] = max(0, min(h, t)); } else { int e = rg() % NT; z[i] = a[e] + rg() % (b[e] - a[e] + 1); } } int c = fit(a, b, z, M); if (c >= cur) { cur = c; s = z; L = M; } }
  if (cur < NT) return false; printf("SEGS"); for (int x : s) printf(" %d", x); puts(""); printf("LAYERS"); for (auto& l : L) { for (int e : l) printf(" %llu", (unsigned long long)lab[e]); printf(" ;"); } puts(""); return true;
}
static void leaf() {
  chains++; vector<int> a(NT, 99), b(NT, -1); for (int i = 0; i <= h; i++) for (int k = 0; k < NT; k++) if (!V[i].red(lab[k])) { a[k] = min(a[k], i); b[k] = i; }
  vector<u64> key; vector<vector<u64>> win(h + 1, vector<u64>(h + 1, 0)); for (int k = 0; k < NT; k++) { if (b[k] < 0) return; key.push_back(a[k] * 64 + b[k]); for (int i = 0; i <= a[k]; i++) for (int j = b[k]; j <= h; j++) win[i][j] |= 1ull << k; }
  auto it = pats.find(key); int D; if (it != pats.end()) D = it->second; else { vector<int> f(h + 2, 0); for (int j = 0; j <= h; j++) { f[j + 1] = f[j]; for (int i = 0; i <= j; i++) if (win[i][j]) f[j + 1] = max(f[j + 1], f[i] + partnum(win[i][j])); } D = f[h + 1]; pats[key] = D; } hist[D]++;
  if (want >= 0) { timeout_ = true; if (D <= want && schedule(a, b, want)) { printf("CHAIN %d", D); for (auto& s : V) for (u64 b : s.basis()) printf(" %llu", (unsigned long long)b); puts(""); } }
}
static void rec(int i, VS E, VS news) {
  nodes++; if (timeout_) return; if (!(nodes & 1023) && chrono::duration<double>(chrono::steady_clock::now() - t0).count() > limit) { timeout_ = true; return; }
  if (i == 0) { Sp s = V[0]; for (int j = 0; j < n; j++) if (s.red(1ull << j)) return; leaf(); return; }
  VS cons; for (int j = 0; j < n; j++) cons.push_back(1ull << j); for (u64 l : lab) { bool in = true; for (u64 x : E) if (par(l & x)) in = false; if (in && V[i].red(l)) cons.push_back(l); }
  VS cand = nullspace(cons, (1ull << N) - 1); Sp es; for (u64 x : E) es.add(x); VS fr; { Sp t = es; for (u64 c : cand) if (t.add(c)) fr.push_back(c); } VS VB = V[i].basis();
  if (want >= 0) { if (++budget > 3000) { timeout_ = true; return; } shuffle(fr.begin(), fr.end(), rg); }
  for (u64 m = 1; m < (1ull << fr.size()); m++) { u64 e = 0; for (u64 x = m; x; x &= x - 1) e ^= fr[__builtin_ctzll(x)];
    u64 f = 0; Sp W; for (u64 v : VB) if (par(v & e)) { if (!f) f = v; else W.add(v ^ f); } else W.add(v); if (!f) continue;
    VS E2 = E; E2.push_back(e); VS N2 = {f}; N2.insert(N2.end(), news.begin(), news.end()); u64 u = qe(e); for (int k = (int)N2.size() - 1; k >= 0; k--) if (par(u & E2[E2.size() - 1 - k])) u ^= N2[k];   // oldest functional first: the pairing is triangular
    for (u64 x : E2) if (par(u & x)) { puts("dual error"); exit(9); }
    if (!W.red(u)) continue; W.add(u); V[i - 1] = W; rec(i - 1, E2, N2); if (timeout_) return; }
}
int main(int c, char** v) {
  FILE* f = fopen(v[1], "r"); limit = c > 2 ? atof(v[2]) : 50; if (!f || fscanf(f, "%d %d %d", &n, &h, &NT) != 3) return 2; N = n + h; auto rd = [&](VS& a, int k) { for (int i = 0; i < k; i++) { unsigned long long x; if (fscanf(f, "%llu", &x) != 1) exit(2); a.push_back(x); } }; rd(fin, n); rd(lab, NT); int q; if (fscanf(f, "%d", &q) != 1) return 2; Qr.assign(N, 0); while (q--) { int a, b; if (fscanf(f, "%d %d", &a, &b) != 2) return 2; if (a != b) { Qr[a] ^= 1ull << b; Qr[b] ^= 1ull << a; } else if (a >= n) { Qr[a] ^= 1ull << a; } }
  V.resize(h + 1); for (u64 x : fin) V[h].add(x); if (V[h].d != n) return 3; t0 = chrono::steady_clock::now();
  if (c > 4) { want = atoi(v[3]); rg.seed(atoll(v[4])); while (chrono::duration<double>(chrono::steady_clock::now() - t0).count() < limit) { timeout_ = false; budget = 0; VS keep = V[h].basis(); rec(h, {}, {}); Sp z; for (u64 b : keep) z.add(b); V[h] = z; } for (auto& q : hist) printf("FLOOR %d %lld\n", q.first, q.second); return 0; }
  rec(h, {}, {});
  printf("{\"complete\": %s, \"wires\": %d, \"hadamards\": %d, \"odd_labels\": %d, \"nodes\": %lld, \"chains\": %lld, \"availability_patterns\": %zu, \"seconds\": %.1f, \"floor_histogram\": {", timeout_ ? "false" : "true", n, h, NT, nodes, chains, pats.size(), chrono::duration<double>(chrono::steady_clock::now() - t0).count()); bool first = true; for (auto& x : hist) { printf("%s\"%d\": %lld", first ? "" : ", ", x.first, x.second); first = false; } puts("}}");
}
