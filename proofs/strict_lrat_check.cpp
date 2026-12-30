// strict_lrat_check: fail-closed checker for text LRAT proofs made only of RUP additions and deletions.
// usage: strict_lrat_check file.cnf < proof.lrat     exit 0 and "VERIFIED ..." only if every rule below holds, else exit 1 "REJECT ...".
//  R1 DIMACS: comment lines first, one header "p cnf V C" with V,C > 0, then exactly C zero-terminated clauses, one per line, nothing after.
//  R2 literals: canonical decimal integers, 1 <= |lit| <= V, no repeated or opposite literal inside a derived clause.
//  R3 addition ids: exactly C+1, C+2, ... with no gap and no reuse.
//  R4 deletions: line id equals the last addition id, every deleted id is live, listed once, and removed.
//  R5 hints: positive, smaller than the current id, live. Negative hints (RAT) are rejected, also after the conflict.
//  R6 RUP: hints in order, each clause must be unit (its literal is propagated) or falsified (conflict) under the negated clause.
//  R7 the proof must derive the empty clause.   R8 nothing may follow it except deletion lines.
//  R9 every line ends with the terminators "0 ... 0" and a newline. No blank lines, tabs, junk or truncated tail.
#include <cinttypes>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
typedef std::vector<int32_t> Clause;
static uint64_t line_no = 0; static const char* phase = "cnf";
[[noreturn]] static void die(const char* rule, const char* why) { printf("REJECT %s %s (%s line %" PRIu64 ")\n", rule, why, phase, line_no); fflush(stdout); exit(1); }
struct In {
  FILE* f; std::vector<char> b; size_t p = 0, n = 0; explicit In(FILE* g) : f(g), b(1 << 20) {}
  int peek() { if (p == n) { n = fread(b.data(), 1, b.size(), f); p = 0; if (!n) { if (ferror(f)) die("R9", "read error"); return -1; } } return (unsigned char)b[p]; }
  int get() { int c = peek(); if (c >= 0) p++; return c; }
  int64_t num(const char* rule) {                      // canonical integer, cursor left on the following byte
    bool neg = false; int c = get(); if (c == '-') { neg = true; c = get(); }
    if (c < '0' || c > '9') die(rule, "expected an integer");
    int64_t v = c - '0'; int d = 1; bool zero = c == '0';
    while ((c = peek()) >= '0' && c <= '9') { if (zero || ++d > 17) die(rule, "non-canonical integer"); v = 10 * v + (c - '0'); get(); }
    if (neg && !v) die(rule, "negative zero");
    return neg ? -v : v;
  }
  void sp(const char* rule) { if (get() != ' ') die(rule, "expected one space"); }
  void nl(const char* rule) { if (get() != '\n') die(rule, "expected end of line"); }
  void word(const char* w, const char* rule) { while (*w) if (get() != *w++) die(rule, "bad header"); }
};
int main(int argc, char** argv) {
  if (argc != 2) { puts("REJECT usage"); return 1; }
  FILE* cf = fopen(argv[1], "rb"); if (!cf) { puts("REJECT cannot open cnf"); return 1; }
  In c(cf); line_no = 1;
  while (c.peek() == 'c') { int ch; while ((ch = c.get()) != '\n') if (ch < 0) die("R1", "truncated comment"); line_no++; }
  c.word("p cnf ", "R1"); int64_t V = c.num("R1"); c.sp("R1"); int64_t C = c.num("R1"); c.nl("R1");
  if (V <= 0 || C <= 0 || V > 100000000 || C > 2000000000) die("R1", "bad header counts");
  std::vector<Clause> db(1); std::vector<uint8_t> live(1, 0);
  for (int64_t i = 0; i < C; i++) {
    line_no++; if (c.peek() < 0) die("R1", "fewer clauses than declared"); Clause k; int64_t x;
    while ((x = c.num("R1"))) { if (x > V || x < -V) die("R2", "cnf literal out of range"); k.push_back((int32_t)x); c.sp("R1"); }
    c.nl("R1"); db.push_back(std::move(k)); live.push_back(1);
  }
  line_no++; if (c.peek() >= 0) die("R1", "data after the declared clauses"); fclose(cf);
  In r(stdin); phase = "proof"; line_no = 0; std::vector<int8_t> val(V + 1, 0); std::vector<int32_t> trail;
  int64_t last = C, adds = 0, dels = 0, hints = 0, after = 0; bool empty = false;
  auto tv = [&](int32_t l) { return l > 0 ? val[l] : -val[-l]; };
  auto set = [&](int32_t l) { val[l > 0 ? l : -l] = l > 0 ? 1 : -1; trail.push_back(l > 0 ? l : -l); };
  while (r.peek() >= 0) {
    line_no++; int64_t id = r.num("R9"); r.sp("R9");
    if (r.peek() == 'd') {
      r.get(); if (id != last) die("R4", "deletion line id is not the last addition id");
      int64_t h, k = 0; r.sp("R9");
      while ((h = r.num("R4"))) { if (h < 0 || h > last || !live[h]) die("R4", "deleting a clause that is not live"); live[h] = 0; Clause().swap(db[h]); dels++; k++; r.sp("R9"); }
      if (!k) die("R4", "empty deletion"); r.nl("R9"); continue;
    }
    if (empty) die("R8", "addition after the empty clause");
    if (id != last + 1) die("R3", "addition id is not consecutive");
    Clause k; int64_t x;
    while ((x = r.num("R2"))) { if (x > V || x < -V) die("R2", "literal out of range"); if (tv((int32_t)x)) die("R2", "repeated or opposite literal"); k.push_back((int32_t)x); set(-(int32_t)x); r.sp("R9"); }
    r.sp("R9"); bool conflict = false; int64_t h;
    while ((h = r.num("R5"))) {
      if (h < 0) die("R5", "negative hint, RAT is not supported"); if (h >= id || !live[h]) die("R5", "hint is not a live earlier clause");
      hints++; r.sp("R9"); if (conflict) { after++; continue; }
      int32_t unit = 0; for (int32_t l : db[h]) { int t = tv(l); if (t < 0) continue; if (t > 0) die("R6", "hint clause already satisfied"); if (unit && unit != l) die("R6", "hint clause is not unit"); unit = l; }
      if (unit) set(unit); else conflict = true;
    }
    r.nl("R9"); if (!conflict) die("R6", "no conflict reached");
    for (int32_t v : trail) val[v] = 0; trail.clear();
    empty = k.empty(); db.push_back(std::move(k)); live.push_back(1); last = id; adds++;
  }
  if (!empty) die("R7", "empty clause never derived");
  printf("VERIFIED additions=%" PRId64 " deletions=%" PRId64 " hints=%" PRId64 " hints_after_conflict=%" PRId64 "\n", adds, dels, hints, after); return 0;
}
