// Standalone Exact Z[1/2, omega_8] Full-Unitary Clifford+T Verifier.
// Strict OpenQASM 2.0 & Feynman .qc parsers.
// Single-threaded, zero floating-point arithmetic, 128-bit exact dyadic cyclotomics.

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

namespace {

using i128 = __int128_t;
using u128 = __uint128_t;

constexpr i128 MAX_SAFE_COEFF = (static_cast<i128>(1) << 114);

inline u128 abs_u128(i128 x) {
    return x < 0 ? static_cast<u128>(-(x + 1)) + 1 : static_cast<u128>(x);
}

inline void check_safe(i128 x) {
    if (x > MAX_SAFE_COEFF || x < -MAX_SAFE_COEFF) {
        throw std::overflow_error("INT128_OVERFLOW_GUARD_TRIGGERED");
    }
}

// Element of Z[omega_8], where omega_8 = exp(i*pi/4), omega_8^4 = -1.
// Basis: {1, w, w^2, w^3}.
struct Cyc {
    i128 c0 = 0, c1 = 0, c2 = 0, c3 = 0;

    inline bool is_zero() const {
        return (c0 | c1 | c2 | c3) == 0;
    }
    inline bool operator==(const Cyc& o) const {
        return c0 == o.c0 && c1 == o.c1 && c2 == o.c2 && c3 == o.c3;
    }
    inline Cyc operator-() const {
        return {-c0, -c1, -c2, -c3};
    }
    inline Cyc operator+(const Cyc& o) const {
        Cyc r{c0 + o.c0, c1 + o.c1, c2 + o.c2, c3 + o.c3};
        check_safe(r.c0); check_safe(r.c1); check_safe(r.c2); check_safe(r.c3);
        return r;
    }
    inline Cyc operator-(const Cyc& o) const {
        Cyc r{c0 - o.c0, c1 - o.c1, c2 - o.c2, c3 - o.c3};
        check_safe(r.c0); check_safe(r.c1); check_safe(r.c2); check_safe(r.c3);
        return r;
    }
    // Multiply by w
    inline Cyc mul_w() const {
        return {-c3, c0, c1, c2};
    }
    // Multiply by w^-1 = -w^3
    inline Cyc mul_winv() const {
        return {c1, c2, c3, -c0};
    }
    // Multiply by w^2 = i
    inline Cyc mul_i() const {
        return {-c2, -c3, c0, c1};
    }
    // Multiply by -w^2 = -i
    inline Cyc mul_negi() const {
        return {c2, c3, -c0, -c1};
    }
    // Multiply by (w - w^3) = sqrt(2), so dividing by 2 gives 1/sqrt(2)
    inline Cyc mul_sqrt2() const {
        Cyc r{c1 - c3, c0 + c2, c1 + c3, c2 - c0};
        check_safe(r.c0); check_safe(r.c1); check_safe(r.c2); check_safe(r.c3);
        return r;
    }
    inline Cyc mul_w_pow(int p) const {
        p = ((p % 8) + 8) % 8;
        Cyc cur = *this;
        for (int k = 0; k < p; ++k) cur = cur.mul_w();
        return cur;
    }
};

struct Entry {
    uint32_t idx;
    Cyc a;
    inline bool operator==(const Entry& o) const {
        return idx == o.idx && a == o.a;
    }
};

enum class Op : uint8_t {
    H, T, TDG, S, SDG, X, Y, Z, CX, CCX, CCZ
};

struct Gate {
    Op op;
    uint8_t q0 = 0, q1 = 0, q2 = 0;
};

struct Circuit {
    int n = 0;
    std::vector<Gate> gates;
};

struct Metrics {
    int cx = 0;
    int t_pos = 0;
    int tdg = 0;
    int t_total = 0;
    int h = 0;
    int s_pos = 0;
    int sdg = 0;
    int s_total = 0;
    int x = 0;
    int y = 0;
    int z = 0;
    int total_gates = 0;
    int td_dag = 0;
    int asap_depth = 0;
    int cx_depth = 0;
};

std::string trim(const std::string& s) {
    size_t b = 0;
    while (b < s.size() && std::isspace(static_cast<unsigned char>(s[b]))) ++b;
    size_t e = s.size();
    while (e > b && std::isspace(static_cast<unsigned char>(s[e - 1]))) --e;
    return s.substr(b, e - b);
}

int parse_reg_idx(const std::string& tok, const std::string& expected_reg, int n) {
    std::string t = trim(tok);
    auto lb = t.find('[');
    auto rb = t.find(']');
    if (lb == std::string::npos || rb == std::string::npos || rb != t.size() - 1 || lb == 0 || rb <= lb + 1) {
        throw std::runtime_error("PARSE_ERROR: Malformed qubit operand '" + t + "'");
    }
    std::string rname = trim(t.substr(0, lb));
    if (rname != expected_reg) {
        throw std::runtime_error("PARSE_ERROR: Undeclared register '" + rname + "' (expected '" + expected_reg + "')");
    }
    std::string num_s = trim(t.substr(lb + 1, rb - lb - 1));
    if (num_s.empty()) {
        throw std::runtime_error("PARSE_ERROR: Empty qubit index in '" + t + "'");
    }
    for (char ch : num_s) {
        if (!std::isdigit(static_cast<unsigned char>(ch))) {
            throw std::runtime_error("PARSE_ERROR: Non-integer qubit index '" + num_s + "'");
        }
    }
    int idx = std::stoi(num_s);
    if (idx < 0 || idx >= n) {
        throw std::runtime_error("PARSE_ERROR: Qubit index " + std::to_string(idx) + " out of range [0," + std::to_string(n) + ")");
    }
    return idx;
}

std::vector<std::string> split_commas(const std::string& s) {
    std::vector<std::string> parts;
    size_t start = 0;
    while (true) {
        size_t pos = s.find(',', start);
        if (pos == std::string::npos) {
            parts.push_back(trim(s.substr(start)));
            break;
        }
        parts.push_back(trim(s.substr(start, pos - start)));
        start = pos + 1;
    }
    return parts;
}

Circuit parse_qasm(const std::string& path, bool strict_candidate) {
    std::ifstream in(path);
    if (!in) throw std::runtime_error("IO_ERROR: Cannot open " + path);

    std::string content, line;
    while (std::getline(in, line)) {
        auto cm = line.find("//");
        if (cm != std::string::npos) line = line.substr(0, cm);
        content += line;
        content.push_back('\n');
    }

    // Split on ';' while checking there is no non-whitespace after final ';'
    std::vector<std::string> stmts;
    size_t start = 0;
    while (start < content.size()) {
        size_t semi = content.find(';', start);
        if (semi == std::string::npos) {
            std::string rem = trim(content.substr(start));
            if (!rem.empty()) {
                throw std::runtime_error("PARSE_ERROR: Trailing text without semicolon: '" + rem + "'");
            }
            break;
        }
        std::string stmt = trim(content.substr(start, semi - start));
        if (!stmt.empty()) stmts.push_back(stmt);
        start = semi + 1;
    }

    Circuit circ;
    bool seen_header = false;
    bool seen_qreg = false;
    std::string reg_name;

    for (const auto& stmt : stmts) {
        // Extract first whitespace-delimited token
        size_t sp = 0;
        while (sp < stmt.size() && !std::isspace(static_cast<unsigned char>(stmt[sp]))) ++sp;
        std::string kw = stmt.substr(0, sp);
        std::string rest = trim(stmt.substr(sp));

        if (kw == "OPENQASM") {
            if (seen_header) throw std::runtime_error("PARSE_ERROR: Duplicate OPENQASM header");
            if (rest != "2.0") throw std::runtime_error("PARSE_ERROR: Unsupported OPENQASM version '" + rest + "'");
            seen_header = true;
            continue;
        }
        if (kw == "include") {
            if (rest != "\"qelib1.inc\"") {
                throw std::runtime_error("PARSE_ERROR: Disallowed include '" + rest + "'");
            }
            continue;
        }
        if (kw == "qreg") {
            if (seen_qreg) throw std::runtime_error("PARSE_ERROR: Multiple qreg declarations forbidden");
            auto lb = rest.find('[');
            auto rb = rest.find(']');
            if (lb == std::string::npos || rb == std::string::npos || rb != rest.size() - 1 || lb == 0 || rb <= lb + 1) {
                throw std::runtime_error("PARSE_ERROR: Malformed qreg '" + rest + "'");
            }
            reg_name = trim(rest.substr(0, lb));
            std::string sz_s = trim(rest.substr(lb + 1, rb - lb - 1));
            for (char ch : sz_s) {
                if (!std::isdigit(static_cast<unsigned char>(ch))) {
                    throw std::runtime_error("PARSE_ERROR: Non-integer qreg size '" + sz_s + "'");
                }
            }
            circ.n = std::stoi(sz_s);
            if (circ.n <= 0 || circ.n > 24) {
                throw std::runtime_error("PARSE_ERROR: Invalid qubit count " + std::to_string(circ.n));
            }
            seen_qreg = true;
            continue;
        }
        if (kw == "creg" || kw == "measure" || kw == "reset" || kw == "barrier" ||
            kw == "gate" || kw == "opaque" || kw == "if") {
            throw std::runtime_error("PARSE_ERROR: Forbidden QASM construct '" + kw + "'");
        }
        if (!seen_qreg) {
            throw std::runtime_error("PARSE_ERROR: Gate '" + kw + "' before qreg declaration");
        }

        auto args = split_commas(rest);
        auto check_arity = [&](size_t expected) {
            if (args.size() != expected) {
                throw std::runtime_error("PARSE_ERROR: Gate '" + kw + "' expects " + std::to_string(expected) +
                                         " operands, got " + std::to_string(args.size()));
            }
        };

        if (kw == "h" || kw == "t" || kw == "tdg" || kw == "s" || kw == "sdg" ||
            kw == "x" || kw == "y" || kw == "z") {
            check_arity(1);
            int q0 = parse_reg_idx(args[0], reg_name, circ.n);
            Op op = Op::H;
            if (kw == "h") op = Op::H;
            else if (kw == "t") op = Op::T;
            else if (kw == "tdg") op = Op::TDG;
            else if (kw == "s") op = Op::S;
            else if (kw == "sdg") op = Op::SDG;
            else if (kw == "x") op = Op::X;
            else if (kw == "y") op = Op::Y;
            else if (kw == "z") op = Op::Z;
            circ.gates.push_back({op, static_cast<uint8_t>(q0), 0, 0});
        } else if (kw == "cx") {
            check_arity(2);
            int q0 = parse_reg_idx(args[0], reg_name, circ.n);
            int q1 = parse_reg_idx(args[1], reg_name, circ.n);
            if (q0 == q1) throw std::runtime_error("PARSE_ERROR: Duplicate qubit operand in cx");
            circ.gates.push_back({Op::CX, static_cast<uint8_t>(q0), static_cast<uint8_t>(q1), 0});
        } else if (!strict_candidate && kw == "ccx") {
            check_arity(3);
            int q0 = parse_reg_idx(args[0], reg_name, circ.n);
            int q1 = parse_reg_idx(args[1], reg_name, circ.n);
            int q2 = parse_reg_idx(args[2], reg_name, circ.n);
            if (q0 == q1 || q0 == q2 || q1 == q2) {
                throw std::runtime_error("PARSE_ERROR: Duplicate qubit operand in ccx");
            }
            circ.gates.push_back({Op::CCX, static_cast<uint8_t>(q0), static_cast<uint8_t>(q1), static_cast<uint8_t>(q2)});
        } else {
            throw std::runtime_error("PARSE_ERROR: Disallowed/unknown gate '" + kw + "'");
        }
    }

    if (!seen_header) throw std::runtime_error("PARSE_ERROR: Missing OPENQASM 2.0 header");
    if (!seen_qreg) throw std::runtime_error("PARSE_ERROR: Missing qreg declaration");
    return circ;
}

Circuit parse_qc(const std::string& path) {
    std::ifstream in(path);
    if (!in) throw std::runtime_error("IO_ERROR: Cannot open " + path);

    Circuit circ;
    std::unordered_map<std::string, int> var_map;
    bool in_body = false;
    std::string line;

    while (std::getline(in, line)) {
        auto cm = line.find('#');
        if (cm != std::string::npos) line = line.substr(0, cm);
        std::string s = trim(line);
        if (s.empty()) continue;

        if (!in_body) {
            if (s == "BEGIN") {
                in_body = true;
                continue;
            }
            std::istringstream iss(s);
            std::string tag;
            iss >> tag;
            if (tag == ".v") {
                std::string v;
                int idx = 0;
                while (iss >> v) {
                    if (var_map.count(v)) throw std::runtime_error("QC_PARSE_ERROR: Duplicate var " + v);
                    var_map[v] = idx++;
                }
                circ.n = idx;
            }
            continue;
        }
        if (s == "END") {
            in_body = false;
            break;
        }

        std::istringstream iss(s);
        std::string op;
        iss >> op;
        std::vector<int> qs;
        std::string v;
        while (iss >> v) {
            auto it = var_map.find(v);
            if (it == var_map.end()) throw std::runtime_error("QC_PARSE_ERROR: Unknown var '" + v + "'");
            qs.push_back(it->second);
        }

        auto check_distinct = [&]() {
            for (size_t i = 0; i < qs.size(); ++i)
                for (size_t j = i + 1; j < qs.size(); ++j)
                    if (qs[i] == qs[j]) throw std::runtime_error("QC_PARSE_ERROR: Duplicate operand in " + op);
        };
        check_distinct();

        if (op == "H" && qs.size() == 1) {
            circ.gates.push_back({Op::H, static_cast<uint8_t>(qs[0]), 0, 0});
        } else if ((op == "X" || op == "tof") && qs.size() == 1) {
            circ.gates.push_back({Op::X, static_cast<uint8_t>(qs[0]), 0, 0});
        } else if (op == "Y" && qs.size() == 1) {
            circ.gates.push_back({Op::Y, static_cast<uint8_t>(qs[0]), 0, 0});
        } else if (op == "Z" && qs.size() == 1) {
            circ.gates.push_back({Op::Z, static_cast<uint8_t>(qs[0]), 0, 0});
        } else if ((op == "Z" || op == "Zd") && qs.size() == 3) {
            circ.gates.push_back({Op::CCZ, static_cast<uint8_t>(qs[0]), static_cast<uint8_t>(qs[1]), static_cast<uint8_t>(qs[2])});
        } else if ((op == "tof" || op == "cnot") && qs.size() == 2) {
            circ.gates.push_back({Op::CX, static_cast<uint8_t>(qs[0]), static_cast<uint8_t>(qs[1]), 0});
        } else if (op == "tof" && qs.size() == 3) {
            circ.gates.push_back({Op::CCX, static_cast<uint8_t>(qs[0]), static_cast<uint8_t>(qs[1]), static_cast<uint8_t>(qs[2])});
        } else if ((op == "T") && qs.size() == 1) {
            circ.gates.push_back({Op::T, static_cast<uint8_t>(qs[0]), 0, 0});
        } else if ((op == "T*" || op == "Td") && qs.size() == 1) {
            circ.gates.push_back({Op::TDG, static_cast<uint8_t>(qs[0]), 0, 0});
        } else if ((op == "S" || op == "P") && qs.size() == 1) {
            circ.gates.push_back({Op::S, static_cast<uint8_t>(qs[0]), 0, 0});
        } else if ((op == "S*" || op == "P*" || op == "Sd" || op == "Pd") && qs.size() == 1) {
            circ.gates.push_back({Op::SDG, static_cast<uint8_t>(qs[0]), 0, 0});
        } else {
            throw std::runtime_error("QC_PARSE_ERROR: Unsupported gate '" + op + "' arity " + std::to_string(qs.size()));
        }
    }

    if (circ.n <= 0) throw std::runtime_error("QC_PARSE_ERROR: No variables declared");
    return circ;
}

Metrics compute_metrics(const Circuit& c) {
    Metrics m;
    std::vector<int> t_dep(c.n, 0);
    std::vector<int> asap(c.n, 0);
    std::vector<int> cxd(c.n, 0);

    for (const auto& g : c.gates) {
        m.total_gates++;
        switch (g.op) {
            case Op::CX: {
                m.cx++;
                int tm = std::max(t_dep[g.q0], t_dep[g.q1]);
                t_dep[g.q0] = t_dep[g.q1] = tm;
                int am = std::max(asap[g.q0], asap[g.q1]) + 1;
                asap[g.q0] = asap[g.q1] = am;
                int cm = std::max(cxd[g.q0], cxd[g.q1]) + 1;
                cxd[g.q0] = cxd[g.q1] = cm;
                break;
            }
            case Op::T:
                m.t_pos++; m.t_total++;
                t_dep[g.q0] += 1;
                asap[g.q0] += 1;
                break;
            case Op::TDG:
                m.tdg++; m.t_total++;
                t_dep[g.q0] += 1;
                asap[g.q0] += 1;
                break;
            case Op::H:
                m.h++;
                asap[g.q0] += 1;
                break;
            case Op::S:
                m.s_pos++; m.s_total++;
                asap[g.q0] += 1;
                break;
            case Op::SDG:
                m.sdg++; m.s_total++;
                asap[g.q0] += 1;
                break;
            case Op::X:
                m.x++;
                asap[g.q0] += 1;
                break;
            case Op::Y:
                m.y++;
                asap[g.q0] += 1;
                break;
            case Op::Z:
                m.z++;
                asap[g.q0] += 1;
                break;
            default:
                throw std::runtime_error("METRICS_ERROR: Non-primitive gate in candidate circuit");
        }
    }

    for (int i = 0; i < c.n; ++i) {
        if (t_dep[i] > m.td_dag) m.td_dag = t_dep[i];
        if (asap[i] > m.asap_depth) m.asap_depth = asap[i];
        if (cxd[i] > m.cx_depth) m.cx_depth = cxd[i];
    }
    return m;
}

struct Simulator {
    std::vector<Entry> vec;
    std::vector<Entry> l0, l1, out0, out1;
    int shift = 0;
    bool sorted = true;
    size_t max_nnz = 1;

    Simulator() {
        vec.reserve(1024);
        l0.reserve(512);
        l1.reserve(512);
        out0.reserve(512);
        out1.reserve(512);
    }

    void reduce_shift() {
        if (vec.empty()) {
            shift = 0;
            return;
        }
        u128 mask = 0;
        for (const auto& e : vec) {
            mask |= abs_u128(e.a.c0);
            mask |= abs_u128(e.a.c1);
            mask |= abs_u128(e.a.c2);
            mask |= abs_u128(e.a.c3);
            if (mask & 1u) return;
        }
        if (mask == 0) {
            vec.clear();
            shift = 0;
            return;
        }
        int tz = 0;
        uint64_t lo = static_cast<uint64_t>(mask);
        if (lo != 0) {
            tz = __builtin_ctzll(lo);
        } else {
            uint64_t hi = static_cast<uint64_t>(mask >> 64);
            tz = 64 + __builtin_ctzll(hi);
        }
        if (tz > 0) {
            for (auto& e : vec) {
                e.a.c0 >>= tz;
                e.a.c1 >>= tz;
                e.a.c2 >>= tz;
                e.a.c3 >>= tz;
            }
            shift -= tz;
        }
    }

    inline void ensure_sorted() {
        if (!sorted) {
            if (vec.size() > 1) {
                std::sort(vec.begin(), vec.end(),
                          [](const Entry& a, const Entry& b) { return a.idx < b.idx; });
            }
            sorted = true;
        }
    }

    void apply_h(uint8_t q) {
        ensure_sorted();
        const uint32_t bit = 1u << q;
        l0.clear();
        l1.clear();
        for (const auto& e : vec) {
            if (e.idx & bit) l1.push_back(e);
            else l0.push_back(e);
        }
        out0.clear();
        out1.clear();
        size_t i = 0, j = 0;
        const size_t n0 = l0.size(), n1 = l1.size();
        while (i < n0 || j < n1) {
            uint32_t x0 = (i < n0) ? l0[i].idx : UINT32_MAX;
            uint32_t x1b = (j < n1) ? (l1[j].idx ^ bit) : UINT32_MAX;
            if (x0 == x1b) {
                Cyc a0 = l0[i].a;
                Cyc a1 = l1[j].a;
                Cyc s0 = (a0 + a1).mul_sqrt2();
                Cyc s1 = (a0 - a1).mul_sqrt2();
                if (!s0.is_zero()) out0.push_back({x0, s0});
                if (!s1.is_zero()) out1.push_back({x0 | bit, s1});
                ++i; ++j;
            } else if (x0 < x1b) {
                Cyc s = l0[i].a.mul_sqrt2();
                out0.push_back({x0, s});
                out1.push_back({x0 | bit, s});
                ++i;
            } else {
                Cyc s = l1[j].a.mul_sqrt2();
                out0.push_back({x1b, s});
                out1.push_back({x1b | bit, -s});
                ++j;
            }
        }
        vec.clear();
        vec.resize(out0.size() + out1.size());
        std::merge(out0.begin(), out0.end(), out1.begin(), out1.end(), vec.begin(),
                   [](const Entry& a, const Entry& b) { return a.idx < b.idx; });
        sorted = true;
        shift += 1;
        if (shift >= 8) reduce_shift();
        if (vec.size() > max_nnz) max_nnz = vec.size();
    }

    void run_basis(const Circuit& c, uint32_t basis_x) {
        vec.clear();
        vec.push_back({basis_x, {1, 0, 0, 0}});
        shift = 0;
        sorted = true;
        for (const auto& g : c.gates) {
            switch (g.op) {
                case Op::H:
                    apply_h(g.q0);
                    break;
                case Op::T: {
                    const uint32_t b = 1u << g.q0;
                    for (auto& e : vec) if (e.idx & b) e.a = e.a.mul_w();
                    break;
                }
                case Op::TDG: {
                    const uint32_t b = 1u << g.q0;
                    for (auto& e : vec) if (e.idx & b) e.a = e.a.mul_winv();
                    break;
                }
                case Op::S: {
                    const uint32_t b = 1u << g.q0;
                    for (auto& e : vec) if (e.idx & b) e.a = e.a.mul_i();
                    break;
                }
                case Op::SDG: {
                    const uint32_t b = 1u << g.q0;
                    for (auto& e : vec) if (e.idx & b) e.a = e.a.mul_negi();
                    break;
                }
                case Op::Z: {
                    const uint32_t b = 1u << g.q0;
                    for (auto& e : vec) if (e.idx & b) e.a = -e.a;
                    break;
                }
                case Op::X: {
                    const uint32_t b = 1u << g.q0;
                    for (auto& e : vec) e.idx ^= b;
                    sorted = false;
                    break;
                }
                case Op::Y: {
                    const uint32_t b = 1u << g.q0;
                    for (auto& e : vec) {
                        if (e.idx & b) e.a = e.a.mul_negi();
                        else e.a = e.a.mul_i();
                        e.idx ^= b;
                    }
                    sorted = false;
                    break;
                }
                case Op::CX: {
                    const uint32_t bc = 1u << g.q0;
                    const uint32_t bt = 1u << g.q1;
                    for (auto& e : vec) if (e.idx & bc) e.idx ^= bt;
                    sorted = false;
                    break;
                }
                case Op::CCX: {
                    const uint32_t b1 = 1u << g.q0;
                    const uint32_t b2 = 1u << g.q1;
                    const uint32_t bt = 1u << g.q2;
                    const uint32_t mask = b1 | b2;
                    for (auto& e : vec) if ((e.idx & mask) == mask) e.idx ^= bt;
                    sorted = false;
                    break;
                }
                case Op::CCZ: {
                    const uint32_t mask = (1u << g.q0) | (1u << g.q1) | (1u << g.q2);
                    for (auto& e : vec) if ((e.idx & mask) == mask) e.a = -e.a;
                    break;
                }
            }
        }
        ensure_sorted();
        reduce_shift();
    }
};

struct RefTable {
    int n = 0;
    std::vector<Entry> pool;
    std::vector<uint32_t> offsets;
    std::vector<int> shifts;
};

int check_phase_ratio(const std::vector<Entry>& cand, int c_shift,
                      const Entry* ref_ptr, size_t ref_len, int r_shift) {
    if (cand.size() != ref_len || c_shift != r_shift) return -1;
    for (size_t i = 0; i < ref_len; ++i) {
        if (cand[i].idx != ref_ptr[i].idx) return -1;
    }
    for (int p = 0; p < 8; ++p) {
        bool ok = true;
        for (size_t i = 0; i < ref_len; ++i) {
            if (!(cand[i].a == ref_ptr[i].a.mul_w_pow(p))) {
                ok = false;
                break;
            }
        }
        if (ok) return p;
    }
    return -1;
}

RefTable build_and_crosscheck_ref(const Circuit& qc, const Circuit* qasm_ref) {
    if (qasm_ref && qc.n != qasm_ref->n) {
        throw std::runtime_error("REF_WIDTH_MISMATCH");
    }
    const uint32_t cols = 1u << qc.n;
    RefTable tbl;
    tbl.n = qc.n;
    tbl.offsets.resize(cols + 1);
    tbl.shifts.resize(cols);
    tbl.pool.reserve(cols);

    Simulator sim_qc, sim_qasm;
    for (uint32_t x = 0; x < cols; ++x) {
        sim_qc.run_basis(qc, x);
        if (qasm_ref) {
            sim_qasm.run_basis(*qasm_ref, x);
            if (sim_qc.shift != sim_qasm.shift || sim_qc.vec != sim_qasm.vec) {
                throw std::runtime_error("REF_QC_QASM_MISMATCH at col " + std::to_string(x));
            }
        }
        tbl.offsets[x] = static_cast<uint32_t>(tbl.pool.size());
        tbl.shifts[x] = sim_qc.shift;
        tbl.pool.insert(tbl.pool.end(), sim_qc.vec.begin(), sim_qc.vec.end());
    }
    tbl.offsets[cols] = static_cast<uint32_t>(tbl.pool.size());
    return tbl;
}

struct VerifyResult {
    bool ok = false;
    std::string status;
    std::string detail;
    int width = 0;
    uint32_t cols_checked = 0;
    size_t max_nnz = 0;
    double elapsed_s = 0.0;
    Metrics metrics;
};

VerifyResult verify_candidate(const RefTable& ref, const std::string& cand_path) {
    VerifyResult res;
    auto t0 = std::chrono::steady_clock::now();
    try {
        Circuit cand = parse_qasm(cand_path, true);
        res.width = cand.n;
        if (cand.n != ref.n) {
            res.status = "WIDTH_MISMATCH";
            res.detail = "candidate=" + std::to_string(cand.n) + " ref=" + std::to_string(ref.n);
            return res;
        }
        res.metrics = compute_metrics(cand);
        const uint32_t cols = 1u << ref.n;
        Simulator sim;
        int first_phase = -1;
        bool uniform_nonunit_phase = true;

        for (uint32_t x = 0; x < cols; ++x) {
            sim.run_basis(cand, x);
            const uint32_t off = ref.offsets[x];
            const size_t len = ref.offsets[x + 1] - off;
            const Entry* rptr = ref.pool.data() + off;
            const int rsh = ref.shifts[x];

            bool exact_eq = (sim.shift == rsh && sim.vec.size() == len);
            if (exact_eq) {
                for (size_t i = 0; i < len; ++i) {
                    if (!(sim.vec[i] == rptr[i])) {
                        exact_eq = false;
                        break;
                    }
                }
            }
            if (!exact_eq) {
                int p = check_phase_ratio(sim.vec, sim.shift, rptr, len, rsh);
                if (x == 0 && p > 0) {
                    // Check whether all remaining columns have the same global phase w^p
                    first_phase = p;
                    for (uint32_t y = 1; y < cols; ++y) {
                        sim.run_basis(cand, y);
                        const uint32_t o2 = ref.offsets[y];
                        const size_t l2 = ref.offsets[y + 1] - o2;
                        int p2 = check_phase_ratio(sim.vec, sim.shift, ref.pool.data() + o2, l2, ref.shifts[y]);
                        if (p2 != first_phase) {
                            uniform_nonunit_phase = false;
                            res.status = "RELATIVE_PHASE_OR_UNITARY_MISMATCH";
                            res.detail = "col 0 phase w^" + std::to_string(first_phase) + ", col " + std::to_string(y) + " differs";
                            res.cols_checked = y + 1;
                            return res;
                        }
                    }
                    if (uniform_nonunit_phase) {
                        res.status = "GLOBAL_PHASE_MISMATCH";
                        res.detail = "uniform global phase w^" + std::to_string(first_phase) + " (required w^0 = +1)";
                        res.cols_checked = cols;
                        return res;
                    }
                }
                if (p > 0) {
                    res.status = "RELATIVE_PHASE_MISMATCH";
                    res.detail = "col " + std::to_string(x) + " has phase w^" + std::to_string(p) + " (expected w^0)";
                } else {
                    res.status = "UNITARY_MISMATCH";
                    res.detail = "col " + std::to_string(x) + " amplitude/support mismatch";
                }
                res.cols_checked = x + 1;
                return res;
            }
        }
        res.ok = true;
        res.status = "PASS";
        res.detail = "EXACT_UNITARY_PHASE_PLUS_1";
        res.cols_checked = cols;
        res.max_nnz = sim.max_nnz;
    } catch (const std::exception& ex) {
        res.ok = false;
        res.status = "REJECTED_EXCEPTION";
        res.detail = ex.what();
    }
    auto t1 = std::chrono::steady_clock::now();
    res.elapsed_s = std::chrono::duration<double>(t1 - t0).count();
    return res;
}

std::string json_escape(const std::string& s) {
    std::string out;
    for (char c : s) {
        if (c == '"') out += "\\\"";
        else if (c == '\\') out += "\\\\";
        else if (c == '\n') out += "\\n";
        else out.push_back(c);
    }
    return out;
}

void print_result_json(const std::string& path, const VerifyResult& r) {
    std::cout << "{"
              << "\"file\":\"" << json_escape(path) << "\","
              << "\"ok\":" << (r.ok ? "true" : "false") << ","
              << "\"status\":\"" << json_escape(r.status) << "\","
              << "\"detail\":\"" << json_escape(r.detail) << "\","
              << "\"width\":" << r.width << ","
              << "\"cols_checked\":" << r.cols_checked << ","
              << "\"max_nnz\":" << r.max_nnz << ","
              << "\"elapsed_s\":" << std::fixed << std::setprecision(4) << r.elapsed_s << ","
              << "\"cx\":" << r.metrics.cx << ","
              << "\"t\":" << r.metrics.t_total << ","
              << "\"t_pos\":" << r.metrics.t_pos << ","
              << "\"tdg\":" << r.metrics.tdg << ","
              << "\"td_dag\":" << r.metrics.td_dag << ","
              << "\"h\":" << r.metrics.h << ","
              << "\"s\":" << r.metrics.s_total << ","
              << "\"s_pos\":" << r.metrics.s_pos << ","
              << "\"sdg\":" << r.metrics.sdg << ","
              << "\"x\":" << r.metrics.x << ","
              << "\"y\":" << r.metrics.y << ","
              << "\"z\":" << r.metrics.z << ","
              << "\"total_gates\":" << r.metrics.total_gates << ","
              << "\"asap_depth\":" << r.metrics.asap_depth << ","
              << "\"cx_depth\":" << r.metrics.cx_depth
              << "}\n";
}

}  // namespace

int main(int argc, char** argv) {
    if (argc < 4) {
        std::cerr << "Usage:\n"
                  << "  " << argv[0] << " batch <ref.qc> <ref.qasm> <cand1.qasm> [cand2.qasm ...]\n"
                  << "  " << argv[0] << " single <ref.qc> <cand.qasm>\n";
        return 2;
    }
    std::string mode = argv[1];
    try {
        if (mode == "batch") {
            if (argc < 5) return 2;
            auto t0 = std::chrono::steady_clock::now();
            Circuit qc = parse_qc(argv[2]);
            Circuit qasm_ref = parse_qasm(argv[3], false);
            RefTable ref = build_and_crosscheck_ref(qc, &qasm_ref);
            auto t1 = std::chrono::steady_clock::now();
            double ref_s = std::chrono::duration<double>(t1 - t0).count();
            std::cout << "{\"ref_check\":\"PASS\",\"n\":" << ref.n
                      << ",\"cols\":" << (1u << ref.n)
                      << ",\"ref_s\":" << std::fixed << std::setprecision(4) << ref_s << "}\n";
            bool all_ok = true;
            for (int i = 4; i < argc; ++i) {
                VerifyResult r = verify_candidate(ref, argv[i]);
                print_result_json(argv[i], r);
                if (!r.ok) all_ok = false;
            }
            return all_ok ? 0 : 1;
        } else if (mode == "single") {
            Circuit qc = parse_qc(argv[2]);
            RefTable ref = build_and_crosscheck_ref(qc, nullptr);
            VerifyResult r = verify_candidate(ref, argv[3]);
            print_result_json(argv[3], r);
            return r.ok ? 0 : 1;
        } else {
            std::cerr << "Unknown mode: " << mode << "\n";
            return 2;
        }
    } catch (const std::exception& ex) {
        std::cout << "{\"ok\":false,\"status\":\"FATAL\",\"detail\":\"" << json_escape(ex.what()) << "\"}\n";
        return 1;
    }
}
