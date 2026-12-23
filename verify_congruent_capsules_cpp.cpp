// Independent C++17 exact-arithmetic verifier for congruent (freely rotating) 3D capsule
// (spherocylinder) packing-bound certificates.
//
// Zero external dependencies: pure base-10^9 arbitrary-precision integers and exact rationals.
// Floating point is used only to print the informational diagonal-dominance margin; no
// accept/reject decision depends on it.
//
// Build:  clang++ -O2 -std=c++17 -Wall -Wextra -Werror verify_congruent_capsules_cpp.cpp
//             -o verify_congruent_capsules_clang
// Usage:  verify_congruent_capsules_clang [--selftest] [cert.json ...]
//   no files     verify every certs/cert_*.json (relative to the working directory), sorted
//   --selftest   verify only the first certificate, then run the negative controls on it
// The negative controls always run at the end, on the first certificate.
// Exit status: 0 = everything verified and every corruption rejected; 1 = failure.

#include <algorithm>
#include <array>
#include <cctype>
#include <cmath>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <functional>
#include <iomanip>
#include <iostream>
#include <map>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

// ---------------------------------------------------------------------------------------------
// Failure type: every mathematical rejection raises this (never compiled out, unlike assert).
// ---------------------------------------------------------------------------------------------
struct VerifyFail : std::runtime_error {
    using std::runtime_error::runtime_error;
};
[[noreturn]] static void fail(const std::string& msg) { throw VerifyFail(msg); }

// ---------------------------------------------------------------------------------------------
// Arbitrary-precision integer, sign + magnitude, little-endian base 10^9
// ---------------------------------------------------------------------------------------------
struct BigInt {
    static constexpr uint32_t BASE = 1000000000U;
    bool neg = false;
    std::vector<uint32_t> d;

    BigInt() = default;
    BigInt(int64_t v) {
        uint64_t u = v < 0 ? static_cast<uint64_t>(-(v + 1)) + 1ULL : static_cast<uint64_t>(v);
        neg = v < 0;
        while (u > 0) { d.push_back(static_cast<uint32_t>(u % BASE)); u /= BASE; }
    }
    static BigInt from_string(const std::string& s) {
        size_t pos = 0;
        bool is_neg = false;
        if (pos < s.size() && (s[pos] == '-' || s[pos] == '+')) { is_neg = (s[pos] == '-'); ++pos; }
        if (pos == s.size()) fail("empty integer literal");
        BigInt res;
        for (size_t end = s.size(); end > pos; ) {
            size_t start = (end >= pos + 9) ? (end - 9) : pos;
            uint32_t val = 0;
            for (size_t i = start; i < end; ++i) {
                if (s[i] < '0' || s[i] > '9') fail("invalid integer literal: " + s);
                val = val * 10U + static_cast<uint32_t>(s[i] - '0');
            }
            res.d.push_back(val);
            end = start;
        }
        res.neg = is_neg;
        res.trim();
        return res;
    }
    void trim() {
        while (!d.empty() && d.back() == 0) d.pop_back();
        if (d.empty()) neg = false;
    }
    bool is_zero() const { return d.empty(); }
    BigInt abs() const { BigInt r = *this; r.neg = false; return r; }
    BigInt operator-() const { BigInt r = *this; if (!r.is_zero()) r.neg = !r.neg; return r; }

    static int cmp_abs(const BigInt& a, const BigInt& b) {
        if (a.d.size() != b.d.size()) return a.d.size() < b.d.size() ? -1 : 1;
        for (size_t i = a.d.size(); i-- > 0; )
            if (a.d[i] != b.d[i]) return a.d[i] < b.d[i] ? -1 : 1;
        return 0;
    }
    static BigInt add_abs(const BigInt& a, const BigInt& b) {
        BigInt r;
        size_t n = std::max(a.d.size(), b.d.size());
        r.d.resize(n);
        uint32_t carry = 0;
        for (size_t i = 0; i < n; ++i) {
            uint32_t sum = carry;
            if (i < a.d.size()) sum += a.d[i];
            if (i < b.d.size()) sum += b.d[i];
            carry = sum >= BASE ? 1U : 0U;
            r.d[i] = carry ? sum - BASE : sum;
        }
        if (carry) r.d.push_back(carry);
        return r;
    }
    static BigInt sub_abs(const BigInt& a, const BigInt& b) { // requires |a| >= |b|
        BigInt r;
        r.d.resize(a.d.size());
        int64_t borrow = 0;
        for (size_t i = 0; i < a.d.size(); ++i) {
            int64_t cur = static_cast<int64_t>(a.d[i]) - borrow -
                          (i < b.d.size() ? static_cast<int64_t>(b.d[i]) : 0);
            if (cur < 0) { cur += BASE; borrow = 1; } else { borrow = 0; }
            r.d[i] = static_cast<uint32_t>(cur);
        }
        r.trim();
        return r;
    }
    bool operator==(const BigInt& o) const { return neg == o.neg && d == o.d; }
    bool operator!=(const BigInt& o) const { return !(*this == o); }
    bool operator<(const BigInt& o) const {
        if (neg != o.neg) return neg;
        int c = cmp_abs(*this, o);
        return neg ? (c > 0) : (c < 0);
    }
    bool operator<=(const BigInt& o) const { return !(o < *this); }
    bool operator>(const BigInt& o) const { return o < *this; }
    bool operator>=(const BigInt& o) const { return !(*this < o); }

    BigInt operator+(const BigInt& o) const {
        if (neg == o.neg) { BigInt r = add_abs(*this, o); r.neg = neg; r.trim(); return r; }
        int c = cmp_abs(*this, o);
        if (c == 0) return BigInt();
        BigInt r = c > 0 ? sub_abs(*this, o) : sub_abs(o, *this);
        r.neg = c > 0 ? neg : o.neg;
        r.trim();
        return r;
    }
    BigInt operator-(const BigInt& o) const { return *this + (-o); }
    BigInt& operator+=(const BigInt& o) { *this = *this + o; return *this; }

    BigInt operator*(const BigInt& o) const {
        if (is_zero() || o.is_zero()) return BigInt();
        BigInt r;
        r.d.assign(d.size() + o.d.size(), 0);
        for (size_t i = 0; i < d.size(); ++i) {
            uint64_t carry = 0;
            const uint64_t ai = d[i];
            for (size_t j = 0; j < o.d.size(); ++j) {
                uint64_t cur = r.d[i + j] + ai * o.d[j] + carry;
                r.d[i + j] = static_cast<uint32_t>(cur % BASE);
                carry = cur / BASE;
            }
            r.d[i + o.d.size()] = static_cast<uint32_t>(carry);
        }
        r.neg = (neg != o.neg);
        r.trim();
        return r;
    }

    // Schoolbook long division (normalized two-limb quotient estimate) on magnitudes.
    static std::pair<BigInt, BigInt> divmod_abs(const BigInt& a, const BigInt& b) {
        if (b.is_zero()) fail("division by zero");
        if (cmp_abs(a, b) < 0) return {BigInt(), a.abs()};
        if (b.d.size() == 1) {
            const uint64_t bv = b.d[0];
            BigInt q;
            q.d.resize(a.d.size());
            uint64_t rem = 0;
            for (size_t i = a.d.size(); i-- > 0; ) {
                uint64_t cur = rem * BASE + a.d[i];
                q.d[i] = static_cast<uint32_t>(cur / bv);
                rem = cur % bv;
            }
            q.trim();
            return {q, BigInt(static_cast<int64_t>(rem))};
        }
        const BigInt f(static_cast<int64_t>(BASE / (b.d.back() + 1U)));
        const std::vector<uint32_t> v = (b.abs() * f).d;
        std::vector<uint32_t> u = (a.abs() * f).d;
        const size_t n = v.size();
        while (u.size() < a.d.size() + 1) u.push_back(0);
        const size_t m = u.size() - n - 1;
        BigInt q;
        q.d.assign(m + 1, 0);
        for (size_t j = m + 1; j-- > 0; ) {
            const uint64_t top = static_cast<uint64_t>(u[j + n]) * BASE + u[j + n - 1];
            uint64_t qh = top / v[n - 1];
            uint64_t rh = top % v[n - 1];
            while (qh >= BASE || qh * v[n - 2] > rh * BASE + u[j + n - 2]) {
                --qh;
                rh += v[n - 1];
                if (rh >= BASE) break;
            }
            int64_t borrow = 0;
            uint64_t carry = 0;
            for (size_t i = 0; i <= n; ++i) {
                const uint64_t p = (i < n ? qh * v[i] : 0ULL) + carry;
                carry = p / BASE;
                int64_t t = static_cast<int64_t>(u[i + j]) - borrow - static_cast<int64_t>(p % BASE);
                if (t < 0) { t += BASE; borrow = 1; } else { borrow = 0; }
                u[i + j] = static_cast<uint32_t>(t);
            }
            if (borrow) { // estimate was one too large: add the divisor back
                --qh;
                uint32_t c = 0;
                for (size_t i = 0; i <= n; ++i) {
                    uint32_t t = u[i + j] + (i < n ? v[i] : 0U) + c;
                    c = t >= BASE ? 1U : 0U;
                    u[i + j] = c ? t - BASE : t;
                }
            }
            q.d[j] = static_cast<uint32_t>(qh);
        }
        BigInt rem;
        rem.d = std::move(u);
        rem.trim();
        q.trim();
        return {q, divmod_abs(rem, f).first};
    }
    BigInt operator/(const BigInt& o) const { // truncates toward zero; used for exact quotients
        BigInt q = divmod_abs(*this, o).first;
        q.neg = (neg != o.neg);
        q.trim();
        return q;
    }
    static BigInt gcd(const BigInt& x, const BigInt& y) {
        BigInt a = x.abs(), b = y.abs();
        while (!b.is_zero()) {
            BigInt r = divmod_abs(a, b).second;
            a = std::move(b);
            b = std::move(r);
        }
        return a;
    }
    std::string to_string() const {
        if (is_zero()) return "0";
        std::ostringstream oss;
        if (neg) oss << '-';
        oss << d.back();
        for (size_t i = d.size() - 1; i-- > 0; ) oss << std::setw(9) << std::setfill('0') << d[i];
        return oss.str();
    }
    double approx() const { // display only
        double r = 0.0;
        for (size_t i = d.size(); i-- > 0; ) r = r * 1e9 + d[i];
        return neg ? -r : r;
    }
};

// ---------------------------------------------------------------------------------------------
// Exact rational, always reduced with positive denominator (so equality is structural)
// ---------------------------------------------------------------------------------------------
struct Rat {
    BigInt num, den;
    Rat(int64_t n = 0, int64_t dd = 1) : num(n), den(dd) { norm(); }
    Rat(BigInt n, BigInt dd) : num(std::move(n)), den(std::move(dd)) { norm(); }
    void norm() {
        if (den.is_zero()) fail("zero denominator");
        if (den.neg) { num = -num; den = -den; }
        if (num.is_zero()) { den = BigInt(1); return; }
        if (den == BigInt(1)) return;
        const BigInt g = BigInt::gcd(num, den);
        if (g != BigInt(1)) { num = num / g; den = den / g; }
    }
    static Rat parse(const std::string& s) {
        const auto slash = s.find('/');
        if (slash == std::string::npos) return Rat(BigInt::from_string(s), BigInt(1));
        return Rat(BigInt::from_string(s.substr(0, slash)), BigInt::from_string(s.substr(slash + 1)));
    }
    bool is_zero() const { return num.is_zero(); }
    bool positive() const { return !num.is_zero() && !num.neg; }
    Rat operator-() const { Rat r = *this; r.num = -r.num; return r; }
    Rat operator+(const Rat& o) const {
        if (den == o.den) return Rat(num + o.num, den);
        return Rat(num * o.den + o.num * den, den * o.den);
    }
    Rat operator-(const Rat& o) const { return *this + (-o); }
    Rat operator*(const Rat& o) const {
        if (is_zero() || o.is_zero()) return Rat();
        return Rat(num * o.num, den * o.den);
    }
    Rat operator/(const Rat& o) const { return Rat(num * o.den, den * o.num); }
    Rat& operator+=(const Rat& o) { *this = *this + o; return *this; }
    bool operator==(const Rat& o) const { return num == o.num && den == o.den; }
    bool operator!=(const Rat& o) const { return !(*this == o); }
    bool operator<(const Rat& o) const { return num * o.den < o.num * den; }
    std::string to_string() const {
        return den == BigInt(1) ? num.to_string() : num.to_string() + "/" + den.to_string();
    }
};

static Rat rat_pow(const Rat& b, int e) {
    Rat r(1);
    for (int i = 0; i < e; ++i) r = r * b;
    return r;
}

// ---------------------------------------------------------------------------------------------
// Minimal strict JSON parser
// ---------------------------------------------------------------------------------------------
struct JsonVal {
    enum Type { Str, Num, Arr, Obj } type = Num;
    std::string s;
    std::vector<JsonVal> arr;
    std::map<std::string, JsonVal> obj;

    const JsonVal& at(const std::string& key) const {
        if (type != Obj) fail("JSON: expected an object holding '" + key + "'");
        const auto it = obj.find(key);
        if (it == obj.end()) fail("JSON: missing key '" + key + "'");
        return it->second;
    }
    const std::vector<JsonVal>& list() const {
        if (type != Arr) fail("JSON: expected an array");
        return arr;
    }
    const std::string& scalar() const {
        if (type != Str && type != Num) fail("JSON: expected a scalar");
        return s;
    }
    int small_int() const {
        const BigInt b = BigInt::from_string(scalar());
        if (b.d.size() > 1) fail("JSON: integer out of range");
        const int v = b.is_zero() ? 0 : static_cast<int>(b.d[0]);
        return b.neg ? -v : v;
    }
};

struct JsonParser {
    const std::string& src;
    size_t p = 0;
    int depth = 0;
    explicit JsonParser(const std::string& text) : src(text) {}

    char peek() {
        while (p < src.size() && std::isspace(static_cast<unsigned char>(src[p]))) ++p;
        return p < src.size() ? src[p] : '\0';
    }
    void expect(char c) {
        if (peek() != c || p >= src.size()) fail(std::string("JSON: expected '") + c + "'");
        ++p;
    }
    std::string parse_str() {
        expect('"');
        std::string r;
        while (p < src.size() && src[p] != '"') {
            if (src[p] == '\\') fail("JSON: escape sequences are not used by this format");
            r.push_back(src[p++]);
        }
        if (p >= src.size()) fail("JSON: unterminated string");
        ++p;
        return r;
    }
    JsonVal parse() {
        if (++depth > 32) fail("JSON: nesting too deep");
        JsonVal v;
        const char c = peek();
        if (c == '"') {
            v.type = JsonVal::Str;
            v.s = parse_str();
        } else if (c == '[') {
            v.type = JsonVal::Arr;
            expect('[');
            if (peek() != ']') {
                v.arr.push_back(parse());
                while (peek() == ',') { expect(','); v.arr.push_back(parse()); }
            }
            expect(']');
        } else if (c == '{') {
            v.type = JsonVal::Obj;
            expect('{');
            if (peek() != '}') {
                parse_member(v);
                while (peek() == ',') { expect(','); parse_member(v); }
            }
            expect('}');
        } else {
            const size_t start = p;
            while (p < src.size() && !std::isspace(static_cast<unsigned char>(src[p])) &&
                   src[p] != ',' && src[p] != ']' && src[p] != '}') ++p;
            if (p == start) fail("JSON: expected a value");
            v.s = src.substr(start, p - start);
        }
        --depth;
        return v;
    }
    void parse_member(JsonVal& v) {
        const std::string k = parse_str();
        expect(':');
        if (!v.obj.emplace(k, parse()).second) fail("JSON: duplicate key '" + k + "'");
    }
    JsonVal parse_document() {
        JsonVal v = parse();
        if (peek() != '\0' || p != src.size()) fail("JSON: trailing data");
        return v;
    }
};

// ---------------------------------------------------------------------------------------------
// Certificate data
// ---------------------------------------------------------------------------------------------
using IMat = std::vector<std::vector<BigInt>>;
using Mono = std::array<int, 4>; // exponents (k, a1, a2, j): r^2 or v, p1, p2, eta

struct Block {
    std::string name;
    int m = 0;
    BigInt D_G, S;
    IMat W, R;
};
struct Cert {
    Rat alpha, r_a, a;
    int L = 0, D = 0;
    std::vector<Mono> basis;
    std::vector<Rat> c;
    std::map<std::string, std::vector<Block>> charts;
};

static IMat load_matrix(const JsonVal& v) {
    IMat M;
    for (const auto& rv : v.list()) {
        std::vector<BigInt> row;
        for (const auto& e : rv.list()) row.push_back(BigInt::from_string(e.scalar()));
        M.push_back(std::move(row));
    }
    return M;
}

static Cert load_cert(const std::string& path) {
    std::ifstream ifs(path, std::ios::binary);
    if (!ifs) fail("cannot open " + path);
    std::ostringstream ss;
    ss << ifs.rdbuf();
    const std::string text = ss.str();
    const JsonVal root = JsonParser(text).parse_document();

    Cert ct;
    ct.alpha = Rat::parse(root.at("alpha").scalar());
    ct.r_a = Rat::parse(root.at("r_a").scalar());
    ct.a = Rat::parse(root.at("a").scalar());
    ct.L = root.at("L").small_int();
    ct.D = root.at("D").small_int();
    for (const auto& bv : root.at("basis").list()) {
        const auto& t = bv.list();
        if (t.size() != 4) fail("basis entry is not a 4-tuple");
        ct.basis.push_back({t[0].small_int(), t[1].small_int(), t[2].small_int(), t[3].small_int()});
    }
    for (const auto& cv : root.at("c_mono_q").list()) ct.c.push_back(Rat::parse(cv.scalar()));
    const JsonVal& charts = root.at("charts");
    if (charts.type != JsonVal::Obj) fail("charts is not an object");
    for (const auto& kv : charts.obj) {
        std::vector<Block>& blks = ct.charts[kv.first];
        for (const auto& bv : kv.second.list()) {
            Block b;
            b.name = bv.at("name").scalar();
            b.m = bv.at("m").small_int();
            b.D_G = BigInt::from_string(bv.at("D_G").scalar());
            b.S = BigInt::from_string(bv.at("S").scalar());
            b.W = load_matrix(bv.at("W"));
            b.R = load_matrix(bv.at("R"));
            blks.push_back(std::move(b));
        }
    }
    return ct;
}

// ---------------------------------------------------------------------------------------------
// Sparse 4-variable polynomials over Rat (no stored zero coefficients)
// ---------------------------------------------------------------------------------------------
using Poly = std::map<Mono, Rat>;

static void p_acc(Poly& P, const Mono& m, const Rat& v) {
    if (v.is_zero()) return;
    const auto it = P.find(m);
    if (it == P.end()) { P.emplace(m, v); return; }
    it->second += v;
    if (it->second.is_zero()) P.erase(it);
}
static void p_add_to(Poly& A, const Poly& B, const Rat& sc = Rat(1)) {
    for (const auto& kv : B) p_acc(A, kv.first, sc * kv.second);
}
static Poly p_scale(const Poly& A, const Rat& sc) {
    Poly r;
    p_add_to(r, A, sc);
    return r;
}
static Mono mono_mul(const Mono& a, const Mono& b) {
    return {a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3]};
}
static Poly p_mul(const Poly& A, const Poly& B) {
    Poly r;
    for (const auto& x : A)
        for (const auto& y : B) p_acc(r, mono_mul(x.first, y.first), x.second * y.second);
    return r;
}
static Poly swap12(const Poly& A) {
    Poly r;
    for (const auto& kv : A) p_acc(r, {kv.first[0], kv.first[2], kv.first[1], kv.first[3]}, kv.second);
    return r;
}

// ---------------------------------------------------------------------------------------------
// Invariant basis and angular monomials
// ---------------------------------------------------------------------------------------------
using Ang = std::array<int, 3>; // (i1, i2, j), i1 <= i2

static std::vector<Ang> angular_monomials(int L) {
    std::vector<Ang> out;
    for (int j = 0; j <= 2 * L; ++j)
        for (int i1 = 0; i1 <= 2 * L - j; ++i1)
            for (int i2 = i1; i2 <= 2 * L - j; ++i2)
                if ((i1 + j) % 2 == 0 && (i2 + j) % 2 == 0) out.push_back({i1, i2, j});
    return out;
}
static std::vector<Mono> build_basis(int L, int D) {
    std::vector<Mono> out;
    for (const Ang& g : angular_monomials(L))
        for (int k = 0; k <= D; ++k)
            if (2 * k + g[0] + g[1] <= 2 * D) out.push_back({k, g[0], g[1], g[2]});
    return out;
}

// ---------------------------------------------------------------------------------------------
// Exact 3D Fourier transform. On polynomial * Gaussian, multiplication by x.u, x.v and |x|^2
// becomes (up to scale) the Hermite-type operators below, acting on polynomials in
// q = |w|^2, p = w.u, s = w.v, eta = u.v written as exponents (k, a1, a2, j).
// ---------------------------------------------------------------------------------------------
static Poly op_u(const Poly& P) { // (u . grad) - 2 (w . u)
    Poly o;
    for (const auto& kv : P) {
        const int k = kv.first[0], a1 = kv.first[1], a2 = kv.first[2], j = kv.first[3];
        const Rat& c = kv.second;
        p_acc(o, {k, a1 + 1, a2, j}, Rat(-2) * c);
        if (k >= 1) p_acc(o, {k - 1, a1 + 1, a2, j}, Rat(2 * k) * c);
        if (a1 >= 1) p_acc(o, {k, a1 - 1, a2, j}, Rat(a1) * c);
        if (a2 >= 1) p_acc(o, {k, a1, a2 - 1, j + 1}, Rat(a2) * c);
    }
    return o;
}
static Poly op_v(const Poly& P) { return swap12(op_u(swap12(P))); }

static Poly op_r2(const Poly& P) { // Laplacian - 4 w.grad + 4|w|^2 - 6
    Poly o;
    for (const auto& kv : P) {
        const int k = kv.first[0], a1 = kv.first[1], a2 = kv.first[2], j = kv.first[3];
        const Rat& c = kv.second;
        p_acc(o, {k + 1, a1, a2, j}, Rat(4) * c);
        p_acc(o, {k, a1, a2, j}, Rat(-6 - 4 * (2 * k + a1 + a2)) * c);
        if (k >= 1) p_acc(o, {k - 1, a1, a2, j}, Rat(2 * k * (2 * k + 1 + 2 * (a1 + a2))) * c);
        if (a1 >= 2) p_acc(o, {k, a1 - 2, a2, j}, Rat(a1 * (a1 - 1)) * c);
        if (a2 >= 2) p_acc(o, {k, a1, a2 - 2, j}, Rat(a2 * (a2 - 1)) * c);
        if (a1 >= 1 && a2 >= 1) p_acc(o, {k, a1 - 1, a2 - 1, j + 1}, Rat(2 * a1 * a2) * c);
    }
    return o;
}

static std::vector<Rat> exact_fourier(const std::vector<Mono>& basis, const std::vector<Rat>& c,
                                      const Rat& a) {
    std::map<Mono, size_t> row_of;
    for (size_t i = 0; i < basis.size(); ++i) row_of[basis[i]] = i;
    std::vector<Rat> out(basis.size());
    for (size_t col = 0; col < basis.size(); ++col) {
        if (c[col].is_zero()) continue;
        const Mono& b = basis[col];
        Poly P;
        P[{0, 0, 0, b[3]}] = Rat(1);
        for (int t = 0; t < b[1]; ++t) P = op_u(P);
        for (int t = 0; t < b[2]; ++t) P = op_v(P);
        for (int t = 0; t < b[0]; ++t) P = op_r2(P);
        const Rat sc = c[col] * rat_pow(Rat(-1, 4) / a, b[0] + (b[1] + b[2]) / 2);
        for (const auto& kv : P) {
            Mono key = kv.first;
            if (key[1] > key[2]) std::swap(key[1], key[2]);
            const auto it = row_of.find(key);
            if (it == row_of.end()) fail("Fourier transform leaves the invariant basis");
            out[it->second] += sc * kv.second;
        }
    }
    return out;
}

// ---------------------------------------------------------------------------------------------
// Angular projection onto unnormalized integer solid spherical harmonics
// ---------------------------------------------------------------------------------------------

// d^m/dz^m P_{2l}(z), rescaled to a primitive integer polynomial with positive leading term.
static std::vector<Rat> primitive_legendre_derivative(int l, int m) {
    std::vector<Rat> prev{Rat(1)}, cur{Rat(0), Rat(1)};
    if (l == 0) cur = prev;
    for (int n = 1; n < 2 * l; ++n) { // (n+1) P_{n+1} = (2n+1) z P_n - n P_{n-1}
        std::vector<Rat> nxt(static_cast<size_t>(n) + 2);
        for (size_t i = 0; i < cur.size(); ++i) nxt[i + 1] += Rat(2 * n + 1, n + 1) * cur[i];
        for (size_t i = 0; i < prev.size(); ++i) nxt[i] += Rat(-n, n + 1) * prev[i];
        prev = std::move(cur);
        cur = std::move(nxt);
    }
    for (int t = 0; t < m; ++t) {
        std::vector<Rat> der;
        for (size_t i = 1; i < cur.size(); ++i) der.push_back(Rat(static_cast<int64_t>(i)) * cur[i]);
        cur = std::move(der);
    }
    if (cur.empty() || !cur.back().positive()) fail("internal: degenerate Legendre derivative");
    BigInt den(1), content(0);
    for (const Rat& x : cur) den = den / BigInt::gcd(den, x.den) * x.den;
    for (const Rat& x : cur) content = BigInt::gcd(content, x.num * (den / x.den));
    for (Rat& x : cur) x = x * Rat(den, content);
    return cur;
}

using RMat = std::vector<std::vector<Rat>>;

static RMat invert(RMat A) { // Gauss-Jordan over Rat
    const size_t n = A.size();
    for (size_t i = 0; i < n; ++i) {
        A[i].resize(2 * n);
        A[i][n + i] = Rat(1);
    }
    for (size_t col = 0; col < n; ++col) {
        size_t piv = col;
        while (piv < n && A[piv][col].is_zero()) ++piv;
        if (piv == n) fail("angular projection matrix is singular");
        std::swap(A[col], A[piv]);
        const Rat pv = A[col][col];
        for (Rat& x : A[col]) x = x / pv;
        for (size_t r = 0; r < n; ++r) {
            if (r == col || A[r][col].is_zero()) continue;
            const Rat f = -A[r][col];
            for (size_t j = col; j < 2 * n; ++j) A[r][j] += f * A[col][j];
        }
    }
    for (auto& row : A) row.erase(row.begin(), row.begin() + static_cast<std::ptrdiff_t>(n));
    return A;
}

struct Projection {
    std::map<Ang, size_t> ang_index;
    std::map<std::array<int, 3>, std::vector<Rat>> coeff; // (m, l1, l2) -> one entry per angular monomial
};

static Projection harmonic_projection(int L) {
    Projection pr;
    const std::vector<Ang> ang = angular_monomials(L);
    const size_t n = ang.size();
    for (size_t i = 0; i < n; ++i) pr.ang_index[ang[i]] = i;

    // Azimuthal factor rho^m cos(m phi): C_{m+1} = 2 c C_m - rho^2 C_{m-1}
    const Poly c = {{{0, 0, 0, 1}, Rat(1)}, {{0, 1, 1, 0}, Rat(-1)}};
    const Poly rho2 = p_mul({{{0, 0, 0, 0}, Rat(1)}, {{0, 2, 0, 0}, Rat(-1)}},
                            {{{0, 0, 0, 0}, Rat(1)}, {{0, 0, 2, 0}, Rat(-1)}});
    std::vector<Poly> az = {{{{0, 0, 0, 0}, Rat(1)}}, c};
    for (int m = 1; m < 2 * L; ++m) {
        Poly nxt = p_scale(p_mul(c, az[static_cast<size_t>(m)]), Rat(2));
        p_add_to(nxt, p_mul(rho2, az[static_cast<size_t>(m) - 1]), Rat(-1));
        az.push_back(std::move(nxt));
    }

    std::vector<std::array<int, 3>> kernels;
    RMat MK(n, std::vector<Rat>(n));
    for (int m = 0; m <= 2 * L; ++m) {
        for (int l1 = (m + 1) / 2; l1 <= L; ++l1) {
            for (int l2 = l1; l2 <= L; ++l2) {
                const size_t col = kernels.size();
                if (col >= n) fail("internal: too many angular kernels");
                kernels.push_back({m, l1, l2});
                const auto f1 = primitive_legendre_derivative(l1, m);
                const auto f2 = primitive_legendre_derivative(l2, m);
                Poly F;
                for (size_t x = 0; x < f1.size(); ++x)
                    for (size_t y = 0; y < f2.size(); ++y)
                        p_acc(F, {0, static_cast<int>(x), static_cast<int>(y), 0}, f1[x] * f2[y]);
                // Symmetrizing in (p1, p2) is implied by folding both orders onto i1 <= i2.
                for (const auto& kv : p_mul(F, az[static_cast<size_t>(m)])) {
                    Ang key = {kv.first[1], kv.first[2], kv.first[3]};
                    if (key[0] > key[1]) std::swap(key[0], key[1]);
                    const auto it = pr.ang_index.find(key);
                    if (it == pr.ang_index.end()) fail("internal: kernel leaves the angular basis");
                    MK[it->second][col] += kv.second;
                }
            }
        }
    }
    if (kernels.size() != n) fail("internal: angular kernel count mismatch");
    const RMat inv = invert(MK);
    for (size_t ki = 0; ki < n; ++ki) {
        const Rat fac = kernels[ki][1] == kernels[ki][2] ? Rat(1) : Rat(1, 2);
        std::vector<Rat>& row = pr.coeff[kernels[ki]];
        for (size_t ai = 0; ai < n; ++ai) row.push_back(inv[ki][ai] * fac);
    }
    return pr;
}

// ---------------------------------------------------------------------------------------------
// Laguerre tables in t = 2|w|^2, from closed forms:
//   L_n(t) = sum_i (-1)^i C(n,i) t^i / i!      t^n = n! sum_i (-1)^i C(n,i) L_i(t)
// ---------------------------------------------------------------------------------------------
struct LaguerreTables {
    std::vector<RMat> T;   // L_p L_q     = sum_r T[p][q][r]   L_r
    std::vector<RMat> T_u; // t L_p L_q   = sum_r T_u[p][q][r] L_r
    RMat pow2lag;          // (t/2)^n     = sum_r pow2lag[n][r] L_r
};

static LaguerreTables laguerre_tables(int D) {
    const size_t N = static_cast<size_t>(D) + 1, d = static_cast<size_t>(D / 2) + 1;
    std::vector<Rat> fact{Rat(1)};
    for (size_t i = 1; i < N; ++i) fact.push_back(fact.back() * Rat(static_cast<int64_t>(i)));
    auto signed_binom = [&](size_t n, size_t i) {
        const Rat b = fact[n] / (fact[i] * fact[n - i]);
        return i % 2 == 0 ? b : -b;
    };
    RMat t2lag(N, std::vector<Rat>(N));
    LaguerreTables tb;
    tb.pow2lag = t2lag;
    for (size_t n = 0; n < N; ++n)
        for (size_t i = 0; i <= n; ++i) {
            t2lag[n][i] = fact[n] * signed_binom(n, i);
            tb.pow2lag[n][i] = t2lag[n][i] * rat_pow(Rat(1, 2), static_cast<int>(n));
        }
    const RMat zero(d, std::vector<Rat>(N));
    tb.T.assign(d, zero);
    tb.T_u.assign(d, zero);
    for (size_t p = 0; p < d; ++p)
        for (size_t q = 0; q < d; ++q)
            for (size_t i = 0; i <= p; ++i)
                for (size_t j = 0; j <= q; ++j) {
                    const Rat v = signed_binom(p, i) / fact[i] * signed_binom(q, j) / fact[j];
                    if (i + j + 1 >= N) fail("internal: Laguerre degree overflow");
                    for (size_t r = 0; r < N; ++r) {
                        tb.T[p][q][r] += v * t2lag[i + j][r];
                        tb.T_u[p][q][r] += v * t2lag[i + j + 1][r];
                    }
                }
    return tb;
}

// ---------------------------------------------------------------------------------------------
// CholeskyNat: S^2 W - R^T R strictly diagonally dominant with positive diagonal => W > 0
// ---------------------------------------------------------------------------------------------
static double check_cholesky_nat(const Block& b, size_t dim, const std::string& label) {
    if (b.D_G <= BigInt(0)) fail(label + ": D_G <= 0");
    if (b.S <= BigInt(0)) fail(label + ": S <= 0");
    if (b.m < 0 || static_cast<size_t>(b.m) != dim || b.W.size() != dim || b.R.size() != dim)
        fail(label + ": shape mismatch");
    for (size_t i = 0; i < dim; ++i)
        if (b.W[i].size() != dim || b.R[i].size() != dim) fail(label + ": row length mismatch");
    for (size_t i = 0; i < dim; ++i)
        for (size_t j = i + 1; j < dim; ++j)
            if (b.W[i][j] != b.W[j][i]) fail(label + ": W not symmetric");

    const BigInt S2 = b.S * b.S;
    std::vector<BigInt> diag(dim), off(dim);
    for (size_t i = 0; i < dim; ++i)
        for (size_t j = i; j < dim; ++j) { // the residual is symmetric because W is
            BigInt dot;
            for (size_t k = 0; k < dim; ++k)
                if (!b.R[k][i].is_zero() && !b.R[k][j].is_zero()) dot += b.R[k][i] * b.R[k][j];
            const BigInt e = S2 * b.W[i][j] - dot;
            if (i == j) { diag[i] = e; continue; }
            off[i] += e.abs();
            off[j] += e.abs();
        }
    double margin = 1.0;
    for (size_t i = 0; i < dim; ++i) {
        if (diag[i] <= BigInt(0)) fail(label + ": non-positive diagonal residual");
        if (diag[i] <= off[i]) fail(label + ": diagonal dominance failed");
        margin = std::min(margin, (diag[i] - off[i]).approx() / diag[i].approx());
    }
    return margin;
}

// ---------------------------------------------------------------------------------------------
// Exterior-chart SOS specifications
// ---------------------------------------------------------------------------------------------
enum class Sym { None, Swap, D4 };

struct SosSpec {
    std::string name;
    Poly g;
    std::vector<Poly> v;
    Sym sym;
};
struct Multiplier {
    std::string name;
    Poly g;
    int weight, eta_deg;
};

static Poly unit(const Mono& m) { return {{m, Rat(1)}}; }
static Poly pair_poly(const Mono& m, int sign) {
    return {{m, Rat(1)}, {{m[0], m[2], m[1], m[3]}, Rat(sign)}};
}
// Monomials v^k p1^a1 p2^a2 eta^j with 2k + a1 + a2 <= mw, j <= me
static std::vector<Mono> gen_mons(int mw, int me) {
    std::vector<Mono> out;
    for (int k = 0; 2 * k <= mw; ++k)
        for (int a1 = 0; a1 <= mw - 2 * k; ++a1)
            for (int a2 = 0; a2 <= mw - 2 * k - a1; ++a2)
                for (int j = 0; j <= me; ++j) out.push_back({k, a1, a2, j});
    return out;
}
static void split_swap(const std::vector<Mono>& mons, std::vector<Poly>& plus, std::vector<Poly>& minus) {
    for (const Mono& m : mons) {
        if (m[1] == m[2]) plus.push_back(unit(m));
        if (m[1] < m[2]) { plus.push_back(pair_poly(m, 1)); minus.push_back(pair_poly(m, -1)); }
    }
}

static const Mono ONE_M = {0, 0, 0, 0}, V_M = {1, 0, 0, 0}, P1_M = {0, 1, 0, 0}, P2_M = {0, 0, 1, 0},
                  E_M = {0, 0, 0, 1}, P1SQ = {0, 2, 0, 0}, P2SQ = {0, 0, 2, 0}, ESQ = {0, 0, 0, 2},
                  P1P2E = {0, 1, 1, 1}, VESQ = {1, 0, 0, 2}, P2E = {0, 0, 1, 1};

static Poly g_eta() { return {{ONE_M, Rat(1)}, {ESQ, Rat(-1)}}; }
static Poly g_gram() { // Gram determinant of (x, u, v) at |x|^2 = 1 + v
    return {{V_M, Rat(1)}, {VESQ, Rat(-1)}, {ONE_M, Rat(1)}, {ESQ, Rat(-1)},
            {P1SQ, Rat(-1)}, {P2SQ, Rat(-1)}, {P1P2E, Rat(2)}};
}
static Poly g_sphere(const Mono& sq) { return {{ONE_M, Rat(1)}, {V_M, Rat(1)}, {sq, Rat(-1)}}; }

static std::vector<SosSpec> chart1_specs(int tw, int te) {
    std::vector<SosSpec> out;
    const Poly g1 = {{V_M, Rat(1)}, {VESQ, Rat(-1)}, {P1SQ, Rat(-1)}, {P2SQ, Rat(-1)}, {P1P2E, Rat(2)}};
    const std::vector<Multiplier> mult = {
        {"1", unit(ONE_M), 0, 0}, {"G1", g1, 2, 2}, {"v", unit(V_M), 2, 0}, {"Ge", g_eta(), 0, 2}};
    for (const auto& mu : mult) {
        if (tw < mu.weight || te < mu.eta_deg) continue;
        const auto mons = gen_mons((tw - mu.weight) / 2, (te - mu.eta_deg) / 2);
        for (int cu = 0; cu < 2; ++cu) {
            std::vector<Mono> sel;
            for (const Mono& m : mons)
                if ((m[1] + m[2]) % 2 == 0 && (m[1] + m[3]) % 2 == cu) sel.push_back(m);
            std::vector<Poly> plus, minus;
            split_swap(sel, plus, minus);
            const std::string base = "c1_" + mu.name + "_u" + std::to_string(cu);
            if (!plus.empty()) out.push_back({base + "_p", mu.g, plus, Sym::D4});
            if (!minus.empty()) out.push_back({base + "_m", mu.g, minus, Sym::D4});
        }
        std::vector<Poly> two_dim;
        for (const Mono& m : mons)
            if ((m[1] + m[2]) % 2 == 1 && (m[1] + m[3]) % 2 == 0) two_dim.push_back(unit(m));
        if (!two_dim.empty()) out.push_back({"c1_" + mu.name + "_2d", mu.g, two_dim, Sym::D4});
    }
    const Poly g1a = {{V_M, Rat(1)}, {P1SQ, Rat(-1)}};
    for (int cx = 0; cx < 2; ++cx)
        for (int cu = 0; cu < 2; ++cu) {
            std::vector<Poly> b;
            for (const Mono& m : gen_mons((tw - 2) / 2, te / 2))
                if ((m[1] + m[2]) % 2 == cx && (m[1] + m[3]) % 2 == cu) b.push_back(unit(m));
            if (!b.empty())
                out.push_back({"c1_G1A_x" + std::to_string(cx) + "u" + std::to_string(cu), g1a, b, Sym::D4});
        }
    return out;
}

static std::vector<SosSpec> chart2_specs(int tw, int te, const Rat& h) {
    std::vector<SosSpec> out;
    const Rat h2 = h * h, two_h = Rat(2) * h;
    const Poly ga = {{V_M, Rat(1)}, {ONE_M, h2}, {P1_M, -two_h}, {ESQ, -h2}, {P2E, two_h}, {P2SQ, Rat(-1)}};
    const Poly gb = {{P1_M, Rat(1)}, {P2E, Rat(-1)}, {ONE_M, -h}, {ESQ, h}};
    const std::vector<Multiplier> mult = {
        {"1", unit(ONE_M), 0, 0}, {"G2A", ga, 2, 2}, {"G2B", gb, 1, 2}, {"Gram", g_gram(), 2, 2},
        {"Ge", g_eta(), 0, 2}, {"G2AB", p_mul(ga, gb), 3, 4},
        {"GS1", g_sphere(P1SQ), 2, 0}, {"GS2", g_sphere(P2SQ), 2, 0}};
    for (const auto& mu : mult) {
        if (tw < mu.weight || te < mu.eta_deg) continue;
        const auto mons = gen_mons((tw - mu.weight) / 2, (te - mu.eta_deg) / 2);
        for (int par = 0; par < 2; ++par) {
            std::vector<Poly> b;
            for (const Mono& m : mons)
                if ((m[2] + m[3]) % 2 == par) b.push_back(unit(m));
            if (!b.empty()) out.push_back({"c2_" + mu.name + "_p" + std::to_string(par), mu.g, b, Sym::None});
        }
    }
    return out;
}

static std::vector<SosSpec> chart3_specs(int tw, int te, const Rat& h) {
    std::vector<SosSpec> out;
    const Rat two_h2 = Rat(2) * h * h, two_h = Rat(2) * h;
    const Poly ga = {{V_M, Rat(1)}, {ONE_M, two_h2}, {P1_M, -two_h}, {P2_M, -two_h}, {E_M, two_h2}};
    const Poly gb = {{P1_M, Rat(1)}, {ONE_M, -h}, {E_M, -h}};
    const std::vector<Multiplier> mult = {
        {"1", unit(ONE_M), 0, 0}, {"G3A", ga, 2, 1}, {"G3BC", p_mul(gb, swap12(gb)), 2, 2},
        {"Gram", g_gram(), 2, 2}, {"Ge", g_eta(), 0, 2}};
    for (const auto& mu : mult) {
        if (tw < mu.weight || te < mu.eta_deg) continue;
        std::vector<Poly> plus, minus;
        split_swap(gen_mons((tw - mu.weight) / 2, (te - mu.eta_deg) / 2), plus, minus);
        if (!plus.empty()) out.push_back({"c3_" + mu.name + "_p", mu.g, plus, Sym::Swap});
        if (!minus.empty()) out.push_back({"c3_" + mu.name + "_m", mu.g, minus, Sym::Swap});
    }
    auto units = [](const std::vector<Mono>& mons) {
        std::vector<Poly> b;
        for (const Mono& m : mons) b.push_back(unit(m));
        return b;
    };
    out.push_back({"c3_G3B", gb, units(gen_mons((tw - 1) / 2, (te - 1) / 2)), Sym::Swap});
    out.push_back({"c3_GS1", g_sphere(P1SQ), units(gen_mons((tw - 2) / 2, te / 2)), Sym::Swap});
    return out;
}

static Poly symmetrize(const Poly& P, Sym sym) {
    if (sym == Sym::None) return P;
    Poly half = p_scale(P, Rat(1, 2));
    p_add_to(half, swap12(P), Rat(1, 2));
    if (sym == Sym::Swap) return half;
    // Sign flips (x -> -x) and (u -> -u): the average keeps exactly the doubly even monomials.
    Poly out;
    for (const auto& kv : half) {
        const Mono& m = kv.first;
        // After the swap average the u-flip acts as (-1)^(a1+j) on P and on its mirror image; the
        // two agree on every monomial with a1 + a2 even, the only ones that survive the x-flip.
        if ((m[1] + m[2]) % 2 == 0 && (m[1] + m[3]) % 2 == 0) out.insert(kv);
    }
    return out;
}

// g * sum_{r,c} (W[r][c] / D_G) v_r v_c
static Poly eval_sos(const SosSpec& sp, const Block& b) {
    std::map<Mono, BigInt> quad; // integer coefficients: every v_r has coefficients +1 / -1
    for (size_t r = 0; r < sp.v.size(); ++r)
        for (size_t c = r; c < sp.v.size(); ++c) {
            if (b.W[r][c].is_zero()) continue;
            const BigInt w = r == c ? b.W[r][c] : b.W[r][c] + b.W[r][c];
            for (const auto& x : sp.v[r])
                for (const auto& y : sp.v[c]) {
                    const BigInt s = x.second.num * y.second.num;
                    quad[mono_mul(x.first, y.first)] += s.neg ? -w : w;
                }
        }
    Poly q;
    for (const auto& kv : quad) p_acc(q, kv.first, Rat(kv.second, b.D_G));
    return p_mul(sp.g, q);
}

// ---------------------------------------------------------------------------------------------
// Digest
// ---------------------------------------------------------------------------------------------
struct Fnv1a {
    uint64_t h = 14695981039346656037ULL;
    void put(const std::string& s) {
        for (const char ch : s) byte(static_cast<unsigned char>(ch));
        byte(0x1f); // field separator
    }
    void byte(unsigned char c) { h ^= c; h *= 1099511628211ULL; }
};
static std::string hex64(uint64_t h) {
    std::ostringstream oss;
    oss << "0x" << std::hex << std::setw(16) << std::setfill('0') << h;
    return oss.str();
}
static void digest_block(Fnv1a& dg, const Block& b) {
    dg.put(b.name);
    dg.put(b.D_G.to_string());
    dg.put(b.S.to_string());
    for (const IMat* M : {&b.W, &b.R})
        for (const auto& row : *M)
            for (const BigInt& x : row) dg.put(x.to_string());
}

// ---------------------------------------------------------------------------------------------
// Rational bound: num / sqrt(pi) < B / 10^9, certified as num^2 < (B / 10^9)^2 * PI_LOWER
// ---------------------------------------------------------------------------------------------
static bool bound_holds(const Rat& num, int64_t B9) {
    static const Rat PI_LOWER(BigInt::from_string("314159265358979323846"),
                              BigInt::from_string("100000000000000000000"));
    const Rat b(B9, 1000000000);
    return num * num < b * b * PI_LOWER;
}
static int64_t minimal_b9(const Rat& num) {
    int64_t lo = 0, hi = 1000000000000000LL; // bound_holds(lo) is false, bound_holds(hi) is true
    if (!bound_holds(num, hi)) fail("bound is out of range");
    while (hi - lo > 1) {
        const int64_t mid = lo + (hi - lo) / 2;
        (bound_holds(num, mid) ? hi : lo) = mid;
    }
    return hi;
}

// ---------------------------------------------------------------------------------------------
// Full verification of one certificate
// ---------------------------------------------------------------------------------------------
struct Result {
    int64_t B9 = 0;
    Rat num;
    int blocks = 0;
    double margin = 1.0;
    uint64_t digest = 0;
};

static const std::vector<Block>& chart_blocks(const Cert& ct, const std::string& name, size_t count) {
    const auto it = ct.charts.find(name);
    if (it == ct.charts.end()) fail(name + ": chart missing");
    if (it->second.size() != count) fail(name + ": block count mismatch");
    return it->second;
}

static void verify_fourier(const Cert& ct, Result& res, Fnv1a& dg) {
    const std::vector<Rat> c_hat = exact_fourier(ct.basis, ct.c, ct.a);
    const Projection proj = harmonic_projection(ct.L);
    const LaguerreTables lag = laguerre_tables(ct.D);
    const size_t R = static_cast<size_t>(ct.D) + 1;
    const size_t n0 = static_cast<size_t>(ct.D / 2) + 1, n1 = static_cast<size_t>((ct.D - 1) / 2) + 1;

    for (int m = 0; m <= 2 * ct.L; ++m) {
        const std::string cname = "Fourier_m" + std::to_string(m);
        const int lmin = (m + 1) / 2;
        const size_t sz = static_cast<size_t>(ct.L - lmin) + 1;
        const auto& blks = chart_blocks(ct, cname, 2);
        const std::array<size_t, 2> n = {n0, n1};
        for (size_t g = 0; g < 2; ++g) {
            const std::string label = "G" + std::to_string(g);
            if (blks[g].name != "F_m" + std::to_string(m) + "_" + label) fail(cname + ": block name mismatch");
            res.margin = std::min(res.margin, check_cholesky_nat(blks[g], sz * n[g], cname + "/" + label));
            ++res.blocks;
            digest_block(dg, blks[g]);
        }
        // A^(m)_(l1,l2) as Laguerre coefficients
        std::map<std::pair<size_t, size_t>, std::vector<Rat>> A;
        for (size_t ai = 0; ai < sz; ++ai)
            for (size_t bi = ai; bi < sz; ++bi) {
                const auto& pc = proj.coeff.at({m, lmin + static_cast<int>(ai), lmin + static_cast<int>(bi)});
                std::vector<Rat> vec(R);
                for (size_t i = 0; i < ct.basis.size(); ++i) {
                    const Mono& b = ct.basis[i];
                    const Rat f = c_hat[i] * pc[proj.ang_index.at({b[1], b[2], b[3]})];
                    if (f.is_zero()) continue;
                    const auto& lv = lag.pow2lag.at(static_cast<size_t>(b[0] + (b[1] + b[2]) / 2));
                    for (size_t r = 0; r < R; ++r) vec[r] += f * lv[r];
                }
                A[{ai, bi}] = std::move(vec);
            }
        if (m == 0) // L_r(0) = 1, so the value at w = 0 is the coefficient sum
            for (size_t bi = 0; bi < sz; ++bi) {
                Rat dc;
                for (const Rat& x : A.at({0, bi})) dc += x;
                if (bi == 0 && dc < Rat(1)) fail("DC condition: A^(0)_(0,0)(0) = " + dc.to_string() + " < 1");
                if (bi > 0 && !dc.is_zero()) fail("DC condition: A^(0)_(0," + std::to_string(bi) + ")(0) != 0");
            }
        for (const auto& kv : A) {
            const size_t ai = kv.first.first, bi = kv.first.second;
            for (size_t r = 0; r < R; ++r) {
                Rat rhs;
                for (size_t g = 0; g < 2; ++g) {
                    const auto& T = g == 0 ? lag.T : lag.T_u;
                    Rat part;
                    for (size_t p = 0; p < n[g]; ++p)
                        for (size_t q = 0; q < n[g]; ++q)
                            part += T[p][q][r] * Rat(blks[g].W[ai * n[g] + p][bi * n[g] + q], BigInt(1));
                    rhs += part * Rat(BigInt(1), blks[g].D_G);
                }
                if (kv.second[r] != rhs) fail(cname + ": polynomial identity mismatch");
                dg.put(rhs.to_string());
            }
        }
    }
}

static void verify_exterior(const Cert& ct, Result& res, Fnv1a& dg) {
    // -Q(1 + v, p1, p2, eta), with every basis element symmetrized in (p1, p2)
    Poly negQ;
    const Poly one_plus_v = {{ONE_M, Rat(1)}, {V_M, Rat(1)}};
    std::vector<Poly> powers{unit(ONE_M)};
    for (int k = 1; k <= ct.D; ++k) powers.push_back(p_mul(powers.back(), one_plus_v));
    for (size_t i = 0; i < ct.basis.size(); ++i) {
        const Mono& b = ct.basis[i];
        const Poly t = p_mul(powers.at(static_cast<size_t>(b[0])), unit({0, b[1], b[2], b[3]}));
        p_add_to(negQ, t, ct.c[i] * Rat(-1, 2));
        p_add_to(negQ, swap12(t), ct.c[i] * Rat(-1, 2));
    }

    const int tw = 2 * ct.D, te = 2 * ct.L;
    const Rat h = ct.alpha * Rat(1, 2);
    const std::vector<std::pair<std::string, std::vector<SosSpec>>> charts = {
        {"chart1", chart1_specs(tw, te)}, {"chart2", chart2_specs(tw, te, h)}, {"chart3", chart3_specs(tw, te, h)}};
    for (const auto& ch : charts) {
        const auto& blks = chart_blocks(ct, ch.first, ch.second.size());
        Poly residual = negQ;
        for (size_t i = 0; i < blks.size(); ++i) {
            const SosSpec& sp = ch.second[i];
            if (blks[i].name != sp.name) fail(ch.first + ": block name mismatch (expected " + sp.name + ")");
            res.margin = std::min(res.margin, check_cholesky_nat(blks[i], sp.v.size(), ch.first + "/" + sp.name));
            ++res.blocks;
            digest_block(dg, blks[i]);
            p_add_to(residual, symmetrize(eval_sos(sp, blks[i]), sp.sym), Rat(-1));
        }
        if (!residual.empty())
            fail(ch.first + ": polynomial residual nonzero (" + std::to_string(residual.size()) + " terms)");
    }
    for (const auto& kv : negQ) {
        for (const int e : kv.first) dg.put(std::to_string(e));
        dg.put(kv.second.to_string());
    }
}

static Result verify_cert(const Cert& ct) {
    if (!ct.alpha.positive()) fail("alpha <= 0");
    if (!ct.r_a.positive()) fail("r_a <= 0");
    if (ct.a != ct.r_a * ct.r_a) fail("a != r_a^2");
    if (ct.L != 1 && ct.L != 2) fail("L not in {1, 2}");
    if (ct.D != 5) fail("D != 5");
    if (ct.basis != build_basis(ct.L, ct.D)) fail("basis mismatch");
    if (ct.c.size() != ct.basis.size()) fail("c_mono_q length mismatch");
    if (ct.charts.size() != static_cast<size_t>(2 * ct.L + 1 + 3)) fail("unexpected chart set");

    Result res;
    Fnv1a dg;
    dg.put(ct.alpha.to_string());
    dg.put(ct.r_a.to_string());
    dg.put(std::to_string(ct.L));
    dg.put(std::to_string(ct.D));
    for (const Rat& x : ct.c) dg.put(x.to_string());

    verify_fourier(ct, res, dg);
    verify_exterior(ct, res, dg);

    Rat p0; // value at x = 0 with aligned axes (eta = 1)
    for (size_t i = 0; i < ct.basis.size(); ++i)
        if (ct.basis[i][0] == 0 && ct.basis[i][1] == 0 && ct.basis[i][2] == 0) p0 += ct.c[i];
    if (!p0.positive()) fail("p0 <= 0");
    res.num = (Rat(3) * ct.alpha + Rat(2)) * rat_pow(ct.r_a, 3) * p0 * Rat(1, 12);
    res.B9 = minimal_b9(res.num);
    if (!bound_holds(res.num, res.B9) || bound_holds(res.num, res.B9 - 1)) fail("minimal ceiling check failed");
    dg.put(std::to_string(res.B9));
    res.digest = dg.h;
    return res;
}

// ---------------------------------------------------------------------------------------------
// Self-tests
// ---------------------------------------------------------------------------------------------

// Deterministic consistency test of the integer core, including extreme limbs.
static void arithmetic_selftest() {
    uint64_t s = 88172645463325252ULL;
    auto next = [&s]() { s ^= s << 13; s ^= s >> 7; s ^= s << 17; return s; };
    auto random_big = [&next]() {
        BigInt x;
        const size_t len = next() % 9;
        for (size_t i = 0; i < len; ++i) {
            const uint64_t kind = next() % 4;
            const uint32_t limb = static_cast<uint32_t>(next() % BigInt::BASE);
            x.d.push_back(kind == 0 ? 0U : kind == 1 ? BigInt::BASE - 1U : limb);
        }
        x.neg = next() % 2 == 1;
        x.trim();
        return x;
    };
    for (int t = 0; t < 20000; ++t) {
        const BigInt a = random_big(), b = random_big(), c = random_big();
        bool ok = (a + b) * c == a * c + b * c && (a - b) + b == a &&
                  BigInt::from_string(a.to_string()) == a && (a < b) == (a - b).neg;
        if (!b.is_zero()) {
            const auto qr = BigInt::divmod_abs(a, b);
            ok = ok && qr.first * b.abs() + qr.second == a.abs() && !qr.second.neg && qr.second < b.abs();
            ok = ok && (a * b) / b == a;
        }
        if (!ok) fail("integer arithmetic self-test failed");
    }
}

struct Attack {
    std::string name;
    std::string expected; // the rejection must come from the check the attack targets
    std::function<void(Cert&)> corrupt;
};

static int run_negative_controls(const Cert& good, const Result& base) {
    auto blk = [](Cert& c, const std::string& chart) -> Block& { return c.charts.at(chart).at(0); };
    const BigInt one(1);
    const std::vector<Attack> attacks = {
        {"corrupt_c_mono_q", "polynomial identity mismatch",
         [](Cert& c) { c.c[1] += Rat(1, 1000000000000LL); }},
        {"halve_c_mono_q_break_DC", "DC condition: A^(0)_(0,0)(0)",
         [](Cert& c) { for (Rat& x : c.c) x = x * Rat(1, 2); }},
        {"corrupt_W_Fourier_m0", "Fourier_m0: polynomial identity mismatch",
         [&](Cert& c) { blk(c, "Fourier_m0").W[0][0] += one; }},
        {"corrupt_W_Fourier_top_channel", "Fourier_m" + std::to_string(2 * good.L) + ": polynomial identity",
         [&](Cert& c) { blk(c, "Fourier_m" + std::to_string(2 * c.L)).W[0][0] += one; }},
        {"corrupt_W_chart1", "chart1: polynomial residual nonzero", [&](Cert& c) { blk(c, "chart1").W[0][0] += one; }},
        {"corrupt_W_chart2", "chart2: polynomial residual nonzero", [&](Cert& c) { blk(c, "chart2").W[0][0] += one; }},
        {"corrupt_W_chart3", "chart3: polynomial residual nonzero", [&](Cert& c) { blk(c, "chart3").W[0][0] += one; }},
        {"negate_W_diagonal", "non-positive diagonal residual",
         [&](Cert& c) { BigInt& w = blk(c, "chart2").W[0][0]; w = -w; }},
        {"zero_D_G", "D_G <= 0", [&](Cert& c) { blk(c, "chart1").D_G = BigInt(0); }},
        {"negate_D_G", "D_G <= 0", [&](Cert& c) { BigInt& x = blk(c, "Fourier_m1").D_G; x = -x; }},
        {"zero_S", "S <= 0", [&](Cert& c) { blk(c, "chart2").S = BigInt(0); }},
        {"negate_S", "S <= 0", [&](Cert& c) { BigInt& x = blk(c, "chart3").S; x = -x; }},
        {"break_W_symmetry", "W not symmetric", [&](Cert& c) { blk(c, "chart1").W[0][1] += one; }},
        {"corrupt_R_diagonal", "non-positive diagonal residual",
         [&](Cert& c) { BigInt& r = blk(c, "chart3").R[0][0]; r = r * BigInt(3) + BigInt(1); }},
        {"zero_R", "diagonal dominance failed",
         [&](Cert& c) { for (auto& row : blk(c, "chart2").R) for (BigInt& x : row) x = BigInt(0); }},
        {"corrupt_a", "a != r_a^2", [](Cert& c) { c.a += Rat(1, 1000000); }},
        {"negate_alpha", "alpha <= 0", [](Cert& c) { c.alpha = -c.alpha; }},
        {"shift_alpha", "chart2: polynomial residual nonzero", [](Cert& c) { c.alpha += Rat(1, 1000000); }},
        {"negate_r_a", "r_a <= 0", [](Cert& c) { c.r_a = -c.r_a; }},
        {"permute_basis", "basis mismatch", [](Cert& c) { std::swap(c.basis[0], c.basis[1]); }},
        {"truncate_c_mono_q", "c_mono_q length mismatch", [](Cert& c) { c.c.pop_back(); }},
        {"drop_chart3_block", "chart3: block count mismatch", [](Cert& c) { c.charts.at("chart3").pop_back(); }},
    };
    for (const Attack& at : attacks) {
        Cert bad = good;
        at.corrupt(bad);
        std::string reason;
        try {
            verify_cert(bad);
        } catch (const VerifyFail& e) {
            reason = e.what();
        }
        if (reason.empty()) fail("negative control was ACCEPTED: " + at.name);
        if (reason.find(at.expected) == std::string::npos)
            fail("negative control " + at.name + " was rejected by the wrong check: " + reason);
        std::cout << "  REJECTED " << at.name << " (" << reason << ")\n";
    }
    if (bound_holds(base.num, base.B9 - 1)) fail("negative control was ACCEPTED: tighten_bound_by_1e-9");
    std::cout << "  REJECTED tighten_bound_by_1e-9 (" << base.B9 - 1 << "/10^9 is not certified)\n";
    return static_cast<int>(attacks.size()) + 1;
}

static std::vector<std::string> default_paths() {
    std::vector<std::string> out;
    if (std::filesystem::is_directory("certs"))
        for (const auto& e : std::filesystem::directory_iterator("certs")) {
            const std::string f = e.path().filename().string();
            if (f.rfind("cert_", 0) == 0 && e.path().extension() == ".json") out.push_back(e.path().string());
        }
    std::sort(out.begin(), out.end());
    return out;
}

int main(int argc, char** argv) {
    try {
        bool selftest_only = false;
        std::vector<std::string> paths;
        for (int i = 1; i < argc; ++i) {
            const std::string arg = argv[i];
            if (arg == "--selftest") selftest_only = true;
            else if (arg.rfind("--", 0) == 0) fail("unknown option " + arg);
            else paths.push_back(arg);
        }
        if (paths.empty()) paths = default_paths();
        if (paths.empty()) fail("no certificate files found");
        if (selftest_only) paths.resize(1);

        arithmetic_selftest();
        std::cout << "=== EXACT C++17 VERIFIER: CONGRUENT 3D CAPSULES (" << paths.size() << " certificate"
                  << (paths.size() == 1 ? "" : "s") << ") ===\n";
        Cert first;
        Result first_res;
        Fnv1a combined; // chained over the per-certificate digests in processing order
        for (size_t i = 0; i < paths.size(); ++i) {
            const std::string file = std::filesystem::path(paths[i]).filename().string();
            Result r;
            try {
                Cert ct = load_cert(paths[i]);
                r = verify_cert(ct);
                std::cout << "PASS " << file << " alpha=" << ct.alpha.to_string() << " L=" << ct.L << " D=" << ct.D
                          << " r_a=" << ct.r_a.to_string() << " bound=" << r.B9 << "/10^9 blocks=" << r.blocks
                          << " min_dd=" << std::fixed << std::setprecision(9) << r.margin
                          << " residual=0 digest=" << hex64(r.digest) << std::endl;
                if (i == 0) { first = std::move(ct); first_res = r; }
            } catch (const VerifyFail& e) {
                fail(file + ": " + e.what());
            }
            combined.put(hex64(r.digest));
        }
        std::cout << "--- negative controls on " << std::filesystem::path(paths[0]).filename().string() << " ---\n";
        const int n = run_negative_controls(first, first_res);
        std::cout << "ALL " << paths.size() << " CERTIFICATES VERIFIED; " << n << "/" << n
                  << " NEGATIVE CONTROLS REJECTED; combined_digest=" << hex64(combined.h) << "\n";
        return 0;
    } catch (const std::exception& e) {
        std::cout.flush();
        std::cerr << "VERIFICATION FAILED: " << e.what() << "\n";
        return 1;
    }
}
