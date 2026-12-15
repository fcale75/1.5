// Exact cap-covering test for the nonvertical edges in the common-neighbor
// lemma. Compile with C++17, assertions enabled, and hurwitz.hpp in the include
// path.
#include "hurwitz.hpp"
#include <cstdint>
using Integer = std::int64_t;
using Wide = __int128_t;
using Row = array<Integer, 4>;
struct Plane {
  Row normal;
  Integer rhs;
}; // normal . point >= rhs
struct Sphere {
  int scale;
  Q center;
  int radiusSquared;
}; // N(scale*x-center)=D

Q multiple(Q u, int k) {
  for (int &a : u)
    a *= k;
  return u;
}
bool divide(Q v, int d, Q &out) {
  for (int i = 0; i < 4; i++) {
    if (v[i] % d)
      return false;
    out[i] = v[i] / d;
  }
  return hur(out);
}
Q canonical(Q q) {
  Q best = q;
  for (auto r : units)
    best = std::max(best, hm(q, r));
  return best;
}
Sphere sphere(const V &v, Q t, Q h) {
  const auto &[a, b, c] = v;
  if (norm(c) == 3)
    return {3, hm(c, h) - hm(hm(c, conj(a)) + one, t),
            -hm(conj(t), hm(c, h))[0]};
  return {2, h - hm(conj(a) + one, t), -hm(conj(t), h)[0]};
}
vector<V> commonUnits(const V &v, Q k) {
  vector<V> result;
  for (Q h : units) {
    Q y0;
    if (!divide(hm(v[1], h - conj(v[0])), norm(v[1]), y0))
      continue;
    const auto [m, f, D] = sphere(v, one, h);
    if (D < 0)
      continue;
    // N(x) <= 2(N(f)+D)/m^2 by the triangle inequality.
    for (Q x : small(2 * (norm(f) + D) / (m * m))) {
      if (norm(multiple(x, m) - f) != D)
        continue;
      V u{x, y0 - hm(k, x), one};
      assert(inner(u, u) == z && inner(v, u) == h);
      result.push_back(u);
    }
  }
  return result;
}
vector<Plane> inequalities(const Sphere &s, Q k, Q y0, Q t, int threshold,
                           const vector<V> &unitsAtEdge) {
  vector<Plane> out;
  for (int i = 0; i < 4; i++)
    for (int sign : {-1, 1}) {
      Row a{};
      a[i] = sign;
      out.push_back({a, -4});
    }
  for (const auto &u : unitsAtEdge) {
    Q L = one - hm(conj(u[1]), k), M = hm(conj(u[0]), t) + hm(conj(u[1]), y0);
    Q v = hm(L, s.center) + multiple(M, s.scale), a = hm(conj(L), v);
    // a contains the four doubled coordinates, precisely the real plane normal.
    out.push_back(
        {{a[0], a[1], a[2], a[3]},
         s.scale * s.scale * threshold - norm(L) * s.radiusSquared - norm(v)});
  }
  return out;
}
Integer dot(const Row &a, const Row &b) {
  return std::inner_product(a.begin(), a.end(), b.begin(), Integer(0));
}
Row cofactors(const Row &a, const Row &b, const Row &c) {
  Row d{};
  for (int i = 0; i < 4; i++) {
    int x = (i + 1) % 4, y = (i + 2) % 4, z = (i + 3) % 4;
    Integer minor = a[x] * (b[y] * c[z] - b[z] * c[y]) -
                    a[y] * (b[x] * c[z] - b[z] * c[x]) +
                    a[z] * (b[x] * c[y] - b[y] * c[x]);
    d[i] = i % 2 ? -minor : minor;
  }
  return d;
}
struct Fraction {
  Integer numerator = 0, denominator = 1;
};
// Enumerate vertices of a bounded polytope. Compare all fractions exactly.
bool measure(const vector<Plane> &planes, int D, Fraction &maximum) {
  bool nonempty = false;
  for (size_t i = 0; i < planes.size(); i++)
    for (size_t j = 0; j < i; j++)
      for (size_t k = 0; k < j; k++) {
        const auto &a = planes[i], &b = planes[j], &c = planes[k];
        Row abc = cofactors(a.normal, b.normal, c.normal);
        for (size_t l = 0; l < k; l++) {
          const auto &d = planes[l];
          Integer det = dot(abc, d.normal);
          if (!det)
            continue;
          Row bcd = cofactors(b.normal, c.normal, d.normal),
              acd = cofactors(a.normal, c.normal, d.normal),
              abd = cofactors(a.normal, b.normal, d.normal);
          Row vertex;
          for (int e = 0; e < 4; e++)
            vertex[e] = abc[e] * d.rhs - bcd[e] * a.rhs + acd[e] * b.rhs -
                        abd[e] * c.rhs;
          if (det < 0) {
            det = -det;
            for (auto &x : vertex)
              x = -x;
          }
          if (std::any_of(planes.begin(), planes.end(), [&](const Plane &p) {
                return dot(vertex, p.normal) < det * p.rhs;
              }))
            continue;
          nonempty = true;
          assert(D > 0);
          Integer g = det;
          for (auto x : vertex)
            g = std::gcd(g, x);
          for (auto &x : vertex)
            x /= g;
          const Integer den = det / g;
          Integer num = dot(vertex, vertex), denom = den * den * D;
          assert(num < denom);
          if (Wide(num) * maximum.denominator >
              Wide(maximum.numerator) * denom) {
            const auto divisor = std::gcd(num, denom);
            maximum = {num / divisor, denom / divisor};
          }
        }
      }
  return nonempty;
}
struct Counts {
  int phases = 0, nonempty = 0;
  Fraction maximum;
};
void check(int row, const V &v) {
  Q k;
  assert(divide(hm(v[1], conj(v[2])), norm(v[1]), k));
  auto adjacent = commonUnits(v, k);
  int minDegree = adjacent.size();
  for (const auto &u : adjacent) {
    int d = 0;
    for (const auto &u1 : adjacent)
      d += (norm(inner(u, u1)) == 1);
    minDegree = std::min(minDegree, d);
  }
  assert(adjacent.size() == (row == 2 ? 15 : 8) &&
         minDegree == (row == 2 ? 8 : 7));
  std::cout << "edge " << row << ", " << adjacent.size()
            << " common units, minimum link degree " << minDegree << '\n';
  int n = norm(v[2]);
  auto shortVectors = small(n);
  set<Q> last;
  for (Q t : shortVectors)
    if (t != z)
      last.insert(canonical(t));
  map<array<int, 2>, Counts> results;
  for (Q t : last)
    for (Q h : shortVectors) {
      int A = norm(t), B = norm(h);
      if (!B || A + B == 2)
        continue;
      Q y0;
      if (!divide(hm(v[1], h - hm(conj(v[0]), t)), norm(v[1]), y0))
        continue;
      auto s = sphere(v, t, h);
      if (s.radiusSquared < 0)
        continue;
      assert(s.radiusSquared <= (row == 2 ? 10 : 8));
      auto &result = results[{std::min(A, B), std::max(A, B)}];
      result.phases++;
      int threshold = (row != 2 && A % 2 == 0) ? 3 : 2;
      if (measure(inequalities(s, k, y0, t, threshold, adjacent),
                  s.radiusSquared, result.maximum))
        result.nonempty++;
    }
  for (const auto &[ab, r] : results) {
    std::cout << "  " << ab[0] << "," << ab[1] << "   " << r.phases
              << " pairs, " << r.nonempty << " nonempty";
    if (r.nonempty)
      std::cout << ", max |z|^2/D = " << r.maximum.numerator << '/'
                << r.maximum.denominator;
    std::cout << '\n';
  }
}
int main() {
  initUnits();
  check(2, {Q{-1, 1, 1, 1}, -one, Q{3, 1, -1, 1}});
  check(6, {Q{-1, 1, -1, 1}, Q{-2, 0, 0, -2}, multiple(one, 2)});
  check(7, {Q{-1, 1, 1, 1}, Q{-2, 0, 0, -2}, multiple(one, 2)});
}
