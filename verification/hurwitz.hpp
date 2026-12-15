#pragma once
// Hurwitz integers are stored by their four doubled integral coordinates.
// Columns represent right quaternionic lines; matrices multiply on the left.
#ifdef NDEBUG
#error Compile without -DNDEBUG: assertions implement certificate checks.
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <limits>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <vector>
using std::array;
using std::map;
using std::set;
using std::vector;
using Q = array<int, 4>;
using V = array<Q, 3>;
using M = array<V, 3>;
inline const Q z{}, one{2, 0, 0, 0}, ii{0, 2, 0, 0}, jj{0, 0, 2, 0},
    kk{0, 0, 0, 2}, sig{1, 1, 1, 1};
Q operator+(Q a, const Q &b) {
  for (int i = 0; i < 4; i++)
    a[i] += b[i];
  return a;
}
Q operator-(Q a) {
  for (int &x : a)
    x = -x;
  return a;
}
Q operator-(Q a, const Q &b) { return a + (-b); }
Q conj(Q a) {
  for (int i = 1; i < 4; i++)
    a[i] = -a[i];
  return a;
}
Q hm(Q a, Q b) {
  auto [r, i, j, k] = a;
  auto [s, x, y, w] = b;
  Q t{r * s - i * x - j * y - k * w, r * x + i * s + j * w - k * y,
      r * y - i * w + j * s + k * x, r * w + i * y - j * x + k * s};
  for (int &n : t) {
    assert(n % 2 == 0);
    n /= 2;
  }
  return t;
}
int norm(Q a) {
  int n = 0;
  for (auto c : a)
    n += c * c;
  assert(n % 4 == 0);
  return n / 4;
}
bool hur(Q a) {
  for (int x : a)
    if ((x - a[0]) % 2)
      return false;
  return true;
}
vector<Q> small(int n) {
  vector<Q> out;
  int b = 0;
  while (b * b < 4 * n)
    ++b;
  for (int i = -b; i <= b; i++)
    for (int j = -b; j <= b; j++)
      for (int k = -b; k <= b; k++)
        for (int l = -b; l <= b; l++) {
          Q x{i, j, k, l};
          if (hur(x) && norm(x) <= n)
            out.push_back(x);
        }
  return out;
}
inline vector<Q> units;
M ident() {
  M a{};
  for (int i = 0; i < 3; i++)
    a[i][i] = one;
  return a;
}
M tr(Q b, Q a) {
  assert(2 * a[0] + 2 * norm(b) == 0);
  M g = ident();
  g[0][1] = -conj(b);
  g[0][2] = a;
  g[1][2] = b;
  return g;
}
M rot(Q l, Q m) {
  M g{};
  g[0][0] = g[2][2] = l;
  g[1][1] = m;
  return g;
}
M inv(const M &a) {
  M b;
  for (int i = 0; i < 3; i++)
    for (int j = 0; j < 3; j++)
      b[i][j] = conj(a[2 - j][2 - i]);
  return b;
}
V operator*(const M &a, const V &x) {
  V y{};
  for (int i = 0; i < 3; i++)
    for (int j = 0; j < 3; j++)
      y[i] = y[i] + hm(a[i][j], x[j]);
  return y;
}
M operator*(const M &a, const M &b) {
  M c{};
  for (int i = 0; i < 3; i++)
    for (int j = 0; j < 3; j++)
      for (int k = 0; k < 3; k++)
        c[i][j] = c[i][j] + hm(a[i][k], b[k][j]);
  return c;
}
Q inner(const V &a, const V &b) {
  return hm(conj(a[0]), b[2]) + hm(conj(a[1]), b[1]) + hm(conj(a[2]), b[0]);
}
const V inf{one, z, z};
const M I{V{z, z, one}, V{z, -one, z}, V{one, z, z}};
M pm(M a) {
  for (auto r : a)
    for (auto q : r)
      for (int i : q)
        if (i) {
          if (i < 0)
            for (auto &v : a)
              for (auto &x : v)
                x = -x;
          return a;
        }
  assert(false);
  return a;
}
map<Q, Q> unitCache;
V pt(V v) {
  int j = 2;
  while (j >= 0 && v[j] == z)
    --j;
  assert(j >= 0);
  Q c = v[j];
  auto it = unitCache.find(c);
  if (it == unitCache.end()) {
    Q best = c, u = one;
    for (Q t : units)
      if (hm(c, t) > best) {
        best = hm(c, t);
        u = t;
      }
    it = unitCache.emplace(c, u).first;
  }
  for (Q &a : v)
    a = hm(a, it->second);
  return v;
}
int flo(int x, int n) { return x / n - (x % n < 0); }
M reduceTranslation(const V &v) {
  int n = norm(v[2]);
  assert(n);
  Q y = hm(v[1], conj(v[2]));
  int l = -flo(y[3], n);
  Q b{l, l, l, l};
  for (int j = 0; j < 3; j++)
    b[j] -= 2 * flo(y[j] - y[3], 2 * n);
  int m = norm(b);
  Q a{-m, m % 2, m % 2, m % 2};
  Q x = hm(v[0] - hm(conj(b), v[1]) + hm(a, v[2]), conj(v[2]));
  for (int j = 1; j < 4; j++)
    a[j] -= 2 * flo(x[j], 2 * n);
  return tr(b, a);
}

// The order below agrees with the generators in hurwitz.m.
using W = vector<int>;
vector<M> generators() {
  Q a = hm(sig, sig);
  return {tr(one, a),  tr(ii, a),     tr(jj, a), tr(kk, a),    tr(sig, a),
          tr(z, ii),   tr(z, jj),     tr(z, kk), rot(one, ii), rot(one, sig),
          rot(ii, ii), rot(sig, sig), I};
}
const vector<M> letters = generators();
M evaluate(const W &word) {
  M result = ident();
  for (int t : word)
    result = result * (t > 0 ? letters.at(t - 1) : inv(letters.at(-t - 1)));
  return result;
}
void initUnits() {
  units = small(1);
  units.erase(std::find(units.begin(), units.end(), z));
  assert(units.size() == 24);
}
