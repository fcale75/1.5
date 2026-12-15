// Horoball cover in the quaternionic hyperbolic plane at height 229/256.
// Box coordinates have denominator D; coefficients of Hurwitz integers are
// doubled.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using Z = int64_t;
using V = array<int, 7>;
using Q = array<int, 4>;
constexpr Z D = 8192, DD = D * D, height = 229 * DD / 256;
struct Candidate {
  Q b;
  int parity;
  array<Q, 3> linear;
};
vector<Candidate> candidates;
Q mul(Q a, Q b) {
  auto [r, i, j, k] = a;
  auto [s, x, y, z] = b;
  return {r * s - i * x - j * y - k * z, r * x + i * s + j * z - k * y,
          r * y - i * z + j * s + k * x, r * z + i * y - j * x + k * s};
}
void init() {
  for (int i = -3; i <= 3; i++)
    for (int j = -3; j <= 3; j++)
      for (int k = -3; k <= 3; k++)
        for (int l = -3; l <= 3; l++) {
          Q b{i, j, k, l};
          int n = i * i + j * j + k * k + l * l;
          if ((i - j) % 2 || (i - k) % 2 || (i - l) % 2 || n > 12)
            continue;
          Candidate h{b, (n / 4) % 2, {}};
          Q c{i, -j, -k, -l};
          for (int a = 0; a < 4; a++) {
            Q e{};
            e[a] = 1;
            auto t = mul(c, e);
            for (int s = 0; s < 3; s++)
              h.linear[s][a] = t[s + 1];
          }
          candidates.push_back(h);
        }
  stable_sort(candidates.begin(), candidates.end(), [](auto a, auto b) {
    auto size = [](Q b) {
      int n = 0;
      for (int x : b)
        n += x * x;
      return n;
    };
    return size(a.b) < size(b.b);
  });
}
bool cover(const V &lo, const V &hi, const Candidate &c) {
  Z horizontal = height;
  for (int i = 0; i < 4; i++) {
    Z center = D * c.b[i] / 2;
    Z dx = max(abs(lo[i] - center), abs(hi[i] - center));
    horizontal += dx * dx;
  }
  if (horizontal >= 2 * DD)
    return false;
  // F bounds the numerator of the quartic inequality, with denominator D^4.
  Z F = horizontal * horizontal;
  for (int j = 0; j < 3; j++) {
    int low = lo[j + 4], high = hi[j + 4];
    for (int i = 0; i < 4; i++) {
      int v = c.linear[j][i];
      low += min(v * lo[i], v * hi[i]);
      high += max(v * lo[i], v * hi[i]);
    }
    // The central coordinate has the form 2*k+parity. Round the midpoint
    // to the nearest such value, taking the larger value at a tie.
    Z numerator = low + high - 2 * c.parity * D + 2 * D;
    Z k = numerator / (4 * D) - (numerator % (4 * D) < 0);
    Z center = (2 * k + c.parity) * D;
    Z dx = max(abs(low - center), abs(high - center));
    if (dx >= 2 * D)
      return false;
    F += dx * dx * DD;
    if (F >= 4 * DD * DD)
      return false;
  }
  return true;
}
long long nodes = 0, covered = 0;
int deepest = 0;
void check(V a, V b, int depth) {
  ++nodes;
  deepest = max(deepest, depth);
  if (b[0] < a[1] || b[1] < a[2] || b[2] < max(a[3], -b[3]) ||
      a[0] + a[1] + a[2] + max({0, a[3], -b[3]}) > D)
    return;
  for (auto &c : candidates)
    if (cover(a, b, c)) {
      covered++;
      return;
    }
  // Bisect the longest interval in the scaled coordinates of Appendix A.
  int split = 0;
  for (int i = 1; i < 7; i++)
    if ((b[i] - a[i]) * (split < 4 ? 2 : 1) >
        (b[split] - a[split]) * (i < 4 ? 2 : 1))
      split = i;
  if (b[split] - a[split] <= 1) {
    for (auto x : a)
      cerr << x << " ";
    cerr << "uncovered" << endl;
    exit(2);
  }
  auto x = b, y = a;
  x[split] = y[split] = (a[split] + b[split]) / 2;
  check(a, x, depth + 1);
  check(y, b, depth + 1);
}
int main() {
  init();
  check({0, 0, 0, -D / 2, -D, -D, -D}, {D / 2, D / 2, D / 2, D / 2, D, D, D},
        0);
  cout << nodes << " boxes, " << covered << " covered leaves, maximum depth "
       << deepest << "\n";
}
