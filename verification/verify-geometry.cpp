// Finite checks in the proof of the Hurwitz modular group presentation.
#include "hurwitz.hpp"
#include <queue>

// Each word takes infinity to the endpoint of the corresponding edge.
const vector<W> edgeWords = {{13},
                             {13, -7, -8, 13},
                             {13, -5, -8, 13},
                             {13, -5, -1, 13},
                             {13, 1, 5, 13},
                             {13, -8, -8, 13},
                             {13, -4, -2, 7, 13},
                             {13, -3, -4, -6, 13},
                             {13, -4, 5, 5, -4, 13}};

V residue(const V &v) { return pt(reduceTranslation(v) * v); }
bool divideExactly(Q &q, int n) {
  for (int k : q)
    if (k % n)
      return false;
  for (int &k : q)
    k /= n;
  return hur(q);
}
bool rightDivisor(Q a, Q d) {
  Q product = hm(a, conj(d));
  return divideExactly(product, norm(d));
}
const vector<Q> ball = small(4);
bool primitive(const V &v) {
  // A common right divisor divides the last coordinate, whose norm is at
  // most 4.
  for (Q d : ball)
    if (norm(d) > 1 && rightDivisor(v[2], d) && rightDivisor(v[1], d) &&
        rightDivisor(v[0], d))
      return false;
  return true;
}
set<Q> bottoms() {
  set<Q> result;
  for (Q c : ball)
    if (c != z)
      result.insert(pt(V{z, z, c})[2]);
  assert(result.size() == 7);
  return result;
}
set<V> primitiveResidues() {
  set<V> result;
  for (Q c : bottoms()) {
    int n = norm(c);
    for (Q y : small(7 * n)) {
      Q h = hm(y, conj(c));
      if (h[3] < 0 || h[3] >= n)
        continue;
      bool inside = true;
      for (int i = 0; i < 3; i++)
        if (h[i] - h[3] < 0 || h[i] - h[3] >= 2 * n)
          inside = false;
      if (!inside)
        continue;
      for (int i = 0; i < 2 * n; i++)
        for (int j = 0; j < 2 * n; j++)
          for (int k = 0; k < 2 * n; k++) {
            Q top{-norm(y), i, j, k}; // x*conj(c) in doubled coordinates
            if (!hur(top))
              continue;
            Q x = hm(top, c);
            if (!divideExactly(x, n))
              continue;
            V v{x, y, c};
            if (!primitive(v))
              continue;
            assert(residue(v) == v && inner(v, v) == z);
            result.insert(v);
          }
    }
  }
  return result;
}

vector<V> common(const V &v, const set<V> &residues) {
  set<V> result;
  Q c = v[2];
  int n = norm(c);
  for (Q t : bottoms()) {
    Q center = hm(hm(v[1], conj(c)), t); // n times horizontal center
    for (int i = -6; i <= 6; i++)
      for (int j = -6; j <= 6; j++)
        for (int k = -6; k <= 6; k++)
          for (int l = -6; l <= 6; l++) {
            Q y{flo(center[0], n) + i, flo(center[1], n) + j,
                flo(center[2], n) + k, flo(center[3], n) + l};
            if (!hur(y))
              continue;
            int distance = 0;
            for (int s = 0; s < 4; s++) {
              int e = n * y[s] - center[s];
              distance += e * e;
            }
            if (distance > 32 * n * n)
              continue;
            for (Q h : ball) {
              if (h == z || distance != -4 * n * hm(conj(t), hm(c, h))[0])
                continue;
              Q x = hm(c, h - hm(conj(v[1]), y) - hm(conj(v[0]), t));
              if (!divideExactly(x, n))
                continue;
              V w{x, y, t};
              assert(inner(w, w) == z && inner(v, w) == h);
              if (residues.count(residue(w)))
                result.insert(w);
            }
          }
  }
  return {result.begin(), result.end()};
}
int level(const V &a, const V &b) { return norm(inner(a, b)); }
int triangleType(const V &a, const V &b, const V &c) {
  assert(level(a, b) == 1 && level(b, c) == 1 && level(c, a) == 1);
  return hm(hm(inner(a, b), inner(b, c)), inner(c, a))[0]; // twice real part
}
void unitTriangles() {
  V zero{z, z, one}, face{hm(sig, sig), one, one};
  for (V extra : {V{ii, z, one}, V{-one, one + ii, one}}) {
    assert(inner(extra, extra) == z);
    assert(triangleType(inf, zero, face) == -1);
    assert(triangleType(inf, face, extra) == -1 &&
           triangleType(zero, face, extra) == -1);
    assert(triangleType(inf, zero, extra) == extra[0][0]);
  }
  // Classify unordered triangles with the base edge fixed as a set.
  set<V> vertices;
  for (Q a : units)
    for (Q b : small(2))
      if (norm(b) == -a[0])
        vertices.insert(V{a, b, one});
  set<V> unseen = vertices;
  vector<int> types;
  while (!unseen.empty()) {
    V v = *unseen.begin();
    types.push_back(triangleType(inf, zero, v));
    for (Q l : units)
      for (Q m : units)
        for (M f : {ident(), I}) {
          V w = pt(rot(l, m) * f * v);
          assert(vertices.count(w));
          unseen.erase(w);
        }
  }
  std::sort(types.begin(), types.end());
  assert((types == vector<int>{-2, -1, 0}));
}
void presentationWords() {
  M d = evaluate({-12, 11, -10}), c = letters[11], a = I * d,
    b = evaluate({13, 1, 10, 10});
  assert(d == rot(hm(conj(sig), ii), hm(hm(conj(sig), ii), conj(sig))));
  assert(pm(d * d * d) == ident() && pm(d) != ident());
  assert(I * d == d * I);
  assert(b * b * b == rot(-conj(sig), -conj(sig)));
  assert(triangleType(inf, b * inf, b * b * inf) == -1);
  vector<M> queue{ident()};
  set<M> seen{ident()};
  for (size_t i = 0; i < queue.size(); i++)
    for (M g : {d, c}) {
      M x = pm(queue[i] * g);
      if (seen.insert(x).second)
        queue.push_back(x);
    }
  assert(seen.size() == 288);
  assert(pm(inv(d) * inv(c) * d * inv(c) * d * inv(c) * inv(d)) ==
         pm(letters[8]));
  assert(pm(inv(d) * c * d * c * inv(d)) == pm(letters[9]));
  assert(pm(d * inv(c) * inv(d) * c) == pm(letters[10]));
  assert(pm(a * a * a) == pm(I) && pm(a * a * a * a) == pm(d));
  M t = letters[0], ri = letters[8], ci = letters[10];
  M rj = c * ri * inv(c), rk = c * rj * inv(c);
  assert(pm(I * b * inv(letters[9] * letters[9])) == pm(t));
  for (int i = 0; i < 4; i++) {
    M r = vector<M>{ri, rj, rk, letters[9]}[i];
    assert(pm(r * t * inv(r)) == pm(letters[1 + i]));
  }
  M vi = ri * ri * t * inv(ri * ri) * t * ci * t * inv(ci) * inv(t);
  assert(pm(vi) == pm(letters[5]));
  assert(pm(c * vi * inv(c)) == pm(letters[6]));
  assert(pm(c * c * vi * inv(c * c)) == pm(letters[7]));
}
int main() {
  initUnits();
  set<V> residues = primitiveResidues(), covered;
  std::cout << "Primitive translation residues: " << residues.size() << "\n";
  assert(residues.size() == 136);
  std::cout << "row level stabilizer common unit unit_edges need_cone "
               "min_cones max_cones\n";
  int total = 0, needCone = 0;
  for (size_t index = 0; index < edgeWords.size(); index++) {
    M lift = evaluate(edgeWords[index]);
    assert(lift * inv(lift) == ident());
    V v = pt(lift * inf);
    set<V> orbit;
    for (Q l : units)
      for (Q m : units)
        orbit.insert(residue(rot(l, m) * v));
    for (V u : orbit) {
      assert(residues.count(u));
      assert(covered.insert(u).second);
    }
    assert(288 % orbit.size() == 0);
    vector<V> neighbors = common(v, residues), via;
    for (V w : neighbors)
      if (level(inf, w) == 1 && level(v, w) == 1)
        via.push_back(w);
    assert(!via.empty());
    vector<vector<int>> adj(via.size());
    int edgeCount = 0;
    for (int i = 0; i < int(via.size()); i++)
      for (int j = 0; j < i; j++)
        if (level(via[i], via[j]) == 1) {
          adj[i].push_back(j);
          adj[j].push_back(i);
          edgeCount++;
        }
    set<int> visited{0};
    std::queue<int> work;
    work.push(0);
    while (!work.empty()) {
      int j = work.front();
      work.pop();
      for (int k : adj[j])
        if (visited.insert(k).second)
          work.push(k);
    }
    assert(visited.size() == via.size());
    int needed = 0, least = 999, most = 0;
    for (V w : neighbors) {
      int unitSides =
          (level(inf, v) == 1) + (level(inf, w) == 1) + (level(v, w) == 1);
      if (unitSides >= 2)
        continue;
      int cones = 0;
      for (V y : via)
        if (level(w, y) == 1)
          cones++;
      assert(cones > 0);
      least = std::min(least, cones);
      most = std::max(most, cones);
      needed++;
    }
    total += neighbors.size();
    needCone += needed;
    std::cout << index << " " << level(inf, v) << " " << 288 / orbit.size()
              << " " << neighbors.size() << " " << via.size() << " "
              << edgeCount << " " << needed << " " << least << " " << most
              << "\n";
  }
  assert(covered == residues);
  std::cout << "Total configurations: " << total
            << "; requiring a cone: " << needCone << "\n";
  unitTriangles();
  presentationWords();
  std::cout << "Unit triangle orbits, both tetrahedra, and generator "
               "identities verified.\n";
}
