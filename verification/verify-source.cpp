#include "hurwitz.hpp"
#include <cctype>
#include <string_view>
#include <unordered_map>
using std::string;
using std::string_view;
const vector<string> names = {"T1",  "Ti",  "Tj",   "Tk",  "Tsig", "Tvi", "Tvj",
                              "Tvk", "Ri",  "Rsig", "Ci",  "Csig", "Rj",  "Rk",
                              "Cj",  "Ck",  "I0",   "A2",  "A31",  "A32", "A33",
                              "A34", "A35", "A41",  "A42", "A43",  "A44", "A45",
                              "A46", "A47", "A48",  "A49", "A410"};
std::unordered_map<string, M> atoms, cache;
M mult(const M &a, const M &b) {
  static const M id = ident();
  if (a == id)
    return b;
  if (b == id)
    return a;
  return a * b;
}
M power(M a, int n) {
  if (n < 0)
    return power(inv(a), -n);
  M r = ident();
  while (n) {
    if (n % 2)
      r = mult(r, a);
    n /= 2;
    if (n)
      a = mult(a, a);
  }
  return r;
}
struct Parser {
  string_view s;
  size_t i = 0;
  M word() {
    M m = ident();
    for (;;) {
      M a = atom();
      m = mult(m, a);
      if (i == s.size() || s[i] != '*')
        return m;
      i++;
    }
  }
  M atom() {
    M a;
    if (s.at(i) == '(') {
      size_t j = i + 1;
      int depth = 1;
      while (depth) {
        char c = s.at(j++);
        depth += (c == '(') - (c == ')');
      }
      string key(s.substr(i + 1, j - i - 2));
      auto h = cache.find(key);
      if (h != cache.end())
        a = h->second;
      else {
        Parser p{key};
        a = p.word();
        if (p.i < key.size() && key[p.i] == ',') {
          p.i++;
          M b = p.word();
          a = inv(a) * inv(b) * a * b;
        }
        assert(p.i == key.size());
        cache.emplace(key, a);
      }
      i = j;
    } else {
      size_t j = i;
      while (j < s.size() && (std::isalnum(s[j]) || s[j] == '!'))
        j++;
      assert(j > i);
      a = atoms.at(string(s.substr(i, j - i)));
      i = j;
    }
    if (i < s.size() && s[i] == '^') {
      i++;
      bool par = s.at(i) == '(';
      i += par;
      int sign = 1, n = 0;
      if (s.at(i) == '-') {
        sign = -1;
        i++;
      }
      assert(std::isdigit(s.at(i)));
      while (i < s.size() && std::isdigit(s[i]))
        n = n * 10 + s[i++] - '0';
      if (par) {
        assert(s.at(i) == ')');
        i++;
      }
      a = power(a, sign * n);
    }
    return a;
  }
  M run() {
    M m = word();
    assert(i == s.size());
    return m;
  }
};
void setup() {
  vector<M> a(33);
  for (int i = 0; i < 12; i++)
    a[i] = letters[i];
  a[12] = rot(one, jj);
  a[13] = rot(one, kk);
  a[14] = rot(jj, jj);
  a[15] = rot(kk, kk);
  a[16] = I;
  a[17] = M{V{-one, z, ii + jj}, V{z, one, z}, V{ii + jj, z, one}};
  a[18] = evaluate({13, -6, 7, -8, 13});
  a[19] = inv(a[18]);
  a[20] = evaluate({13, 5, -4, -1, 7, 13});
  a[21] = evaluate({13, 4, -8, -7, -7, 13});
  a[22] = evaluate({13, -5, 4, 2, -8, -8, -8, -7, -7, -6, 13});
  a[23] = M{V{ii, z, one}, V{z, -one, z}, V{one + one, z, -ii}};
  a[24] = M{V{ii + jj + kk, z, one + one}, V{z, -one, z},
            V{one + one, z, -(ii + jj + kk)}};
  a[25] = evaluate({13, 2, -1, -8, -7, 13});
  a[26] = evaluate({13, 4, 2, -8, -8, -7, -7, -7, 13});
  a[27] = evaluate({13, -4, 2, -8, 7, 7, -6, 13});
  a[28] = evaluate({13, 2, 1, -8, -8, -6, 13});
  a[29] = evaluate({13, 3, -1, 8, -6, 13});
  a[30] = evaluate({13, 4, 3, -7, -7, 6, 13});
  a[31] = evaluate({13, -4, 3, 8, 7, -6, -6, 13});
  a[32] = evaluate({13, 3, 1, -7, 13});
  for (int i = 0; i < 33; i++) {
    assert(a[i] * inv(a[i]) == ident());
    atoms[names[i]] = a[i];
    atoms[names[i] + "inv"] = inv(a[i]);
  }
  atoms["Id"] = atoms["F!1"] = ident();
}
int main(int argc, char **argv) {
  assert(argc == 2);
  setup();
  int total = 0;
  for (int file = 1; file <= 10; file++) {
    std::ifstream f(string(argv[1]) + "/mondo" + std::to_string(file) + ".m");
    assert(f);
    string line;
    int n = 0;
    bool used = false;
    vector<int> declared;
    while (std::getline(f, line)) {
      if (line.rfind("rels := {", 0) == 0) {
        size_t i = 0;
        while ((i = line.find('R', i)) != string::npos) {
          char *end;
          int j = std::strtol(line.c_str() + i + 1, &end, 10);
          assert(end > line.c_str() + i + 1);
          declared.push_back(j);
          i = end - line.c_str();
        }
        used = true;
        continue;
      }
      if (line.size() < 2 || line[0] != 'R' || !std::isdigit(line[1]))
        continue;
      int id = std::stoi(line.substr(1));
      int expect = n < 72 ? n + 1 : (file - 1) * 96848 + n + 1;
      assert(id == expect);
      n++;
      if (file > 1 && id <= 72)
        continue;
      size_t start = line.find(" := ") + 4, mid = line.find(" = ", start),
             last = line.find(';', mid);
      assert(mid != string::npos && last != string::npos);
      string_view s = line;
      M a = Parser{s.substr(start, mid - start)}.run(),
        b = Parser{s.substr(mid + 3, last - mid - 3)}.run();
      if (pm(a) != pm(b)) {
        std::cerr << "matrix failure R" << id << std::endl;
        return 1;
      }
      total++;
    }
    assert(n == 96920 && used && declared.size() == 96920);
    for (int i = 0; i < n; i++)
      assert(declared[i] == (i < 72 ? i + 1 : (file - 1) * 96848 + i + 1));
    std::cout << file << " verified through R" << 72 + file * 96848
              << std::endl;
  }
  std::cout << "Verified " << total << " distinct numbered equations."
            << std::endl;
}
