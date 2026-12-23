// Searches for prefixes 1, ..., K of a tiling by different squares that stay connected, finds none,
// and writes the refutation as certificates for `ConnectedSquares.run`.
//
// Usage: certificates K LIMIT OUT.  Subtrees become pieces of their own so that
// certificates stay near LIMIT digits. OUT gets one line per piece: its number, m, the squares, the corners, the
// numbers of the pieces it uses, and the certificate in hexadecimal.
#include <bits/stdc++.h>
using namespace std;

const int INF = 1000000;
int K = 25;
struct Sq { int s, x, y; };
typedef array<int, 3> Key;  // cell (x, y) and direction: bit 0 left, bit 1 down
struct Corner { Key k; int room, lb; };
struct Search { int m; bitset<512> used; vector<Sq> st; map<Key, int> low; };

static Sq tile(const Key &c, int s) {
  return {s, c[2] & 1 ? c[0] - s + 1 : c[0], c[2] & 2 ? c[1] - s + 1 : c[1]};
}
static bool meets(const Sq &a, const Sq &b) {
  return a.x < b.x + b.s && b.x < a.x + a.s && a.y < b.y + b.s && b.y < a.y + a.s;
}
static bool touches(const Sq &a, const Sq &b) {
  return a.x <= b.x + b.s && b.x <= a.x + a.s && a.y <= b.y + b.s && b.y <= a.y + a.s;
}
static bool has(const Sq &a, int x, int y) {
  return a.x <= x && x < a.x + a.s && a.y <= y && y < a.y + a.s;
}
static bool fits(const Key &c, const Sq &q) {
  Sq t = tile(c, q.s);
  return t.x == q.x && t.y == q.y;
}
static int unused(const Search &a, int s) {
  s = max(s, a.m);
  while (a.used[s]) s++;
  return s;
}
static Search with(const Search &a, Sq q) {
  Search b = a;
  b.st.push_back(q);
  b.used[q.s] = 1;
  return b;
}
static int neighbour(const vector<Sq> &st, int x, int y) {
  for (int i = st.size() - 1; i >= 0; i--) if (has(st[i], x, y)) return i;
  return -1;
}
static bool isCorner(const vector<Sq> &st, size_t n, const Key &k) {
  bool h = false, v = false;
  for (size_t i = 0; i < n; i++) {
    if (has(st[i], k[0], k[1])) return false;
    h |= has(st[i], k[0] + (k[2] & 1 ? 1 : -1), k[1]);
    v |= has(st[i], k[0], k[1] + (k[2] & 2 ? 1 : -1));
  }
  return h && v;
}
static void corners(const Search &a, vector<Corner> &C) {
  C.clear();
  int N = a.st.size();
  static thread_local vector<Sq> r;
  r.resize(N);
  for (int t = 0; t < 4; t++) {
    for (int i = 0; i < N; i++) {
      r[i] = a.st[i];
      if (t & 1) r[i].x = -r[i].x - r[i].s;
      if (t & 2) r[i].y = -r[i].y - r[i].s;
    }
    for (int i = 0; i < N; i++) {
      int x = r[i].x + r[i].s, y0 = r[i].y, y1 = y0 + r[i].s;
      for (int j = 0; j < N; j++) {
        int y = r[j].y + r[j].s;
        if (y < y0 || y >= y1 || x < r[j].x || x >= r[j].x + r[j].s) continue;
        int room = INF;
        for (int k = 0; k < N && room > 0; k++) {
          int u = r[k].x - x, v = r[k].y - y;
          if (u + r[k].s > 0 && v + r[k].s > 0) room = min(room, max(u, v));
        }
        if (room <= 0) continue;
        Key key{t & 1 ? -x - 1 : x, t & 2 ? -y - 1 : y, t};
        auto it = a.low.find(key);
        C.push_back({key, room, unused(a, it == a.low.end() ? 0 : it->second)});
      }
    }
  }
}

// The tiles at A and B, of sides at least a and b, meet and cannot be one tile.
// `help` is a placed square that shows it, if one is needed.
static bool clash(const vector<Sq> &st, const Key &A, int a, const Key &B, int b, int &help) {
  help = 0;
  if (A == B || !meets(tile(A, a), tile(B, b))) return false;
  int d = A[2] ^ B[2];
  if (!d) return true;
  int s = d & 1 ? (A[2] & 1 ? A[0] - B[0] : B[0] - A[0]) + 1
                : (A[2] & 2 ? A[1] - B[1] : B[1] - A[1]) + 1;
  if (s < a || s < b) return true;
  Sq p = tile(A, s), q = tile(B, s);
  if (p.x != q.x || p.y != q.y) return true;
  for (size_t i = 0; i < st.size(); i++)
    if (st[i].s == s || meets(p, st[i])) { help = i; return true; }
  return false;
}
static bool dead(const Search &a, vector<Corner> &C) {
  corners(a, C);
  int h;
  for (auto &c : C) if (c.lb > c.room) return true;
  for (size_t i = 0; i < C.size(); i++) for (size_t j = i + 1; j < C.size(); j++)
    if (clash(a.st, C[i].k, C[i].lb, C[j].k, C[j].lb, h)) return true;
  return false;
}

struct Leaf { bool two = false; Key c{}, d{}; int a = 0, b = 0; };  // bounds a at c, b at d
static Leaf blockedLeaf(const Corner &c) { Leaf l; l.c = c.k; l.a = c.room + 1; return l; }
// The cheapest contradiction in a dead state.
static Leaf leaf(const Search &a, const vector<Corner> &C) {
  Leaf best;
  int bc = INF, h, m = a.m;
  auto cost = [&](int b) { return 6 + 4 * max(0, b - m); };
  for (auto &c : C) if (c.lb > c.room && cost(c.room + 1) < bc)
    bc = cost(c.room + 1), best = blockedLeaf(c);
  for (size_t i = 0; i < C.size(); i++) for (size_t j = i + 1; j < C.size(); j++) {
    int p = C[i].lb, q = C[j].lb;
    if (!clash(a.st, C[i].k, p, C[j].k, q, h)) continue;
    while (p > m && clash(a.st, C[i].k, p - 1, C[j].k, q, h)) p--;
    while (q > m && clash(a.st, C[i].k, p, C[j].k, q - 1, h)) q--;
    if (cost(p) + cost(q) < bc) {
      bc = cost(p) + cost(q);
      best.two = true; best.c = C[i].k; best.d = C[j].k; best.a = p; best.b = q;
    }
  }
  return best;
}

typedef map<Key, int> Need;
struct Node;
struct Step {
  enum { RAISE, FORCE, GROW } kind;
  Key k{}; int s = 0; Leaf l;             // RAISE: side s is impossible at k. FORCE: only side s is possible
  vector<pair<int, Leaf>> others;   // FORCE: the other sides
  size_t before = 0; bool keep = true; Need need;
};
struct Node {
  vector<Step> steps;
  enum { LEAF, APART, NEXT } end;
  Leaf l; int side = 0;
  vector<pair<Key, unique_ptr<Node>>> at;
  vector<pair<Sq, unique_ptr<Node>>> away;
  Need need, cover;  // bounds used anywhere, and those used to exclude positions
};

// All sides up to m + reach are tried at a corner with much room.
static int reach(int m) { return m < 23 ? 11 : 49; }

// Search from a; true if a contradiction was found without placing the next square.
static bool propagate(Search &a, Node &n) {
  vector<Corner> C, D;
  for (;;) {
    if (dead(a, C)) { n.end = Node::LEAF; n.l = leaf(a, C); return true; }
    bool change = false, placed = false;
    for (auto &c : C) {
      int lb = c.lb;
      for (;;) {
        if (lb > c.room) { n.end = Node::LEAF; n.l = blockedLeaf(c); return true; }
        if (lb > a.m + reach(a.m) && c.room > 60) break;
        Search b = with(a, tile(c.k, lb));
        if (!dead(b, D)) break;
        Step s; s.kind = Step::RAISE; s.k = c.k; s.s = lb; s.l = leaf(b, D); s.before = a.st.size();
        n.steps.push_back(s);
        lb = unused(a, lb + 1);
      }
      if (lb > c.lb) { a.low[c.k] = lb; c.lb = lb; change = true; }
      if (c.room > 60) continue;
      vector<pair<int, Leaf>> others;
      bool only = true;
      for (int s = lb + 1; s <= c.room && only; s++) {
        if (a.used[s]) continue;
        Search b = with(a, tile(c.k, s));
        if (dead(b, D)) others.push_back({s, leaf(b, D)}); else only = false;
      }
      if (only) {
        Step s; s.kind = Step::FORCE; s.k = c.k; s.s = lb; s.l = blockedLeaf(c); s.others = others;
        s.before = a.st.size();
        n.steps.push_back(s);
        a = with(a, tile(c.k, lb));
        placed = true;
        break;
      }
    }
    if (!placed && !change) return false;
  }
}

static void addNeed(Need &n, const Key &k, int b) { int &v = n[k]; v = max(v, b); }
static void addNeed(Need &n, const Leaf &l) {
  addNeed(n, l.c, l.a);
  if (l.two) addNeed(n, l.d, l.b);
}
static void restrict(Need &n, const vector<Sq> &st, size_t len) {
  for (auto it = n.begin(); it != n.end();)
    if (isCorner(st, len, it->first)) ++it; else it = n.erase(it);
}

static int lineEnd(const Key &k, int b, bool v) {
  Sq t = tile(k, b);
  return v ? t.y + b : t.x + b;
}
static vector<array<int, 4>> lines(const Sq &q, int m) {  // vertical?, fixed, low, high
  return {{1, q.x - m, q.y - m, q.y + q.s}, {1, q.x + q.s, q.y - m, q.y + q.s},
          {0, q.y - m, q.x - m, q.x + q.s}, {0, q.y + q.s, q.x - m, q.x + q.s}};
}

long nodes = 0, survivors = 0;
static unique_ptr<Node> solve(Search a) {
  nodes++;
  auto n = make_unique<Node>();
  vector<Corner> C;
  for (;;) {
    bool grew = false;
    while (a.used[a.m]) {
      Sq q{}; bool t = false;
      for (auto &p : a.st) if (p.s == a.m) q = p;
      for (auto &p : a.st) if (p.s < a.m && touches(p, q)) t = true;
      if (!t && a.m <= K) { n->end = Node::APART; n->side = a.m; goto done; }
      Step s; s.kind = Step::GROW; s.before = a.st.size();
      n->steps.push_back(s);
      a.m++;
      grew = true;
    }
    if (!grew) break;
    if (propagate(a, *n)) goto done;
  }
  if (a.m > K) { survivors++; n->end = Node::APART; n->side = 0; return n; }
  {
    n->end = Node::NEXT;
    int m = a.m;
    corners(a, C);
    for (auto &c : C) if (c.lb == m) {
      auto ch = solve(with(a, tile(c.k, m)));
      for (auto &e : ch->need) addNeed(n->need, e.first, e.second);
      addNeed(n->need, c.k, m);
      n->at.push_back({c.k, move(ch)});
      c.lb = m + 1;
      a.low[c.k] = m + 1;
    }
    Need &wn = n->cover;
    set<pair<int, int>> seen;
    for (auto &q : a.st) if (q.s < m) for (auto &l : lines(q, m)) for (int t = l[2]; t <= l[3];) {
      Sq p = l[0] ? Sq{m, l[1], t} : Sq{m, t, l[1]};
      int end = -1; const Corner *by = 0;
      for (auto &r : a.st) if (meets(r, p)) end = max(end, l[0] ? r.y + r.s : r.x + r.s);
      if (end < 0) {
        int bestb = INF;
        for (auto &c : C) if (meets(tile(c.k, c.lb), p)) {
          int b = c.lb, e = lineEnd(c.k, b, l[0]);
          while (b > m + 1 && meets(tile(c.k, b - 1), p) && lineEnd(c.k, b - 1, l[0]) == e) b--;
          if (e > end || (e == end && b < bestb)) end = e, bestb = b, by = &c;
        }
        if (by) addNeed(wn, by->k, bestb);
      }
      if (end >= 0) { t = end; continue; }
      if (seen.insert({p.x, p.y}).second) {
        auto ch = solve(with(a, p));
        for (auto &e : ch->need) addNeed(n->need, e.first, e.second);
        n->away.push_back({p, move(ch)});
      }
      t++;
    }
    for (auto &e : wn) addNeed(n->need, e.first, e.second);
  }
done:
  if (n->end == Node::LEAF) addNeed(n->need, n->l);
  restrict(n->need, a.st, a.st.size());
  for (int i = n->steps.size() - 1; i >= 0; i--) {
    Step &s = n->steps[i];
    restrict(n->need, a.st, s.before);
    if (s.kind == Step::RAISE) {
      auto it = n->need.find(s.k);
      s.keep = it != n->need.end() && it->second > s.s;
      if (s.keep) { addNeed(n->need, s.l); restrict(n->need, a.st, s.before); }
    } else if (s.kind == Step::FORCE) {
      addNeed(n->need, s.k, s.s);
      for (auto &o : s.others) addNeed(n->need, o.second);
      addNeed(n->need, s.l);
      n->need[s.k] = min(n->need[s.k], s.s);
      restrict(n->need, a.st, s.before);
    }
    s.need = n->need;
  }
  return n;
}

// ---------------------------------------------------------------- writing

struct Fact { Key k; int b; };
struct Ctx { int m; vector<Sq> st; vector<Fact> f; };
struct Out { vector<int> d; vector<pair<size_t, int>> uses; };
struct Piece { Ctx c; Out o; };
vector<Piece> pieces;
size_t LIMIT;
long ops[12];

static void op(Out &o, int k) { ops[k]++; o.d.push_back(k); }
static int factAt(const Ctx &c, const Key &k) {
  for (int i = c.f.size() - 1; i >= 0; i--) if (c.f[i].k == k) return i;
  return -1;
}
static int sqIx(const Ctx &c, int i) { return c.st.size() - 1 - i; }
static int factIx(const Ctx &c, int i) { return c.f.size() - 1 - i; }
static int side(const Ctx &c, int s) {
  for (size_t i = 0; i < c.st.size(); i++) if (c.st[i].s == s) return i;
  fprintf(stderr, "side %d is not placed\n", s);
  abort();
}
static int ensure(Ctx &c, Out &o, const Key &k, int b) {
  int i = factAt(c, k);
  if (i < 0) {
    if (!isCorner(c.st, c.st.size(), k)) { fprintf(stderr, "no corner\n"); abort(); }
    op(o, 8 + k[2]);
    o.d.push_back(k[0]); o.d.push_back(k[1]);
    o.d.push_back(sqIx(c, neighbour(c.st, k[0] + (k[2] & 1 ? 1 : -1), k[1])));
    o.d.push_back(sqIx(c, neighbour(c.st, k[0], k[1] + (k[2] & 2 ? 1 : -1))));
    i = c.f.size();
    c.f.push_back({k, c.m});
  }
  while (c.f[i].b < b) {
    int j = side(c, c.f[i].b);
    op(o, 3); o.d.push_back(factIx(c, i)); o.d.push_back(sqIx(c, j));
    c.f[i].b++;
  }
  return i;
}
static void write(Ctx c, Out &o, const Leaf &l) {
  int i = ensure(c, o, l.c, l.a);
  if (!l.two) {
    for (size_t j = 0; j < c.st.size(); j++)
      if (meets(tile(l.c, c.f[i].b), c.st[j]) && (c.st[j].s < c.f[i].b || !fits(l.c, c.st[j]))) {
        op(o, 0); o.d.push_back(factIx(c, i)); o.d.push_back(sqIx(c, j));
        return;
      }
    fprintf(stderr, "not blocked\n"); abort();
  }
  int j = ensure(c, o, l.d, l.b), h;
  if (!clash(c.st, l.c, c.f[i].b, l.d, c.f[j].b, h)) { fprintf(stderr, "no clash\n"); abort(); }
  op(o, 1); o.d.push_back(factIx(c, i)); o.d.push_back(factIx(c, j)); o.d.push_back(sqIx(c, h));
}
static void place(Ctx &c, const Key &k, int s) { c.st.push_back(tile(k, s)); }
static void exclude(Ctx &c, Out &o, const Key &k, int s, const Leaf &l) {
  int i = ensure(c, o, k, s);
  if (c.f[i].b > s) return;
  op(o, 2); o.d.push_back(factIx(c, i));
  Ctx d = c; place(d, k, s); write(d, o, l);
  c.f[i].b = s + 1;
}
static void writeNode(Ctx c, Out &o, const Node &n, size_t from);
static void child(const Ctx &c, Out &o, const Node &n) {
  Out p;
  writeNode(c, p, n, 0);
  if (p.d.size() > LIMIT || (p.d.size() > LIMIT / 10 && o.d.size() + p.d.size() > LIMIT)) {
    o.d.push_back(7); o.uses.push_back({o.d.size(), (int)pieces.size()}); o.d.push_back(0);
    pieces.push_back({c, p});
    return;
  }
  for (auto &u : p.uses) o.uses.push_back({u.first + o.d.size(), u.second});
  o.d.insert(o.d.end(), p.d.begin(), p.d.end());
}
static void supply(Ctx &c, Out &o, const Need &n) {
  for (auto &e : n) if (factAt(c, e.first) < 0 && isCorner(c.st, c.st.size(), e.first))
    ensure(c, o, e.first, 0);
}
static void writeNode(Ctx c, Out &o, const Node &n, size_t from) {
  for (size_t i = from; i < n.steps.size(); i++) {
    const Step &s = n.steps[i];
    if (s.kind == Step::GROW) {
      op(o, 4); o.d.push_back(sqIx(c, side(c, c.m))); c.m++;
    } else {
      if (!s.keep) continue;
      supply(c, o, s.need);
      if (s.kind == Step::RAISE) { exclude(c, o, s.k, s.s, s.l); continue; }
      int j = ensure(c, o, s.k, s.s);
      if (c.f[j].b != s.s) { fprintf(stderr, "bound\n"); abort(); }
      op(o, 2); o.d.push_back(factIx(c, j));
      Ctx d = c; place(d, s.k, s.s); writeNode(d, o, n, i + 1);
      c.f[j].b++;
      for (auto &e : s.others) exclude(c, o, s.k, e.first, e.second);
      write(c, o, s.l);
      return;
    }
  }
  if (n.end == Node::LEAF) { write(c, o, n.l); return; }
  if (n.end == Node::APART) { op(o, 5); o.d.push_back(sqIx(c, side(c, n.side))); return; }
  supply(c, o, n.need);
  int m = c.m;
  for (auto &e : n.at) {
    int i = ensure(c, o, e.first, m);
    op(o, 2); o.d.push_back(factIx(c, i));
    Ctx d = c; place(d, e.first, m); child(d, o, *e.second);
    c.f[i].b++;
  }
  for (auto &e : n.cover) ensure(c, o, e.first, e.second);
  op(o, 6); o.d.push_back(n.away.size());
  for (auto &e : n.away) {
    o.d.push_back(e.first.x); o.d.push_back(e.first.y);
    Ctx d = c; d.st.push_back(e.first); child(d, o, *e.second);
  }
  for (int qi = c.st.size() - 1; qi >= 0; qi--) if (c.st[qi].s < m) for (auto &l : lines(c.st[qi], m))
    for (int t = l[2]; t <= l[3];) {
      Sq p = l[0] ? Sq{m, l[1], t} : Sq{m, t, l[1]};
      int end = -1, code = -1;
      for (size_t i = 0; i < c.st.size(); i++) if (meets(c.st[i], p)) {
        int e = l[0] ? c.st[i].y + c.st[i].s : c.st[i].x + c.st[i].s;
        if (e > end) end = e, code = 4 * sqIx(c, i);
      }
      for (size_t i = 0; i < c.f.size(); i++) if (c.f[i].b > m && meets(tile(c.f[i].k, c.f[i].b), p)) {
        int e = lineEnd(c.f[i].k, c.f[i].b, l[0]);
        if (e > end) end = e, code = 4 * factIx(c, i) + 1;
      }
      if (code < 0) for (size_t i = 0; i < n.away.size(); i++)
        if (n.away[i].first.x == p.x && n.away[i].first.y == p.y)
          end = t + 1, code = 4 * (n.away.size() - 1 - i) + 2;
      if (code < 0) { fprintf(stderr, "uncovered position\n"); abort(); }
      ops[7]++;
      o.d.push_back(code);
      t = end;
    }
}

int main(int argc, char **argv) {
  K = atoi(argv[1]);
  LIMIT = atol(argv[2]);
  FILE *f = fopen(argv[3], "w");
  for (int y : {512, 513}) {
    Search b;
    b.m = 2;
    b = with(with(b, {1, 512, 512}), {2, 513, y});
    auto n = solve(b);
    if (survivors) { printf("%ld survivors\n", survivors); return 1; }
    Ctx c{2, b.st, {}};
    Out o;
    writeNode(c, o, *n, 0);
    pieces.push_back({c, o});
  }
  size_t digits = 0, big = 0;
  for (size_t i = 0; i < pieces.size(); i++) {
    Piece &p = pieces[i];
    digits += p.o.d.size();
    big = max(big, p.o.d.size());
    vector<int> h;
    for (auto &u : p.o.uses) { p.o.d[u.first] = h.size(); h.push_back(u.second); }
    fprintf(f, "%zu %d ", i, p.c.m);
    for (int j = p.c.st.size() - 1; j >= 0; j--) fprintf(f, "%s%d,%d,%d", j + 1 < (int)p.c.st.size() ? ";" : "", p.c.st[j].s, p.c.st[j].x, p.c.st[j].y);
    fprintf(f, " ");
    if (p.c.f.empty()) fprintf(f, "-");
    for (int j = p.c.f.size() - 1; j >= 0; j--) fprintf(f, "%s%d,%d,%d,%d,%d", j + 1 < (int)p.c.f.size() ? ";" : "", p.c.f[j].k[2] & 1, p.c.f[j].k[2] >> 1, p.c.f[j].k[0], p.c.f[j].k[1], p.c.f[j].b);
    fprintf(f, " ");
    if (h.empty()) fprintf(f, "-");
    for (size_t j = 0; j < h.size(); j++) fprintf(f, "%s%d", j ? "," : "", h[j]);
    fprintf(f, " 0x");
    for (int j = p.o.d.size() - 1; j >= 0; j--) {
      if (p.o.d[j] < 0 || p.o.d[j] > 4095) { fprintf(stderr, "digit %d\n", p.o.d[j]); return 1; }
      fprintf(f, "%03x", p.o.d[j]);
    }
    fprintf(f, "\n");
  }
  fclose(f);
  printf("K %d: %ld nodes, %zu pieces, %zu digits, largest piece %zu\n", K, nodes, pieces.size(), digits, big);
  const char *names[] = {"blocked", "clash", "split", "skip", "grow", "apart", "next", "walk steps", "corners"};
  for (int i = 0; i < 9; i++) printf("%s %ld, ", names[i], i < 8 ? ops[i] : ops[8] + ops[9] + ops[10] + ops[11]);
  printf("\n");
}
