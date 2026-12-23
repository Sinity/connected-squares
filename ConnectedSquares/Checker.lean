module

public import Mathlib.Data.Nat.Notation

/-!
# The checker

A state of the search consists of a number `m`, a list of placed squares that contains all sides
below `m`, and a list of corners. A corner is a cell whose tile is known to have its own corner
there, in a known direction, together with a lower bound for the side of that tile.

`run` reads a certificate and confirms that a state is impossible. The certificate is one natural
number, read digit by digit in base 4096, lowest digit first. Every rule of `run` is
one lemma in `ConnectedSquares.Sound`.

All functions are written for evaluation in the kernel: they use the accelerated functions on
`ℕ`, and `force` evaluates a number before it is passed on.
-/

@[expose] public section

namespace ConnectedSquares

/-- The square of side `s` whose lower left cell is `(x, y)`. -/
structure Sq where
  (s x y : ℕ)
  deriving DecidableEq

/-- The tile on the cell `(x, y)` has its own corner there and side at least `b`. It extends to
the left if `r` is true and to the right otherwise, down if `u` is true and up otherwise. -/
structure Corner where
  (r u : Bool)
  (x y b : ℕ)
  deriving DecidableEq

/-- A state of the search; every side `1, …, m - 1` occurs in `sq`. -/
structure State where
  m : ℕ
  sq : List Sq
  cs : List Corner
  deriving DecidableEq, Inhabited

/-- Evaluate `n` before passing it to `k`. -/
def force {α : Type} (n : ℕ) (k : ℕ → α) : α :=
  match n with
  | 0 => k 0
  | Nat.succ p => k (Nat.succ p)

/-- Read one digit of the certificate. -/
def read (c : ℕ) (k : ℕ → ℕ → Option ℕ) : Option ℕ :=
  force (Nat.mod c 4096) fun d => force (Nat.div c 4096) fun c' => k d c'

def nth {α : Type} : List α → ℕ → Option α
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: l, Nat.succ n => nth l n

/-- Replace entry `i` of a list. -/
def put {α : Type} (a : α) : List α → ℕ → List α
  | [], _ => []
  | _ :: l, 0 => a :: l
  | e :: l, Nat.succ n => e :: put a l n

def withNth {α : Type} (l : List α) (i : ℕ) (k : α → Option ℕ) : Option ℕ :=
  match nth l i with
  | none => none
  | some a => k a

def andThen (o : Option ℕ) (k : ℕ → Option ℕ) : Option ℕ :=
  match o with
  | none => none
  | some c => k c

def guard (b : Bool) (k : Option ℕ) : Option ℕ :=
  match b with
  | false => none
  | true => k

/-! ### Tests on one axis -/

/-- The interval of length `b` at a corner meets `[a, a + l)`. -/
def hit₁ (r : Bool) (x b a l : ℕ) : Bool :=
  match r with
  | true => Nat.blt (Nat.succ x) (Nat.add (Nat.add a l) b) && Nat.ble a x
  | false => Nat.blt x (Nat.add a l) && Nat.blt a (Nat.add x b)

/-- `[a, a + l)` is a possible interval of the tile at a corner. -/
def fit₁ (r : Bool) (x a l : ℕ) : Bool :=
  match r with
  | true => Nat.beq (Nat.add a l) (Nat.succ x)
  | false => Nat.beq a x

/-- The intervals of length `b` and `b'` at two corners meet. -/
def meet₁ (r : Bool) (x b : ℕ) (r' : Bool) (x' b' : ℕ) : Bool :=
  match r, r' with
  | false, false => Nat.blt x (Nat.add x' b') && Nat.blt x' (Nat.add x b)
  | true, false => Nat.blt (Nat.succ x) (Nat.add (Nat.add x' b') b) && Nat.ble x' x
  | false, true => Nat.blt (Nat.succ x') (Nat.add (Nat.add x b) b') && Nat.ble x x'
  | true, true => Nat.blt x (Nat.add x' b) && Nat.blt x' (Nat.add x b')

/-- One interval of length `s` can have both corners. -/
def same₁ (r : Bool) (x : ℕ) (r' : Bool) (x' s : ℕ) : Bool :=
  match r, r' with
  | true, false => Nat.beq (Nat.succ x) (Nat.add x' s)
  | false, true => Nat.beq (Nat.succ x') (Nat.add x s)
  | _, _ => Nat.beq x x'

/-! ### Tests on squares and corners -/

/-- The square `q` contains the cell `(x, y)`. -/
def Sq.has (q : Sq) (x y : ℕ) : Bool :=
  Nat.ble q.x x && Nat.blt x (Nat.add q.x q.s) && Nat.ble q.y y && Nat.blt y (Nat.add q.y q.s)

/-- The closed squares meet. -/
def Sq.touches (p q : Sq) : Bool :=
  Nat.ble p.x (Nat.add q.x q.s) && Nat.ble q.x (Nat.add p.x p.s) &&
    Nat.ble p.y (Nat.add q.y q.s) && Nat.ble q.y (Nat.add p.y p.s)

/-- The squares have a common cell. -/
def Sq.meets (p q : Sq) : Bool :=
  Nat.blt p.x (Nat.add q.x q.s) && Nat.blt q.x (Nat.add p.x p.s) &&
    Nat.blt p.y (Nat.add q.y q.s) && Nat.blt q.y (Nat.add p.y p.s)

/-- The known part of the tile at `c`, a square of side `c.b`, meets `q`. -/
def Corner.meets (c : Corner) (q : Sq) : Bool :=
  hit₁ c.r c.x c.b q.x q.s && hit₁ c.u c.y c.b q.y q.s

/-- `q` may be the tile at `c`, by its position. -/
def Corner.fits (c : Corner) (q : Sq) : Bool :=
  fit₁ c.r c.x q.x q.s && fit₁ c.u c.y q.y q.s

/-- The tile at `c` would meet the placed square `q` and is different from it. -/
def blocked (c : Corner) (q : Sq) : Bool :=
  c.meets q && (!c.fits q || Nat.blt q.s c.b)

/-- The side of `q` is `c.b`, and `q` is not the tile at `c`. -/
def usedAway (c : Corner) (q : Sq) : Bool :=
  Nat.beq q.s c.b && !c.fits q

/-- The tiles at `c` and `d` would meet, and they cannot be one tile. If the directions differ,
the side of a common tile is determined; it is too small, or it does not fit at both corners,
or it is used by the placed square `q` or blocked by it. -/
def clash (c d : Corner) (q : Sq) : Bool :=
  meet₁ c.r c.x c.b d.r d.x d.b && meet₁ c.u c.y c.b d.u d.y d.b &&
    match Bool.xor c.r d.r, Bool.xor c.u d.u with
    | false, false => !(Nat.beq c.x d.x && Nat.beq c.y d.y)
    | true, _ => sideTest (match c.r with
        | true => Nat.sub (Nat.succ c.x) d.x
        | false => Nat.sub (Nat.succ d.x) c.x)
    | false, true => sideTest (match c.u with
        | true => Nat.sub (Nat.succ c.y) d.y
        | false => Nat.sub (Nat.succ d.y) c.y)
where
  sideTest (s : ℕ) : Bool :=
    force s fun s => Nat.blt s c.b || Nat.blt s d.b ||
      !(same₁ c.r c.x d.r d.x s && same₁ c.u c.y d.u d.y s) ||
      blocked ⟨c.r, c.u, c.x, c.y, s⟩ q || usedAway ⟨c.r, c.u, c.x, c.y, s⟩ q

/-- The cell `(x, y)` is free, and `p` and `q` contain its neighbours to the side and below
(or above) from which the tile on this cell extends away. -/
def isCorner (r u : Bool) (x y : ℕ) (p q : Sq) (sq : List Sq) : Bool :=
  (match r with
    | true => p.has (Nat.succ x) y
    | false => Nat.blt 0 x && p.has (Nat.pred x) y) &&
  (match u with
    | true => q.has x (Nat.succ y)
    | false => Nat.blt 0 y && q.has x (Nat.pred y)) &&
  sq.all fun a => !a.has x y

/-- All squares in the list with side below that of `q` are apart from `q`. -/
def isApart (q : Sq) (sq : List Sq) : Bool :=
  sq.all fun a => Nat.ble q.s a.s || !a.touches q

/-- The lower end of the interval of length `b` at a corner, passed to `k`. -/
def low (r : Bool) (x b : ℕ) (k : ℕ → Option ℕ) : Option ℕ :=
  match r with
  | true => guard (Nat.ble b (Nat.succ x)) (force (Nat.sub (Nat.succ x) b) k)
  | false => k x

/-! ### Positions of the next square -/

/-- The square of side `m` at `(a, t)` if `v` is true, at `(t, a)` otherwise. -/
def onLine (v : Bool) (m a t : ℕ) : Sq :=
  match v with
  | true => ⟨m, a, t⟩
  | false => ⟨m, t, a⟩

/-- The first `t` for which `onLine v m a t` lies beyond `q`. -/
def Sq.beyond (v : Bool) (q : Sq) : ℕ :=
  match v with
  | true => Nat.add q.y q.s
  | false => Nat.add q.x q.s

/-- The first `t` for which `onLine v m a t` lies beyond the known part of the tile at `c`. -/
def Corner.beyond (v : Bool) (c : Corner) : ℕ :=
  match v with
  | true => (match c.u with | true => Nat.succ c.y | false => Nat.add c.y c.b)
  | false => (match c.r with | true => Nat.succ c.x | false => Nat.add c.x c.b)

/-- Every position `onLine v m a t` with `cur ≤ t ≤ hi` meets a placed square, meets the known part
of a tile with side above `m`, or is in the list `R`. A digit `4 i + k` names entry
`i` of the squares (`k = 0`), of the corners (`k = 1`) or of `R` (`k = 2`). -/
def walk (m : ℕ) (sq : List Sq) (cs : List Corner) (R : List Sq) (v : Bool) (a hi : ℕ) :
    ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _ => none
  | Nat.succ f, cur, c =>
    match Nat.blt hi cur with
    | true => some c
    | false => read c fun d c => match Nat.mod d 4 with
      | 0 => withNth sq (Nat.div d 4) fun q =>
          guard (!Nat.beq q.s m && q.meets (onLine v m a cur))
            (force (q.beyond v) fun t => walk m sq cs R v a hi f t c)
      | 1 => withNth cs (Nat.div d 4) fun q =>
          guard (Nat.blt m q.b && q.meets (onLine v m a cur))
            (force (q.beyond v) fun t => walk m sq cs R v a hi f t c)
      | _ => withNth R (Nat.div d 4) fun q =>
          guard (Nat.beq q.s m && Nat.beq q.x (onLine v m a cur).x &&
              Nat.beq q.y (onLine v m a cur).y)
            (force (Nat.succ cur) fun t => walk m sq cs R v a hi f t c)

/-- Walk along the four lines on which a square of side `m` touches a placed smaller square. -/
def lines (m : ℕ) (sq : List Sq) (cs : List Corner) (R : List Sq) : List Sq → ℕ → Option ℕ
  | [], c => some c
  | q :: l, c =>
    match Nat.blt q.s m with
    | false => lines m sq cs R l c
    | true => guard (Nat.ble m q.x && Nat.ble m q.y) <|
      force (Nat.sub q.x m) fun x₀ => force (Nat.add q.x q.s) fun x₁ =>
      force (Nat.sub q.y m) fun y₀ => force (Nat.add q.y q.s) fun y₁ =>
      andThen (walk m sq cs R true x₀ y₁ 4096 y₀ c) fun c =>
      andThen (walk m sq cs R true x₁ y₁ 4096 y₀ c) fun c =>
      andThen (walk m sq cs R false y₀ x₁ 4096 x₀ c) fun c =>
      andThen (walk m sq cs R false y₁ x₁ 4096 x₀ c) fun c =>
      lines m sq cs R l c

/-- Read `n` positions of the square of side `m`, refute each with `chk`, and pass the
list of positions to `k`. -/
def children (m : ℕ) (chk : Sq → ℕ → Option ℕ) (k : List Sq → ℕ → Option ℕ) :
    ℕ → List Sq → ℕ → Option ℕ
  | 0, R, c => k R c
  | Nat.succ n, R, c => read c fun x c => read c fun y c =>
      andThen (chk ⟨m, x, y⟩ c) fun c => children m chk k n (⟨m, x, y⟩ :: R) c

/-! ### The rules -/

/-- `run K H fuel m sq cs c` reads a refutation of the state `⟨m, sq, cs⟩` from `c` and returns the
rest of `c`. The states in `H` may be used as already refuted. The rules, by their digit:

* `0`: a tile at a corner is blocked by a placed square;
* `1`: the tiles at two corners clash;
* `2`: the tile at a corner has the smallest allowed side, or a larger one (two cases);
* `3`: the smallest allowed side at a corner is used by a placed square, so the bound grows;
* `4`: the side `m` is placed, so `m` grows;
* `5`: a placed square, with all smaller sides placed, touches none of the smaller squares;
* `6`: the square of side `m` touches a smaller one; try all positions;
* `7`: the state is in `H`;
* `8` to `11`: a free cell with two neighbours in placed squares is a corner. -/
def run (K : ℕ) (H : List State) : ℕ → ℕ → List Sq → List Corner → ℕ → Option ℕ
  | 0, _, _, _, _ => none
  | Nat.succ f, m, sq, cs, c => read c fun op c => match op with
    | 0 => read c fun i c => read c fun j c => withNth cs i fun a => withNth sq j fun q =>
        guard (blocked a q) (some c)
    | 1 => read c fun i c => read c fun j c => read c fun k c =>
        withNth cs i fun a => withNth cs j fun b => withNth sq k fun q =>
        guard (clash a b q) (some c)
    | 2 => read c fun i c => withNth cs i fun a =>
        low a.r a.x a.b fun x => low a.u a.y a.b fun y =>
        andThen (run K H f m (⟨a.b, x, y⟩ :: sq) cs c) fun c =>
        force (Nat.succ a.b) fun b => run K H f m sq (put ⟨a.r, a.u, a.x, a.y, b⟩ cs i) c
    | 3 => read c fun i c => read c fun j c => withNth cs i fun a => withNth sq j fun q =>
        guard (usedAway a q) <|
        force (Nat.succ a.b) fun b => run K H f m sq (put ⟨a.r, a.u, a.x, a.y, b⟩ cs i) c
    | 4 => read c fun j c => withNth sq j fun q => guard (Nat.beq q.s m) <|
        force (Nat.succ m) fun m => run K H f m sq cs c
    | 5 => read c fun j c => withNth sq j fun q =>
        guard (Nat.ble 2 q.s && Nat.ble q.s K && Nat.ble q.s m && isApart q sq) (some c)
    | 6 => guard (Nat.ble 2 m && Nat.ble m K) <| read c fun n c =>
        children m (fun q c => run K H f m (q :: sq) cs c) (fun R c => lines m sq cs R sq c) n [] c
    | 7 => read c fun i c => withNth H i fun s => guard (decide (s = ⟨m, sq, cs⟩)) (some c)
    | Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ e))))))) =>
        read c fun x c => read c fun y c => read c fun i c => read c fun j c =>
        withNth sq i fun p => withNth sq j fun q =>
        guard (isCorner (Nat.beq (Nat.mod e 2) 1) (Nat.beq (Nat.div e 2) 1) x y p q sq) <|
        run K H f m sq (⟨Nat.beq (Nat.mod e 2) 1, Nat.beq (Nat.div e 2) 1, x, y, m⟩ :: cs) c

end ConnectedSquares
