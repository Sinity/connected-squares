module

public import Mathlib.Data.Int.Notation
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# An L-shaped region in which `1, …, 17` stay connected

58 different squares, among them those of sides `1, …, 17`, fill an L-shaped region exactly, and
each of the squares `2, …, 17` shares a segment with a smaller one. So the bound 25 of the main
theorem cannot be replaced by 17 if this region can be completed to a tiling of the plane by larger
different squares, as Lemma 2.2 of Henle and Henle provides. That completion is not formalized here.
-/

@[expose] public section

namespace ConnectedSquares

/-- The squares as `(side, x, y)`, with lower left corner `(x, y)`. -/
def ell : List (ℕ × ℤ × ℤ) :=
  [(1, 14, 21), (2, 12, 20), (3, 12, 22), (4, 15, 21), (5, 19, 21), (6, 19, 26), (7, 12, 25),
   (8, 17, 32), (9, 17, 40), (10, 14, 11), (11, 14, 0), (12, 0, 20), (13, 26, 40), (14, 25, 26),
   (15, 24, 11), (16, 39, 11), (17, 0, 32), (20, -6, 0), (26, 39, 27), (31, -6, -31),
   (39, 26, 53), (29, -29, 20), (51, -57, -31), (55, -29, 49), (84, -113, 20), (82, -57, -113),
   (56, -113, -36), (65, 65, 27), (77, -134, -113), (21, -134, -36), (119, -232, -15),
   (104, 26, 92), (98, -232, -113), (258, -232, 104), (166, 26, 196), (62, 130, 134),
   (424, -232, 362), (107, 130, 27), (45, 192, 134), (30, 25, -19), (152, 237, 27), (46, 55, -19),
   (197, 192, 179), (76, 25, -95), (410, 192, 376), (213, 389, 163), (136, 389, 27),
   (122, 101, -95), (302, 223, -275), (18, 25, -113), (180, 43, -275), (482, 43, -757),
   (644, -601, -757), (369, -601, -113), (530, -762, 256), (161, -762, 95), (691, -1453, 95),
   (852, -1453, -757)]

/-- The sides are different, and `1, …, 17` occur. -/
theorem ell_sides : (ell.map (·.1)).Nodup ∧ ∀ n ∈ List.range' 1 17, n ∈ ell.map (·.1) := by
  decide +kernel

/-- Any two of the squares are separated by a horizontal or vertical line. -/
theorem ell_apart : ell.Pairwise fun (a, x, y) (b, x', y') =>
    x + a ≤ x' ∨ x' + b ≤ x ∨ y + a ≤ y' ∨ y' + b ≤ y := by
  decide +kernel

/-- The squares lie in the rectangle `[-1453, 602] × [-757, 786]` and outside its lower right
corner `(525, 602] × [-757, 163)`. -/
theorem ell_mem : ∀ q ∈ ell, (-1453 ≤ q.2.1 ∧ q.2.1 + q.1 ≤ 602) ∧
    (-757 ≤ q.2.2 ∧ q.2.2 + q.1 ≤ 786) ∧ (q.2.1 + q.1 ≤ 525 ∨ 163 ≤ q.2.2) := by
  decide +kernel

/-- Their total area is the area of this L-shaped region, so they fill it. -/
theorem ell_area : (ell.map fun q => q.1 * q.1).sum = 2055 * 1543 - 77 * 920 := by
  decide +kernel

/-- Each of the squares `2, …, 17` shares a segment of positive length with a smaller one. -/
theorem ell_connected : ∀ p ∈ ell, 2 ≤ p.1 → p.1 ≤ 17 → ∃ q ∈ ell, q.1 < p.1 ∧
    ((p.2.1 + p.1 = q.2.1 ∨ q.2.1 + q.1 = p.2.1) ∧
        max p.2.2 q.2.2 < min (p.2.2 + p.1) (q.2.2 + q.1) ∨
      (p.2.2 + p.1 = q.2.2 ∨ q.2.2 + q.1 = p.2.2) ∧
        max p.2.1 q.2.1 < min (p.2.1 + p.1) (q.2.1 + q.1)) := by
  decide +kernel

end ConnectedSquares
