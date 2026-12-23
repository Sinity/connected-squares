module

public import ConnectedPlane.Fill
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Positivity

/-!
# From an L-shaped region to a rectangle

`Ell p q b c d e` is a rectangle without its lower right corner of width `d` and height `c`. Four
squares, one on the left, upper, lower and right side, give a larger region of this shape
(`Fills.round`). After many rounds the missing corner is large in both directions, and the filling
lemma fills it (`Fills.exists_box`).
-/

@[expose] public section

namespace ConnectedPlane

open Finset SquareTilings

/-- The rectangle `[p, p + b + d) × [q, q + c + e)` without the corner `[p + b, p + b + d) ×
[q, q + c)`. -/
def Ell (p q b c d e : ℤ) (u v : ℤ) : Prop :=
  Box p q (b + d) (c + e) u v ∧ ¬ (p + b ≤ u ∧ v < q + c)

/-- `(U', x', y')` has all squares of `(U, x, y)` at the same places. -/
structure Extends (U : Finset ℕ) (x y : ℕ → ℤ) (U' : Finset ℕ) (x' y' : ℕ → ℤ) : Prop where
  sub : U ⊆ U'
  same : ∀ n ∈ U, x' n = x n ∧ y' n = y n

lemma Extends.trans {U V W : Finset ℕ} {x y x' y' x'' y'' : ℕ → ℤ} (h : Extends U x y V x' y')
    (h' : Extends V x' y' W x'' y'') : Extends U x y W x'' y'' :=
  ⟨h.sub.trans h'.sub, fun n hn ↦
    ⟨(h'.same n (h.sub hn)).1.trans (h.same n hn).1,
      (h'.same n (h.sub hn)).2.trans (h.same n hn).2⟩⟩

variable {U : Finset ℕ} {x y : ℕ → ℤ}

/-- One round of four squares. -/
lemma Fills.round {p q : ℤ} {b c d e : ℕ} (hb : 1 ≤ b) (hd : 1 ≤ d) (he : 1 ≤ e)
    (h : Fills U x y (Ell p q b c d e)) (hU : ∀ n ∈ U, n < c + e) :
    ∃ (U' : Finset ℕ) (x' y' : ℕ → ℤ) (p' q' : ℤ), Extends U x y U' x' y' ∧
      Fills U' x' y' (Ell p' q' (b + c + e : ℕ) (b + 2 * c + e : ℕ) (b + c + 2 * d + 2 * e : ℕ)
        (b + c + d + 2 * e : ℕ)) ∧
      (∀ n ∈ U', n < (b + 2 * c + e) + (b + c + d + 2 * e)) ∧ #U' ≤ #U + 4 := by
  have hnew : ∀ n, c + e ≤ n → n ∉ U := fun n hn hnU ↦ by have := hU n hnU; omega
  obtain ⟨x₁, y₁, s₁, h₁⟩ := h.add_square (s := c + e) (by omega) (hnew _ (by omega))
    (p - (c + e)) q (by unfold Ell Box; push_cast; omega)
  obtain ⟨x₂, y₂, s₂, h₂⟩ := h₁.add_square (s := b + c + d + e) (by omega)
    (by simp only [mem_union, mem_singleton, not_or]; exact ⟨hnew _ (by omega), by omega⟩)
    (p - (c + e)) (q + (c + e)) (by unfold Ell Box; push_cast; omega)
  obtain ⟨x₃, y₃, s₃, h₃⟩ := h₂.add_square (s := b + c + e) (by omega)
    (by
      simp only [mem_union, mem_singleton, not_or]
      exact ⟨⟨hnew _ (by omega), by omega⟩, by omega⟩)
    (p - (c + e)) (q - (b + c + e)) (by unfold Ell Box; push_cast; omega)
  obtain ⟨x₄, y₄, s₄, h₄⟩ := h₃.add_square (s := b + c + d + 2 * e) (by omega)
    (by
      simp only [mem_union, mem_singleton, not_or]
      exact ⟨⟨⟨hnew _ (by omega), by omega⟩, by omega⟩, by omega⟩)
    (p + b + d) (q + c) (by unfold Ell Box; push_cast; omega)
  refine ⟨_, x₄, y₄, p - (c + e), q - (b + c + e), ⟨fun n hn ↦ by simp [hn], fun n hn ↦ ?_⟩,
    h₄.congr fun u v ↦ ?_, fun n hn ↦ ?_, ?_⟩
  · have e₄ := s₄ n (by simp [hn])
    have e₃ := s₃ n (by simp [hn])
    have e₂ := s₂ n (by simp [hn])
    have e₁ := s₁ n hn
    exact ⟨by rw [e₄.1, e₃.1, e₂.1, e₁.1], by rw [e₄.2, e₃.2, e₂.2, e₁.2]⟩
  · unfold Ell Box
    push_cast
    omega
  · simp only [mem_union, mem_singleton] at hn
    rcases hn with (((hn | rfl) | rfl) | rfl) | rfl
    · have := hU n hn
      omega
    all_goals omega
  · have := card_union_le (((U ∪ {c + e}) ∪ {b + c + d + e}) ∪ {b + c + e}) {b + c + d + 2 * e}
    have := card_union_le ((U ∪ {c + e}) ∪ {b + c + d + e}) {b + c + e}
    have := card_union_le (U ∪ {c + e}) {b + c + d + e}
    have := card_union_le U {c + e}
    simp only [card_singleton] at *
    omega

/-- After `k + 1` rounds the missing corner has a height of at least `2 ^ k`, and its width and
height have a bounded ratio. -/
lemma Fills.rounds {p q : ℤ} {b c d e : ℕ} (hb : 1 ≤ b) (hd : 1 ≤ d) (he : 1 ≤ e)
    (hdb : d ≤ 4 * b) (hdc : d ≤ 4 * c) (hde : d ≤ 4 * e)
    (h : Fills U x y (Ell p q b c d e)) (hU : ∀ n ∈ U, n < c + e) (k : ℕ) :
    ∃ (U' : Finset ℕ) (x' y' : ℕ → ℤ) (p' q' : ℤ) (b' c' d' e' : ℕ), Extends U x y U' x' y' ∧
      Fills U' x' y' (Ell p' q' b' c' d' e') ∧ (∀ n ∈ U', n < c' + e') ∧ #U' ≤ #U + 4 * (k + 1) ∧
      1 ≤ b' ∧ 1 ≤ d' ∧ 1 ≤ e' ∧ d' ≤ 4 * b' ∧ d' ≤ 4 * c' ∧ d' ≤ 4 * e' ∧ c' ≤ 2 * d' ∧
      2 ^ k ≤ c' := by
  induction k with
  | zero =>
    obtain ⟨U', x', y', p', q', h1, h2, h3, h4⟩ := h.round hb hd he hU
    exact ⟨U', x', y', p', q', _, _, _, _, h1, h2, h3, h4, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩
  | succ k ih =>
    obtain ⟨U₁, x₁, y₁, p₁, q₁, b₁, c₁, d₁, e₁, h1, h2, h3, h4, i1, i2, i3, i4, i5, i6, -, i8⟩ := ih
    obtain ⟨U', x', y', p', q', j1, j2, j3, j4⟩ := h2.round i1 i2 i3 h3
    refine ⟨U', x', y', p', q', _, _, _, _, h1.trans j1, j2, j3, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, ?_⟩
    rw [pow_succ]
    omega

/-- Powers of two outgrow the number of sides. -/
lemma exists_pow (M : ℕ) : ∃ k : ℕ, M ≤ 2 ^ k ∧ (M + 4 * k) ^ 25 ≤ (2 ^ k) ^ 24 := by
  have key : ∀ j : ℕ, (5 * (j + 20)) ^ 2 ≤ 2 ^ (j + 20) := by
    intro j
    induction j with
    | zero => norm_num
    | succ j ih =>
      calc (5 * (j + 1 + 20)) ^ 2 ≤ (5 * (j + 1 + 20)) ^ 2 + (25 * j ^ 2 + 950 * j + 8975) :=
            Nat.le_add_right _ _
        _ = 2 * (5 * (j + 20)) ^ 2 := by ring
        _ ≤ 2 * 2 ^ (j + 20) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (j + 1 + 20) := by ring
  have hk := key M
  refine ⟨M + 20, ?_, ?_⟩
  · nlinarith
  · calc (M + 4 * (M + 20)) ^ 25 ≤ (5 * (M + 20)) ^ 25 := Nat.pow_le_pow_left (by omega) _
      _ ≤ (5 * (M + 20)) ^ (2 * 24) := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ = ((5 * (M + 20)) ^ 2) ^ 24 := pow_mul _ _ _
      _ ≤ _ := Nat.pow_le_pow_left hk _

/-- **From an L-shaped region to a rectangle**, with new different squares. -/
theorem Fills.exists_box {p q : ℤ} {b c d e : ℕ} (hb : 1 ≤ b) (hd : 1 ≤ d) (he : 1 ≤ e)
    (hdb : d ≤ 4 * b) (hdc : d ≤ 4 * c) (hde : d ≤ 4 * e)
    (h : Fills U x y (Ell p q b c d e)) (hU : ∀ n ∈ U, n < c + e) :
    ∃ (U' : Finset ℕ) (x' y' : ℕ → ℤ) (p' q' : ℤ) (w l : ℕ), Extends U x y U' x' y' ∧
      Fills U' x' y' (Box p' q' w l) := by
  obtain ⟨N₀, H⟩ := avoiding
  obtain ⟨k, hk1, hk2⟩ := exists_pow (N₀ + #U + 20)
  obtain ⟨U₁, x₁, y₁, p₁, q₁, b₁, c₁, d₁, e₁, h1, h2, -, h4, -, -, -, -, i5, -, i7, i8⟩ :=
    h.rounds hb hd he hdb hdc hde hU k
  have hc1 : 1 ≤ c₁ := by omega
  have hroom := budget (a := #U₁ + 16) hc1
    ((Nat.pow_le_pow_left (by omega) 25).trans (hk2.trans (Nat.pow_le_pow_left i8 24)))
  have hroot := one_le_root hc1
  obtain ⟨S, hS, hSx, -, -⟩ := H c₁ (by omega) (ι := Unit) (fun _ ↦ d₁) (fun _ ↦ c₁) U₁
    (fun _ ↦ by omega) (by
      rw [Fintype.card_unit]
      push_cast at hroom ⊢
      nlinarith [Nat.cast_nonneg (α := ℝ) #U₁])
  obtain ⟨x', y', hsame, h'⟩ := h2.add (hS ())
    (disjoint_right.mpr fun n hn ↦ (hSx () n hn).1) (p₁ + b₁) q₁ (by unfold Ell Box; omega)
  refine ⟨_, x', y', p₁, q₁, b₁ + d₁, c₁ + e₁, h1.trans ⟨subset_union_left, hsame⟩,
    h'.congr fun u v ↦ ?_⟩
  unfold Ell Box
  push_cast
  omega

end ConnectedPlane
