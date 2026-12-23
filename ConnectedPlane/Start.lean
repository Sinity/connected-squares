module

public import ConnectedPlane.Plane
public import ConnectedSquares.Example
public import ConnectedSquares.Statement
import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.NormNum.Basic

/-!
# From the list to the plane

The 58 squares of the list `ell` fill an L-shaped region (`fills_ell`). By the previous files they
extend to a tiling of the plane with one square of each side, in which `1, …, n` are connected for
each `n ≤ 17` (`exists_tiling`).
-/

@[expose] public section

namespace ConnectedPlane

open Finset ConnectedSquares

/-- The horizontal position of the square of side `n` in the list `ell`. -/
def ellX (n : ℕ) : ℤ := ((ell.lookup n).getD (0, 0)).1

/-- The vertical position of the square of side `n` in the list `ell`. -/
def ellY (n : ℕ) : ℤ := ((ell.lookup n).getD (0, 0)).2

/-- The sides in the list `ell`. -/
def ellU : Finset ℕ := (ell.map (·.1)).toFinset

lemma ell_pos : ∀ q ∈ ell, 1 ≤ q.1 ∧ q.1 < 1543 ∧ ellX q.1 = q.2.1 ∧ ellY q.1 = q.2.2 := by
  decide +kernel

lemma exists_mem_ell {n : ℕ} (hn : n ∈ ellU) : (n, ellX n, ellY n) ∈ ell := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hn)
  rw [(ell_pos q hq).2.2.1, (ell_pos q hq).2.2.2]
  exact hq

lemma mem_ellU {n : ℕ} (h1 : 1 ≤ n) (hn : n ≤ 17) : n ∈ ellU :=
  List.mem_toFinset.mpr (ell_sides.2 n (by rw [List.mem_range'_1]; omega))

lemma ell_separated : ∀ p ∈ ell, ∀ q ∈ ell, p.1 ≠ q.1 →
    p.2.1 + p.1 ≤ q.2.1 ∨ q.2.1 + q.1 ≤ p.2.1 ∨ p.2.2 + p.1 ≤ q.2.2 ∨ q.2.2 + q.1 ≤ p.2.2 := by
  decide +kernel

/-- Disjoint squares in an L-shaped region fill it if they have its area. -/
lemma fills_of_area {U : Finset ℕ} {x y : ℕ → ℤ} {p q : ℤ} {b c d e : ℕ} (pos : ∀ n ∈ U, 1 ≤ n)
    (sub : ∀ n ∈ U, ∀ u v, Box (x n) (y n) n n u v → Ell p q b c d e u v)
    (unique : ∀ m ∈ U, ∀ n ∈ U, ∀ u v,
      Box (x m) (y m) m m u v → Box (x n) (y n) n n u v → m = n)
    (area : ∑ n ∈ U, n * n = (b + d) * (c + e) - d * c) : Fills U x y (Ell p q b c d e) := by
  let cells (n : ℕ) : Finset (ℤ × ℤ) := Ico (x n) (x n + n) ×ˢ Ico (y n) (y n + n)
  have mem_cells : ∀ n c, c ∈ cells n ↔ Box (x n) (y n) n n c.1 c.2 := fun n c ↦ by
    simp only [cells, mem_product, mem_Ico, Box, and_assoc]
  let big : Finset (ℤ × ℤ) := Ico p (p + (b + d)) ×ˢ Ico q (q + (c + e))
  let corner : Finset (ℤ × ℤ) := Ico (p + b) (p + (b + d)) ×ˢ Ico q (q + c)
  have mem_region : ∀ c', c' ∈ big \ corner ↔ Ell p q b c d e c'.1 c'.2 := fun c' ↦ by
    simp only [big, corner, mem_sdiff, mem_product, mem_Ico, Ell, Box]
    omega
  have hbig : #big = (b + d) * (c + e) := by
    rw [card_product, Int.card_Ico, Int.card_Ico]
    congr 1 <;> omega
  have hcorner : #corner = d * c := by
    rw [card_product, Int.card_Ico, Int.card_Ico]
    congr 1 <;> omega
  have hcells : ∀ n, #(cells n) = n * n := fun n ↦ by
    rw [card_product, Int.card_Ico, Int.card_Ico]
    congr 1 <;> omega
  have hregion : #(big \ corner) = (b + d) * (c + e) - d * c := by
    rw [card_sdiff_of_subset, hbig, hcorner]
    exact product_subset_product (Ico_subset_Ico (by omega) le_rfl)
      (Ico_subset_Ico le_rfl (by omega))
  have hunion : #(U.biUnion cells) = ∑ n ∈ U, n * n := by
    rw [card_biUnion fun m hm n hn hmn ↦ disjoint_left.mpr fun c hc hc' ↦
      hmn (unique m hm n hn _ _ ((mem_cells _ _).mp hc) ((mem_cells _ _).mp hc'))]
    exact sum_congr rfl fun n _ ↦ hcells n
  have heq : U.biUnion cells = big \ corner := by
    refine eq_of_subset_of_card_le (fun c hc ↦ ?_) (by rw [hregion, hunion, area])
    obtain ⟨n, hn, hc⟩ := mem_biUnion.mp hc
    exact (mem_region c).mpr (sub n hn _ _ ((mem_cells _ _).mp hc))
  refine ⟨pos, sub, fun u v h ↦ ?_, unique⟩
  obtain ⟨n, hn, hc⟩ := mem_biUnion.mp (heq ▸ (mem_region (u, v)).mpr h)
  exact ⟨n, hn, (mem_cells _ _).mp hc⟩

/-- The 58 squares fill the L-shaped region. -/
theorem fills_ell : Fills ellU ellX ellY
    (Ell (-1453) (-757) (1978 : ℕ) (920 : ℕ) (77 : ℕ) (623 : ℕ)) := by
  refine fills_of_area (fun n hn ↦ (ell_pos _ (exists_mem_ell hn)).1) (fun n hn u v hu ↦ ?_)
    (fun m hm n hn u v hu hv ↦ ?_) ?_
  · have := ell_mem _ (exists_mem_ell hn)
    unfold Box at hu
    unfold Ell Box
    dsimp only at this
    omega
  · by_contra hmn
    have := ell_separated _ (exists_mem_ell hm) _ (exists_mem_ell hn) hmn
    unfold Box at hu hv
    dsimp only at this
    omega
  · rw [ellU, List.sum_toFinset _ ell_sides.1, List.map_map]
    exact ell_area

/-- A tiling of the unit cells is a tiling of the plane by closed squares. -/
lemma isTiling_of_cells {x y : ℕ → ℤ}
    (h : ∀ u v, ∃! n : ℕ, 1 ≤ n ∧ Box (x n) (y n) n n u v) :
    IsTiling {n | 1 ≤ n} (fun n ↦ x n) (fun n ↦ y n) := by
  refine ⟨fun n hn ↦ hn, Set.eq_univ_of_forall fun c ↦ ?_, fun m hm n hn hmn ↦ ?_⟩
  · obtain ⟨n, ⟨hn, h1, h2, h3, h4⟩, -⟩ := h ⌊c.1⌋ ⌊c.2⌋
    refine Set.mem_biUnion (x := n) hn ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · exact Int.le_floor.mp h1
    · have := (Int.floor_lt.mp h2).le
      push_cast at this
      exact this
    · exact Int.le_floor.mp h3
    · have := (Int.floor_lt.mp h4).le
      push_cast at this
      exact this
  · refine Set.disjoint_left.mpr fun c hc hc' ↦ hmn ?_
    have key : ∀ k : ℕ, c ∈ interior (square (fun n ↦ x n) (fun n ↦ y n) k) →
        Box (x k) (y k) k k ⌊c.1⌋ ⌊c.2⌋ := by
      intro k hk
      rw [square, interior_prod_eq, interior_Icc, interior_Icc] at hk
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hk
      exact ⟨Int.le_floor.mpr h1.le, Int.floor_lt.mpr (by exact_mod_cast h2),
        Int.le_floor.mpr h3.le, Int.floor_lt.mpr (by exact_mod_cast h4)⟩
    exact (h ⌊c.1⌋ ⌊c.2⌋).unique ⟨hm, key m hc⟩ ⟨hn, key n hc'⟩

/-- Two squares side by side share a segment. -/
lemma shareSegment_of_le {x y : ℕ → ℝ} {a b : ℕ}
    (h : (x a + a = x b ∨ x b + b = x a) ∧ max (y a) (y b) < min (y a + a) (y b + b) ∨
      (y a + a = y b ∨ y b + b = y a) ∧ max (x a) (x b) < min (x a + a) (x b + b)) :
    ShareSegment x y a b := by
  have ha : (0 : ℝ) ≤ a := a.cast_nonneg
  have hb : (0 : ℝ) ≤ b := b.cast_nonneg
  have convex : Convex ℝ (square x y a ∩ square x y b) :=
    ((convex_Icc _ _).prod (convex_Icc _ _)).inter ((convex_Icc _ _).prod (convex_Icc _ _))
  rcases h with ⟨h, hlt⟩ | ⟨h, hlt⟩
  · obtain ⟨s, h₁, h₂, h₃, h₄⟩ : ∃ s, x a ≤ s ∧ s ≤ x a + a ∧ x b ≤ s ∧ s ≤ x b + b := by
      rcases h with h | h
      · exact ⟨x b, by linarith, by linarith, le_rfl, by linarith⟩
      · exact ⟨x a, le_rfl, by linarith, by linarith, by linarith⟩
    obtain ⟨h₅, h₆⟩ := lt_min_iff.mp hlt
    exact ⟨(s, max (y a) (y b)), (s, min (y a + a) (y b + b)), fun e ↦ hlt.ne (congrArg Prod.snd e),
      convex.segment_subset
        ⟨⟨⟨h₁, h₂⟩, le_max_left _ _, h₅.le⟩, ⟨h₃, h₄⟩, le_max_right _ _, h₆.le⟩
        ⟨⟨⟨h₁, h₂⟩, (le_max_left _ _).trans hlt.le, min_le_left _ _⟩, ⟨h₃, h₄⟩,
          (le_max_right _ _).trans hlt.le, min_le_right _ _⟩⟩
  · obtain ⟨s, h₁, h₂, h₃, h₄⟩ : ∃ s, y a ≤ s ∧ s ≤ y a + a ∧ y b ≤ s ∧ s ≤ y b + b := by
      rcases h with h | h
      · exact ⟨y b, by linarith, by linarith, le_rfl, by linarith⟩
      · exact ⟨y a, le_rfl, by linarith, by linarith, by linarith⟩
    obtain ⟨h₅, h₆⟩ := lt_min_iff.mp hlt
    exact ⟨(max (x a) (x b), s), (min (x a + a) (x b + b), s), fun e ↦ hlt.ne (congrArg Prod.fst e),
      convex.segment_subset
        ⟨⟨⟨le_max_left _ _, h₅.le⟩, h₁, h₂⟩, ⟨le_max_right _ _, h₆.le⟩, h₃, h₄⟩
        ⟨⟨⟨(le_max_left _ _).trans hlt.le, min_le_left _ _⟩, h₁, h₂⟩,
          ⟨(le_max_right _ _).trans hlt.le, min_le_right _ _⟩, h₃, h₄⟩⟩

/-- **The 17 connected squares in a tiling of the plane.** There is a tiling of the plane with one
square of each side `1, 2, 3, …` in which, for each `n ≤ 17`, the squares `1, …, n` are connected
along segments. -/
theorem exists_tiling : ∃ x y : ℕ → ℤ, IsTiling {n | 1 ≤ n} (fun n ↦ x n) (fun n ↦ y n) ∧
    ∀ n ≤ 17, ConnectedBy (ShareSegment (fun n ↦ x n) (fun n ↦ y n)) n := by
  obtain ⟨U, x₁, y₁, p, q, w, l, hext, hbox⟩ := fills_ell.exists_box (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    fun n hn ↦ (ell_pos _ (exists_mem_ell hn)).2.1
  obtain ⟨x, y, hsame, h⟩ := hbox.exists_plane
  refine ⟨x, y, isTiling_of_cells h, fun n hn ↦ ?_⟩
  have pos : ∀ k ∈ ellU, x k = ellX k ∧ y k = ellY k := fun k hk ↦
    ⟨(hsame k (hext.sub hk)).1.trans (hext.same k hk).1,
      (hsame k (hext.sub hk)).2.trans (hext.same k hk).2⟩
  let r : ℕ → ℕ → Prop := fun a b ↦ a ∈ Set.Icc 1 n ∧ b ∈ Set.Icc 1 n ∧
    ShareSegment (fun n ↦ x n) (fun n ↦ y n) a b
  have hsymm : Std.Symm r := ⟨fun a b ⟨ha, hb, c, d, hcd, hs⟩ ↦
    ⟨hb, ha, c, d, hcd, Set.inter_comm _ _ ▸ hs⟩⟩
  have one : ∀ i, 1 ≤ i → i ≤ n → Relation.ReflTransGen r i 1 := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi hin
      rcases hi.eq_or_lt with rfl | hi2
      · exact .refl
      have hiU := mem_ellU hi (hin.trans hn)
      obtain ⟨j, hj, hji, hs⟩ := ell_connected _ (exists_mem_ell hiU) hi2 (hin.trans hn)
      obtain ⟨hj1, -, hjx, hjy⟩ := ell_pos j hj
      have hjU : j.1 ∈ ellU := List.mem_toFinset.mpr (List.mem_map_of_mem hj)
      refine .head ⟨⟨hi, hin⟩, ⟨hj1, hji.le.trans hin⟩, shareSegment_of_le ?_⟩
        (ih _ hji hj1 (hji.le.trans hin))
      rw [← hjx, ← hjy, ← (pos _ hjU).1, ← (pos _ hjU).2] at hs
      simp only [← (pos _ hiU).1, ← (pos _ hiU).2] at hs
      exact_mod_cast hs
  exact fun i hi j hj ↦ (one i hi.1 hi.2).trans
    (Relation.ReflTransGen.stdSymm.symm _ _ (one j hj.1 hj.2))

end ConnectedPlane
