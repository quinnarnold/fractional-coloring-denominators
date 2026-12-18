module
public import Theory.ColorOrder
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section
namespace Theory.ColorPerturb

open Finset Theory.ColorOrder

/-!
# Fourier perturbations for the coloring construction

Coordinates and words are both represented by their sets of one bits,
using the masks of `Theory.ColorOrder`. All coefficients are exact rationals.
A word on an ambient set of bits A ranges over A.powerset. The parity
and the test only see their indicated coordinates.

* `expansion` treats the sign reversal directly. With a private bit on
  both sides, `positive_count`, `mass_exact` and `coeff_recover` verify
  balance, the absolute coefficient sum and the actual Walsh coefficients.
* `rectangle_eq` turns the intersection statistic into a row on full
  mask tuples, assuming the nonconstant lower-support moments vanish.
  `row_recover` separately computes the Fourier transform on the whole
  cube. `row_integral` and `scaled_new` give an integral row with final
  coefficient equal to one up to sign.
* `grid_triangular` uses the marker hypotheses in ColorOrder.
  `next_integral` and `group_growth` are conditional one-step results.
  They assume a tight row and the required bounds on the preceding
  terms. Restoring fixed bit positions, combining groups and grids,
  imposing all tests by graph gadgets, and estimating the asymptotic
  denominator remain outside this module.
-/

variable {P Q S D A : Mask}

/-- The parity sign of mask S at word u. -/
def w (S u : Mask) : ℚ := ∏ i ∈ S, if i ∈ u then -1 else 1

theorem w_comm (S u : Mask) : w S u = w u S := by
  unfold w
  rw [← prod_filter, ← prod_filter, filter_mem_eq_inter, filter_mem_eq_inter,
    inter_comm]

theorem w_square (S u : Mask) : w S u * w S u = 1 := by
  unfold w
  rw [← prod_mul_distrib]
  apply prod_eq_one
  intro i _
  by_cases hi : i ∈ u <;> simp [hi]

theorem w_sign (S u : Mask) : w S u = 1 ∨ w S u = -1 := by
  have t : (w S u - 1) * (w S u + 1) = 0 := by nlinarith [w_square S u]
  rcases mul_eq_zero.mp t with h|h <;> [left; right] <;> linarith

theorem w_delete (h : D ⊆ S) (u : Mask) : w (S \ D) u = w S u * w D u := by
  have e : w (S \ D) u * w D u = w S u := prod_sdiff h
  rw [← e, mul_assoc, w_square, mul_one]

theorem w_xor (P Q u : Mask) :
    w ((P \ Q) ∪ (Q \ P)) u = w P u * w Q u := by
  have d : Disjoint (P \ Q) (Q \ P) := disjoint_sdiff.mono_left sdiff_subset
  have a : w (P ∩ Q) u * w (P \ Q) u = w P u := prod_inter_mul_prod_sdiff _ _ _
  have b : w (P ∩ Q) u * w (Q \ P) u = w Q u := by
    rw [inter_comm]
    exact prod_inter_mul_prod_sdiff _ _ _
  have e : w ((P \ Q) ∪ (Q \ P)) u = w (P \ Q) u * w (Q \ P) u := prod_union d
  rw [e, ← a, ← b, mul_mul_mul_comm (w (P ∩ Q) u), w_square, one_mul]

theorem character_sum (S u : Mask) :
    (∑ D ∈ S.powerset, w D u) = if Disjoint S u then (2:ℚ)^S.card else 0 := by
  unfold w
  rw [← prod_one_add]
  split
  next h =>
    rw [← prod_const]
    apply prod_congr rfl
    intro i hi
    norm_num [disjoint_left.mp h hi]
  next h =>
    rw [disjoint_left] at h
    push Not at h
    obtain ⟨i,hi,hu⟩ := h
    exact prod_eq_zero hi (by simp [hu])

theorem w_balanced (h : S.Nonempty) (hs : S ⊆ A) :
    ∑ u ∈ A.powerset, w S u = 0 := by
  have n : ¬ Disjoint A S := by
    obtain ⟨i,hi⟩ := h
    exact fun d => (disjoint_left.mp d (hs hi)) hi
  simp_rw [w_comm S, character_sum, ite_eq_right n]

/-- Dyadic denominator and its reciprocal for the common bits. -/
def denom (P Q : Mask) : ℚ := 2^(P ∩ Q).card
def eta (P Q : Mask) : ℚ := (denom P Q)⁻¹

theorem denom_ge_one (P Q : Mask) : 1 ≤ denom P Q :=
  one_le_pow₀ (by norm_num)

theorem denom_pos (P Q : Mask) : 0 < denom P Q :=
  zero_lt_one.trans_le (denom_ge_one P Q)

theorem eta_pos (P Q : Mask) : 0 < eta P Q := inv_pos.mpr (denom_pos _ _)

theorem eta_le_one (P Q : Mask) : eta P Q ≤ 1 :=
  inv_le_one_of_one_le₀ (denom_ge_one P Q)

theorem denom_eta (P Q : Mask) : denom P Q * eta P Q = 1 :=
  mul_inv_cancel₀ (denom_pos _ _).ne'

/-- Reverse the old parity exactly when the common bits are zero
and the symmetric difference has even parity. -/
def test (P Q u : Mask) : ℚ :=
  if Disjoint (P ∩ Q) u ∧ w ((P \ Q) ∪ (Q \ P)) u = 1 then -w P u else w P u

theorem test_sign (P Q u : Mask) : test P Q u = 1 ∨ test P Q u = -1 := by
  unfold test
  split
  · rcases w_sign P u with h|h <;> simp [h]
  · exact w_sign P u

/-- The direct expansion, including the degenerate cases P = Q and
an empty intersection. Neither private-bit hypothesis is needed here. -/
theorem expansion (P Q u : Mask) :
    test P Q u = w P u - eta P Q *
      ∑ D ∈ (P ∩ Q).powerset, (w (P \ D) u + w (Q \ D) u) := by
  have h : (∑ D ∈ (P ∩ Q).powerset, (w (P \ D) u + w (Q \ D) u)) =
      (w P u + w Q u) * (if Disjoint (P ∩ Q) u then denom P Q else 0) := by
    rw [denom, ← character_sum, mul_sum]
    apply sum_congr rfl
    intro D hd
    have s := mem_powerset.mp hd
    rw [w_delete (s.trans inter_subset_left), w_delete (s.trans inter_subset_right), add_mul]
  rw [h, test, w_xor]
  by_cases hd : Disjoint (P ∩ Q) u
  · simp only [hd, true_and, ite_true]
    rw [mul_left_comm, mul_comm (eta P Q), denom_eta, mul_one]
    rcases w_sign P u with p|p <;> rcases w_sign Q u with q|q <;> norm_num [p,q]
  · simp [hd]

/-! The private bits distinguish the two families of masks. -/

def Private (P Q : Mask) : Prop := (P \ Q).Nonempty ∧ (Q \ P).Nonempty

theorem Private.ne (h : Private P Q) : P ≠ Q := by
  obtain ⟨i,hi⟩ := h.1
  exact fun e => (mem_sdiff.mp hi).2 (e ▸ (mem_sdiff.mp hi).1)

def deletes (S F : Mask) := F.powerset.image fun D => S \ D

/-- This is an indexing set. It can include P with coefficient zero. -/
def terms (P Q : Mask) : Finset Mask := deletes P (P ∩ Q) ∪ deletes Q (P ∩ Q)

theorem mem_deletes {F : Mask} :
    D ∈ deletes S F ↔ ∃ T ⊆ F, S \ T = D := by
  simp [deletes]

theorem original (S F : Mask) : S ∈ deletes S F :=
  mem_deletes.mpr ⟨∅,empty_subset _,by simp⟩

theorem old_mem (P Q : Mask) : P ∈ terms P Q := mem_union.mpr (.inl (original _ _))
theorem new_mem (P Q : Mask) : Q ∈ terms P Q := mem_union.mpr (.inr (original _ _))

theorem delete_injective {F : Mask} (hf : F ⊆ S) :
    Set.InjOn (fun D => S \ D) (↑F.powerset : Set Mask) := by
  intro D hd E he h
  have d := (mem_powerset.mp hd).trans hf
  have e := (mem_powerset.mp he).trans hf
  exact (Finset.sdiff_sdiff_eq_self d).symm.trans
    ((congrArg (fun T => S \ T) h).trans (Finset.sdiff_sdiff_eq_self e))

theorem Private.disjoint (h : Private P Q) :
    Disjoint (deletes P (P ∩ Q)) (deletes Q (P ∩ Q)) := by
  obtain ⟨i,hi⟩ := h.1
  obtain ⟨hp,hq⟩ := mem_sdiff.mp hi
  rw [disjoint_left]
  intro S hs hs'
  obtain ⟨D,hd,rfl⟩ := mem_deletes.mp hs
  obtain ⟨E,_,e⟩ := mem_deletes.mp hs'
  have g : i ∈ P \ D := mem_sdiff.mpr ⟨hp,fun k => hq (mem_inter.mp (hd k)).2⟩
  rw [← e] at g
  exact hq (mem_sdiff.mp g).1

theorem Private.card (h : Private P Q) :
    (terms P Q).card = 2 * 2^(P ∩ Q).card := by
  rw [terms, card_union_of_disjoint h.disjoint, deletes, deletes,
    card_image_of_injOn (delete_injective inter_subset_left),
    card_image_of_injOn (delete_injective inter_subset_right), card_powerset, two_mul]

theorem term_subset (h : S ∈ terms P Q) : S ⊆ P ∨ S ⊆ Q := by
  rcases mem_union.mp h with g|g
  · obtain ⟨_,_,rfl⟩ := mem_deletes.mp g
    exact .inl sdiff_subset
  · obtain ⟨_,_,rfl⟩ := mem_deletes.mp g
    exact .inr sdiff_subset

theorem Private.nonempty (h : Private P Q) (hs : S ∈ terms P Q) : S.Nonempty := by
  rcases mem_union.mp hs with g|g
  · obtain ⟨D,hd,rfl⟩ := mem_deletes.mp g
    obtain ⟨i,hi⟩ := h.1
    obtain ⟨hp,hq⟩ := mem_sdiff.mp hi
    exact ⟨i,mem_sdiff.mpr ⟨hp,fun k => hq (mem_inter.mp (hd k)).2⟩⟩
  · obtain ⟨D,hd,rfl⟩ := mem_deletes.mp g
    obtain ⟨i,hi⟩ := h.2
    obtain ⟨hq,hp⟩ := mem_sdiff.mp hi
    exact ⟨i,mem_sdiff.mpr ⟨hq,fun k => hp (mem_inter.mp (hd k)).1⟩⟩

/-- Walsh coefficient, extended by zero outside the displayed masks.
Use with Private P Q so that no two listed masks coincide. -/
def coeff (P Q S : Mask) : ℚ :=
  if S ∈ terms P Q then (if S = P then 1 else 0) - eta P Q else 0

theorem coeff_old (P Q : Mask) : coeff P Q P = 1 - eta P Q := by
  simp [coeff, old_mem]

theorem coeff_new (h : Private P Q) : coeff P Q Q = -eta P Q := by
  simp [coeff, new_mem, h.ne.symm]

theorem coeff_other (hne : S ≠ P) : |coeff P Q S| ≤ eta P Q := by
  by_cases hm : S ∈ terms P Q
  · simp [coeff,hm,hne,abs_of_pos (eta_pos _ _)]
  · simpa [coeff,hm] using (eta_pos P Q).le

theorem coeff_bound (P Q S : Mask) : |coeff P Q S| ≤ 1 := by
  by_cases he : S = P
  · subst S
    rw [coeff_old, abs_of_nonneg (sub_nonneg.mpr (eta_le_one _ _))]
    linarith [eta_pos P Q]
  · exact (coeff_other he).trans (eta_le_one _ _)

theorem coeff_expansion (h : Private P Q) (u : Mask) :
    test P Q u = ∑ S ∈ terms P Q, coeff P Q S * w S u := by
  have e : (∑ S ∈ terms P Q, w S u) =
      ∑ D ∈ (P ∩ Q).powerset, (w (P \ D) u + w (Q \ D) u) := by
    rw [terms, sum_union h.disjoint, deletes, deletes,
      sum_image (delete_injective inter_subset_left),
      sum_image (delete_injective inter_subset_right), sum_add_distrib]
  rw [expansion, ← e]
  calc
    _ = ∑ S ∈ terms P Q,
        ((if S = P then w S u else 0) - eta P Q * w S u) := by
      rw [sum_sub_distrib, sum_ite_eq', ite_eq_left (old_mem P Q), mul_sum]
    _ = _ := by
      apply sum_congr rfl
      intro S hs
      simp [coeff,hs,sub_mul,ite_mul]

/-- The test has zero mean on any ambient cube containing both masks. -/
theorem balanced (h : Private P Q) (hp : P ⊆ A) (hq : Q ⊆ A) :
    ∑ u ∈ A.powerset, test P Q u = 0 := by
  simp_rw [coeff_expansion h]
  rw [sum_comm]
  apply sum_eq_zero
  intro S hs
  have ss : S ⊆ A := (term_subset hs).elim (·.trans hp) (·.trans hq)
  rw [← mul_sum, w_balanced (h.nonempty hs) ss, mul_zero]

/-- Exactly half the words pass. -/
theorem positive_count (h : Private P Q) (hp : P ⊆ A) (hq : Q ⊆ A) :
    2 * (A.powerset.filter fun u => test P Q u = 1).card = 2^A.card := by
  have e (u : Mask) : (2:ℚ) * (if test P Q u = 1 then 1 else 0) = 1 + test P Q u := by
    rcases test_sign P Q u with ht|ht <;> norm_num [ht]
  have g := sum_congr (s₁ := A.powerset) rfl (fun u _ => e u)
  rw [← mul_sum, sum_boole, sum_add_distrib, balanced h hp hq, add_zero, sum_const,
    card_powerset, nsmul_eq_mul, mul_one] at g
  exact_mod_cast g

/-- Multiplying by the common dyadic denominator clears all coefficients. -/
theorem coeff_integral (P Q S : Mask) : ∃ z : ℤ, denom P Q * coeff P Q S = z := by
  by_cases hm : S ∈ terms P Q
  · by_cases e : S = P
    · subst S
      refine ⟨(2:ℤ)^(P ∩ Q).card - 1, ?_⟩
      rw [coeff_old, mul_sub, denom_eta, mul_one]
      simp [denom]
    · refine ⟨-1, ?_⟩
      simp [coeff,hm,e,denom_eta]
  · exact ⟨0,by simp [coeff,hm]⟩

theorem mass_exact (h : Private P Q) :
    ∑ S ∈ terms P Q, |coeff P Q S| = 3 - 2 * eta P Q := by
  have g (S : Mask) (hs : S ∈ terms P Q) :
      |coeff P Q S| = (if S = P then 1 - 2 * eta P Q else 0) + eta P Q := by
    by_cases e : S = P
    · subst S
      rw [coeff_old, abs_of_nonneg (sub_nonneg.mpr (eta_le_one _ _)), ite_eq_left rfl]
      ring
    · simp [coeff,hs,e,abs_of_pos (eta_pos _ _)]
  rw [sum_congr rfl g, sum_add_distrib, sum_ite_eq', ite_eq_left (old_mem P Q),
    sum_const, nsmul_eq_mul, h.card, Nat.cast_mul, Nat.cast_pow, Nat.cast_two]
  change 1 - 2 * eta P Q + 2 * denom P Q * eta P Q = _
  rw [mul_assoc,denom_eta]
  ring

theorem mass_le (h : Private P Q) : ∑ S ∈ terms P Q, |coeff P Q S| ≤ 3 := by
  rw [mass_exact h]
  linarith [eta_pos P Q]

/-! The full-support product of signs on r axes. -/

variable {r : ℕ} {X Y Z : Point r Mask}

def Boxes (X Y : Point r Mask) := ∀ i, Private (X i) (Y i)

def grid (X Y : Point r Mask) : Finset (Point r Mask) :=
  Fintype.piFinset fun i => terms (X i) (Y i)

def row (X Y Z : Point r Mask) : ℚ := ∏ i, coeff (X i) (Y i) (Z i)
def scale (X Y : Point r Mask) : ℚ := ∏ i, denom (X i) (Y i)
def parity (Z u : Point r Mask) : ℚ := ∏ i, w (Z i) (u i)
def fullTest (X Y u : Point r Mask) : ℚ := ∏ i, test (X i) (Y i) (u i)

theorem grid_old (X Y : Point r Mask) : X ∈ grid X Y :=
  Fintype.mem_piFinset.mpr fun _ => old_mem _ _

theorem grid_new (X Y : Point r Mask) : Y ∈ grid X Y :=
  Fintype.mem_piFinset.mpr fun _ => new_mem _ _

theorem row_zero (h : Z ∉ grid X Y) : row X Y Z = 0 := by
  rw [grid, Fintype.mem_piFinset] at h
  push Not at h
  obtain ⟨i,hi⟩ := h
  exact prod_eq_zero (mem_univ i) (by simp [coeff,hi])

theorem Boxes.full (h : Boxes X Y) (hz : Z ∈ grid X Y) (i : Fin r) :
    (Z i).Nonempty := (h i).nonempty (Fintype.mem_piFinset.mp hz i)

theorem full_expansion (h : Boxes X Y) (u : Point r Mask) :
    fullTest X Y u = ∑ Z ∈ grid X Y, row X Y Z * parity Z u := by
  calc
    _ = ∏ i, ∑ S ∈ terms (X i) (Y i), coeff (X i) (Y i) S * w S (u i) := by
      exact prod_congr rfl fun i _ => coeff_expansion (h i) _
    _ = _ := by
      rw [prod_univ_sum]
      simp only [prod_mul_distrib, grid, row, parity]

/-- c_Z for any finite set of colors with assigned grid words.
The assignment need not have uniform marginals for this identity. -/
def coordinate {α : Type} (B : Finset α) (u : α → Point r Mask) (Z : Point r Mask) : ℚ :=
  ∑ b ∈ B, parity Z (u b)

theorem tested_row {α : Type} (B : Finset α) (u : α → Point r Mask) (h : Boxes X Y) :
    (∑ b ∈ B, fullTest X Y (u b)) =
      ∑ Z ∈ grid X Y, row X Y Z * coordinate B u Z := by
  simp_rw [full_expansion h]
  rw [sum_comm]
  simp only [coordinate, mul_sum]

theorem row_old (X Y : Point r Mask) :
    row X Y X = ∏ i, (1 - eta (X i) (Y i)) := by
  simp only [row, coeff_old]

theorem row_new (h : Boxes X Y) :
    row X Y Y = (-1)^r * ∏ i, eta (X i) (Y i) := by
  calc
    _ = ∏ i, -eta (X i) (Y i) := prod_congr rfl fun i _ => coeff_new (h i)
    _ = _ := by rw [prod_neg,card_univ,Fintype.card_fin]

theorem scale_pos (X Y : Point r Mask) : 0 < scale X Y :=
  prod_pos fun _ _ => denom_pos _ _

theorem scale_formula (X Y : Point r Mask) :
    scale X Y = 2^(∑ i, (X i ∩ Y i).card) := by
  simp only [scale,denom,prod_pow_eq_pow_sum]

theorem row_integral (X Y Z : Point r Mask) : ∃ z : ℤ, scale X Y * row X Y Z = z := by
  obtain ⟨a,ha⟩ := Classical.axiomOfChoice fun i => coeff_integral (X i) (Y i) (Z i)
  refine ⟨∏ i, a i, ?_⟩
  rw [scale, row, ← prod_mul_distrib, Int.cast_prod]
  exact prod_congr rfl fun i _ => ha i

theorem scaled_new (h : Boxes X Y) : scale X Y * row X Y Y = (-1)^r := by
  rw [row_new h, mul_left_comm, scale, ← prod_mul_distrib]
  simp [denom_eta]

theorem row_abs_le (X Y Z : Point r Mask) : |row X Y Z| ≤ 1 := by
  rw [row,abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => coeff_bound _ _ _

/-- Any differing axis controls the entire coefficient, including at
the new tuple. -/
theorem row_other_axis {i : Fin r} (different : Z i ≠ X i) :
    |row X Y Z| ≤ eta (X i) (Y i) := by
  rw [row, abs_prod, ← mul_prod_erase _ _ (mem_univ i)]
  exact (mul_le_of_le_one_right (abs_nonneg _)
    (prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => coeff_bound _ _ _))).trans
      (coeff_other different)

theorem row_other (hne : Z ≠ X) {b : ℚ} (small : ∀ i, eta (X i) (Y i) ≤ b) :
    |row X Y Z| ≤ b := by
  obtain ⟨i,hi⟩ : ∃ i, Z i ≠ X i := by
    by_contra! h
    exact hne (funext h)
  exact (row_other_axis hi).trans (small i)

theorem row_mass (h : Boxes X Y) : (∑ Z ∈ grid X Y, |row X Y Z|) ≤ 3^r := by
  have eq : (∑ Z ∈ grid X Y, |row X Y Z|) =
      ∏ i, ∑ S ∈ terms (X i) (Y i), |coeff (X i) (Y i) S| := by
    rw [prod_univ_sum]
    simp only [grid,row,abs_prod]
  rw [eq]
  calc
    _ ≤ ∏ _ : Fin r, (3:ℚ) :=
      prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (fun i _ => mass_le (h i))
    _ = _ := by simp

theorem row_old_lb (X Y : Point r Mask) :
    1 - (∑ i, eta (X i) (Y i)) ≤ row X Y X := by
  rw [row_old]
  suffices k : ∀ s : Finset (Fin r), 1 - (∑ i ∈ s, eta (X i) (Y i)) ≤
      ∏ i ∈ s, (1 - eta (X i) (Y i)) from k univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi]
    have m := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (eta_le_one (X i) (Y i)))
    have n : 0 ≤ ∑ j ∈ s, eta (X j) (Y j) :=
      sum_nonneg fun _ _ => (eta_pos _ _).le
    nlinarith [mul_nonneg (eta_pos (X i) (Y i)).le n]

/-! Projective expansion of a rectangle. Missing axes contribute the
constant character alone. Vanishing of the lower-support coordinates
therefore eliminates all intermediate terms. -/

def support (Z : Point r Mask) := univ.filter fun i => Z i ≠ ∅

def onAxes (X Y : Point r Mask) (J : Finset (Fin r)) (i : Fin r) : Finset Mask :=
  if i ∈ J then terms (X i) (Y i) else {∅}

def partRow (X Y : Point r Mask) (J : Finset (Fin r)) (Z : Point r Mask) : ℚ :=
  ∏ i, if i ∈ J then coeff (X i) (Y i) (Z i) else 1

theorem projected_support (h : Boxes X Y) (J : Finset (Fin r))
    (hz : Z ∈ Fintype.piFinset (onAxes X Y J)) : support Z = J := by
  ext i
  have hi := Fintype.mem_piFinset.mp hz i
  by_cases hJ : i ∈ J
  · rw [onAxes, ite_eq_left hJ] at hi
    simp [support,hJ, (h i).nonempty hi |>.ne_empty]
  · rw [onAxes, ite_eq_right hJ, mem_singleton] at hi
    simp [support,hJ,hi]

theorem projected_expansion (h : Boxes X Y) (J : Finset (Fin r)) (u : Point r Mask) :
    (∏ i ∈ J, test (X i) (Y i) (u i)) =
    ∑ Z ∈ Fintype.piFinset (onAxes X Y J), partRow X Y J Z * parity Z u := by
  have e (i : Fin r) : (if i ∈ J then test (X i) (Y i) (u i) else 1) =
      ∑ S ∈ onAxes X Y J i, (if i ∈ J then coeff (X i) (Y i) S else 1) * w S (u i) := by
    by_cases hi : i ∈ J
    · simpa [onAxes,hi] using coeff_expansion (h i) (u i)
    · simp [onAxes,hi,w]
  calc
    _ = ∏ i, if i ∈ J then test (X i) (Y i) (u i) else 1 := by
      rw [← prod_filter,filter_mem_eq_inter,univ_inter]
    _ = _ := by
      simp_rw [e]
      rw [prod_univ_sum]
      simp only [prod_mul_distrib,partRow,parity]

variable {α : Type} {B : Finset α} {u : α → Point r Mask}

/-- It suffices to assume the lower-support coordinates vanish inside
the given finite product of lists of masks (including empty masks). -/
def LowerZero (B : Finset α) (u : α → Point r Mask) (X Y : Point r Mask) : Prop :=
  ∀ Z, (∀ i, Z i = ∅ ∨ Z i ∈ terms (X i) (Y i)) →
    (support Z).Nonempty → support Z ≠ univ → coordinate B u Z = 0

theorem projected_zero (h : Boxes X Y) (lower : LowerZero B u X Y) {J : Finset (Fin r)}
    (hj : J.Nonempty) (hj' : J ≠ univ) :
    ∑ b ∈ B, ∏ i ∈ J, test (X i) (Y i) (u b i) = 0 := by
  simp_rw [projected_expansion h J]
  rw [sum_comm]
  apply sum_eq_zero
  intro Z hz
  rw [← mul_sum]
  have hs := projected_support h J hz
  have e : coordinate B u Z = 0 := by
    refine lower Z ?_ (hs.symm ▸ hj) (hs.symm ▸ hj')
    intro i
    have hi := Fintype.mem_piFinset.mp hz i
    by_cases he : i ∈ J
    · exact .inr (by simpa [onAxes,he] using hi)
    · exact .inl (by simpa [onAxes,he] using hi)
  exact mul_eq_zero_of_right _ e

def rectangle (B : Finset α) (u : α → Point r Mask) (X Y : Point r Mask) : Finset α :=
  B.filter fun b => ∀ i, test (X i) (Y i) (u b i) = 1

theorem positive_product (X Y z : Point r Mask) :
    (∏ i, (1 + test (X i) (Y i) (z i))) =
      (2:ℚ)^r * if ∀ i, test (X i) (Y i) (z i) = 1 then 1 else 0 := by
  split
  next h =>
    simp_rw [h]
    norm_num [prod_const]
  next h =>
    push Not at h
    obtain ⟨i,hi⟩ := h
    have e := (test_sign (X i) (Y i) (z i)).resolve_left hi
    rw [mul_zero]
    exact prod_eq_zero (mem_univ i) (by simp [e])

/-- After lower-support moments have been set to zero, the rectangle
test has precisely the triangular row. No uniformity of individual cells
is assumed. -/
theorem rectangle_eq (hr : 0 < r) (h : Boxes X Y) (lower : LowerZero B u X Y) :
    (2:ℚ)^r * (rectangle B u X Y).card =
      B.card + ∑ Z ∈ grid X Y, row X Y Z * coordinate B u Z := by
  have d : (∅ : Finset (Fin r)) ≠ univ := by
    intro e
    have hi : (⟨0,hr⟩ : Fin r) ∈ (∅ : Finset (Fin r)) := e.symm ▸ mem_univ _
    exact notMem_empty _ hi
  let p (J : Finset (Fin r)) := ∑ b ∈ B, ∏ i ∈ J, test (X i) (Y i) (u b i)
  let L := (univ : Finset (Fin r)).powerset
  have hz : ∑ J ∈ (L.erase ∅).erase univ, p J = 0 := by
    apply sum_eq_zero
    intro J hj
    obtain ⟨h1,h2⟩ := mem_erase.mp hj
    exact projected_zero h lower (nonempty_iff_ne_empty.mpr (mem_erase.mp h2).1) h1
  have e0 : ∅ ∈ L := mem_powerset.mpr (empty_subset _)
  have e1 : univ ∈ L.erase ∅ := mem_erase.mpr ⟨d.symm,mem_powerset.mpr (subset_refl _)⟩
  calc
    _ = ∑ b ∈ B, ∏ i, (1 + test (X i) (Y i) (u b i)) := by
      simp_rw [positive_product, ← mul_sum, sum_boole]
      rfl
    _ = ∑ J ∈ L, p J := by
      simp_rw [prod_one_add]
      rw [sum_comm]
    _ = _ := by
      rw [← add_sum_erase _ _ e0, ← add_sum_erase _ _ e1, hz, add_zero, ← tested_row B u h]
      simp [p,fullTest]

/-! Join the coefficient support to the mask order. -/

section Ordered

variable {width weight : Fin r → ℕ} {m : ℕ} {axes : Fin r → List Mask}
    {L : List (Point r (Bool × Mask))} {v v' : Point r (Bool × Mask)}

theorem group_boxes (h : GroupOrder axes L)
    (a : ∀ i, Axis (width i) (weight i) m (axes i)) (e : Step L v v') :
    Boxes (masks width m v) (masks width m v') := by
  intro i
  obtain ⟨_,_,s,t⟩ := h.private_bits a e i
  exact ⟨card_pos.mp (by omega), card_pos.mp (by omega)⟩

/-- Every term of the rectangular product away from the two
distinguished corners has smaller total weight or loses agreement
through the group's first unanimous marker. -/
theorem grid_triangular (h : GroupOrder axes L)
    (a : ∀ i, Axis (width i) (weight i) m (axes i)) (e : Step L v v')
    (read : Fin r → Bool × Mask → ℕ → Bool) (pre : Fin r → ℕ → Bool) (p : ℕ)
    (earlier : ∀ i x j, j < p → read i x j = pre i j)
    (different : ∀ j < p, ¬ ∃ b, ∀ i, pre i j = b)
    (current : ∀ i x, read i x p = x.1)
    (hz : Z ∈ grid (masks width m v) (masks width m v'))
    (old : Z ≠ masks width m v) (new : Z ≠ masks width m v') :
    weightOf Z < weightOf (masks width m v) ∨
      (weightOf Z = weightOf (masks width m v) ∧
        ∃ take, Z = masks width m (corner take v v') ∧
          ∀ j ≤ p, ¬ Unanimous read (corner take v v') j) := by
  let take (i : Fin r) : Bool := decide (Z i ⊆ masks width m v i)
  have hs (i : Fin r) : Z i ⊆ masks width m (corner take v v') i := by
    have hi := term_subset (Fintype.mem_piFinset.mp hz i)
    by_cases hi' : Z i ⊆ masks width m v i
    · have ht : take i = true := decide_eq_true hi'
      simpa [masks,corner,ht] using hi'
    · have ht : take i = false := decide_eq_false hi'
      simpa [masks,corner,ht] using hi.resolve_left hi'
  rcases h.triangular a e read pre p earlier different current take Z hs old new with
    l|⟨ht,hz',lost⟩
  · exact .inl l
  · exact .inr ⟨ht,take,hz',lost⟩

/-- At most two bits per axis are spent on private positions. -/
theorem group_weight (h : GroupOrder axes L)
    (a : ∀ i, Axis (width i) (weight i) m (axes i)) (e : Step L v v') :
    weightOf (masks width m v') ≤
      (∑ i, (masks width m v i ∩ masks width m v' i).card) + 2*r := by
  let X := masks width m v
  let Y := masks width m v'
  have b (i : Fin r) : (Y i).card ≤ (X i ∩ Y i).card + 2 := by
    have e' := card_sdiff_add_card_inter (Y i) (X i)
    rw [inter_comm] at e'
    have ht : (Y i \ X i).card = 1 ∨ (Y i \ X i).card = 2 := (h.private_bits a e i).2.2.2
    omega
  have k := sum_le_sum (s := univ) fun i _ => b i
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm r] at k
  exact k

end Ordered

/-! Arithmetic of a tight row. These are local implications, conditional
on the sizes or integrality of the coefficients already reached. -/

def remainder (X Y : Point r Mask) := ((grid X Y).erase X).erase Y

def Tight (X Y : Point r Mask) (x : Point r Mask → ℚ) : Prop :=
  ∑ Z ∈ grid X Y, row X Y Z * x Z = 0

theorem tight_of_rectangle (hr : 0 < r) (h : Boxes X Y) (lower : LowerZero B u X Y)
    (eq : (2:ℚ)^r * (rectangle B u X Y).card = B.card) :
    Tight X Y (coordinate B u) := by
  unfold Tight
  linarith [rectangle_eq hr h lower]

theorem Boxes.ne (h : Boxes X Y) (hr : 0 < r) : X ≠ Y :=
  fun he => (h ⟨0,hr⟩).ne (congrFun he _)

theorem scaled_new_abs (h : Boxes X Y) : scale X Y * |row X Y Y| = 1 := by
  rw [← abs_of_pos (scale_pos X Y), ← abs_mul, scaled_new h, abs_pow]
  simp

variable {x : Point r Mask → ℚ}

theorem next_integral (h : Boxes X Y) (eq : Tight X Y x)
    (earlier : ∀ Z ∈ grid X Y, Z ≠ Y → ∃ z : ℤ, x Z = z) :
    ∃ z : ℤ, x Y = z := by
  let s := (grid X Y).erase Y
  have claim (t : Finset (Point r Mask)) (hs : t ⊆ s) :
      ∃ z : ℤ, (∑ Z ∈ t, scale X Y * (row X Y Z * x Z)) = z := by
    induction t using Finset.induction_on with
    | empty => exact ⟨0,by simp⟩
    | @insert Z t hz ih =>
      obtain ⟨hne,hm⟩ := mem_erase.mp (hs (mem_insert_self _ _))
      obtain ⟨z,hz'⟩ := earlier Z hm hne
      obtain ⟨c,hc⟩ := row_integral X Y Z
      obtain ⟨a,ha⟩ := ih ((subset_insert _ _).trans hs)
      refine ⟨c*z+a,?_⟩
      rw [sum_insert hz, ← mul_assoc, hc, hz', ha, Int.cast_add, Int.cast_mul]
  obtain ⟨z,hz⟩ := claim s (subset_refl _)
  rw [← mul_sum] at hz
  rw [Tight, ← add_sum_erase _ _ (grid_new X Y)] at eq
  have e := congrArg (scale X Y * ·) eq
  rw [mul_add, ← mul_assoc, scaled_new h, mul_zero] at e
  have eq' : (-1:ℚ)^r * x Y = -(z:ℚ) := by
    unfold s at hz
    linarith
  refine ⟨(-1)^r * -z,?_⟩
  rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_neg,
    ← eq', ← mul_assoc, ← mul_pow]
  simp

/-- Paper hypothesis eta_i ≤ 1/(4r), expressed without division. -/
theorem small_sum (hr : 0 < r) (small : ∀ i, 4 * (r:ℚ) ≤ denom (X i) (Y i)) :
    ∑ i, eta (X i) (Y i) ≤ 1/4 := by
  have pos : 0 < (r:ℚ) := by exact_mod_cast hr
  have le (i : Fin r) : 4 * (r:ℚ) * eta (X i) (Y i) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (small i) (eta_pos _ _).le).trans_eq (denom_eta _ _)
  have k := sum_le_sum (s := univ) fun i _ => le i
  rw [← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at k
  apply le_of_mul_le_mul_left _ pos
  linarith

theorem small_single (small : ∑ i, eta (X i) (Y i) ≤ 1/4) (i : Fin r) :
    eta (X i) (Y i) ≤ 1/4 :=
  (single_le_sum (s := univ) (f := fun j => eta (X j) (Y j))
    (fun _ _ => (eta_pos _ _).le) (mem_univ i)).trans small

theorem tail_estimate (small : ∑ i, eta (X i) (Y i) ≤ 1/4)
    (earlier : (∑ Z ∈ remainder X Y, |x Z|) ≤ |x X|) :
    |∑ Z ∈ remainder X Y, row X Y Z * x Z| ≤ 1/4 * |x X| := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left earlier (by norm_num : (0:ℚ) ≤ 1/4))
  rw [mul_sum]
  apply sum_le_sum
  intro Z hz
  have hne := (mem_erase.mp (mem_erase.mp hz).2).1
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (row_other hne (small_single small)) (abs_nonneg _)

/-- Growth at a single step. Doubling at previous steps supplies the bound
on the sum of earlier magnitudes. The scale is two to the total number
of common bits. -/
theorem growth (hr : 0 < r) (h : Boxes X Y) (eq : Tight X Y x)
    (small : ∑ i, eta (X i) (Y i) ≤ 1/4)
    (earlier : (∑ Z ∈ remainder X Y, |x Z|) ≤ |x X|) :
    2 * |x X| ≤ |x Y| ∧ scale X Y * |x X| ≤ 2 * |x Y| := by
  have leading : 3/4 ≤ row X Y X := by linarith [row_old_lb X Y]
  have lead := mul_le_mul_of_nonneg_right leading (abs_nonneg (x X))
  have tail := tail_estimate small earlier
  have hy : Y ∈ (grid X Y).erase X := mem_erase.mpr ⟨(h.ne hr).symm, grid_new _ _⟩
  rw [Tight, ← add_sum_erase _ _ (grid_old X Y), ← add_sum_erase _ _ hy] at eq
  let t := ∑ Z ∈ remainder X Y, row X Y Z * x Z
  have solve : row X Y X * x X = -(row X Y Y * x Y + t) := by
    exact eq_neg_of_add_eq_zero_left eq
  have g := abs_add_le (row X Y Y * x Y) t
  rw [← abs_neg (row X Y Y * x Y + t), ← solve, abs_mul, abs_mul,
    abs_of_nonneg (show 0 ≤ row X Y X by linarith)] at g
  have k : |x X| ≤ 2 * (|row X Y Y| * |x Y|) := by
    change |t| ≤ 1/4 * |x X| at tail
    linarith
  constructor
  · have m := mul_le_mul_of_nonneg_right
      (row_other (h.ne hr).symm (small_single small)) (abs_nonneg (x Y))
    linarith
  · have m := mul_le_mul_of_nonneg_left k (scale_pos X Y).le
    rw [mul_left_comm (scale X Y), ← mul_assoc (scale X Y), scaled_new_abs h, one_mul] at m
    exact m

theorem growth_weight (hr : 0 < r) (h : Boxes X Y) (eq : Tight X Y x)
    (small : ∑ i, eta (X i) (Y i) ≤ 1/4)
    (earlier : (∑ Z ∈ remainder X Y, |x Z|) ≤ |x X|)
    (cost : weightOf Y ≤ (∑ i, (X i ∩ Y i).card) + 2*r) :
    (2:ℚ)^weightOf Y * |x X| ≤ 2^(2*r+1) * |x Y| := by
  have p : (2:ℚ)^weightOf Y ≤ 2^((∑ i, (X i ∩ Y i).card) + 2*r) :=
    pow_le_pow_right₀ (by norm_num) cost
  rw [pow_add, ← scale_formula] at p
  apply (mul_le_mul_of_nonneg_right p (abs_nonneg _)).trans
  rw [mul_comm (scale X Y), mul_assoc, pow_succ, mul_assoc]
  exact mul_le_mul_of_nonneg_left (growth hr h eq small earlier).2 (pow_pos (by norm_num) _).le

/-- Growth estimate for a step of the mask traversal. The
second inequality gives the stated logarithmic ratio with explicit
loss 2r + 1 when the preceding magnitude is positive. -/
theorem group_growth {width weight : Fin r → ℕ} {m : ℕ} {axes : Fin r → List Mask}
    {L : List (Point r (Bool × Mask))} {v v' : Point r (Bool × Mask)}
    (hr : 0 < r) (h : GroupOrder axes L)
    (a : ∀ i, Axis (width i) (weight i) m (axes i)) (e : Step L v v')
    (eq : Tight (masks width m v) (masks width m v') x)
    (small : ∀ i, 4 * (r:ℚ) ≤ denom (masks width m v i) (masks width m v' i))
    (earlier : (∑ Z ∈ remainder (masks width m v) (masks width m v'), |x Z|) ≤
      |x (masks width m v)|) :
    let X := masks width m v
    let Y := masks width m v'
    2 * |x X| ≤ |x Y| ∧ (2:ℚ)^weightOf Y * |x X| ≤ 2^(2*r+1) * |x Y| := by
  have b := group_boxes h a e
  have s := small_sum hr small
  exact ⟨(growth hr b eq s earlier).1, growth_weight hr b eq s earlier (group_weight h a e)⟩

/-! Direct recovery of the coefficients from the signs by Fourier
averaging on any ambient cube containing all the masks in question. -/

theorem orthogonal (hp : P ⊆ A) (hq : Q ⊆ A) :
    (∑ u ∈ A.powerset, w P u * w Q u) = if P = Q then (2:ℚ)^A.card else 0 := by
  by_cases e : P = Q
  · subst Q
    simp [w_square,card_powerset]
  · have ne : ((P \ Q) ∪ (Q \ P)).Nonempty := by
      by_contra! g
      apply e
      ext i
      have t : i ∉ (P \ Q) ∪ (Q \ P) := by simp [g]
      simp only [mem_union,mem_sdiff] at t
      grind
    have sub : (P \ Q) ∪ (Q \ P) ⊆ A :=
      union_subset (sdiff_subset.trans hp) (sdiff_subset.trans hq)
    simp_rw [ite_eq_right e, ← w_xor, w_balanced ne sub]

theorem coeff_recover (h : Private P Q) (hp : P ⊆ A) (hq : Q ⊆ A) (hs : S ⊆ A) :
    (∑ u ∈ A.powerset, test P Q u * w S u) = (2:ℚ)^A.card * coeff P Q S := by
  simp_rw [coeff_expansion h,sum_mul,mul_assoc]
  rw [sum_comm]
  calc
    _ = ∑ R ∈ terms P Q, if R = S then coeff P Q R * (2:ℚ)^A.card else 0 := by
      apply sum_congr rfl
      intro R hr
      have sub : R ⊆ A := (term_subset hr).elim (·.trans hp) (·.trans hq)
      rw [← mul_sum,orthogonal sub hs,mul_ite,mul_zero]
    _ = _ := by
      rw [sum_ite_eq']
      by_cases hm : S ∈ terms P Q
      · rw [ite_eq_left hm,mul_comm]
      · simp [coeff,hm]

theorem row_recover (h : Boxes X Y) (A : Point r Mask)
    (hp : ∀ i, X i ⊆ A i) (hq : ∀ i, Y i ⊆ A i) (hs : ∀ i, Z i ⊆ A i) :
    (∑ u ∈ Fintype.piFinset (fun i => (A i).powerset), fullTest X Y u * parity Z u) =
      (2:ℚ)^(weightOf A) * row X Y Z := by
  calc
    _ = ∏ i, ∑ u ∈ (A i).powerset, test (X i) (Y i) u * w (Z i) u := by
      rw [prod_univ_sum]
      simp only [fullTest,parity,prod_mul_distrib]
    _ = ∏ i, (2:ℚ)^(A i).card * coeff (X i) (Y i) (Z i) :=
      prod_congr rfl fun i _ => coeff_recover (h i) (hp i) (hq i) (hs i)
    _ = _ := by rw [prod_mul_distrib,prod_pow_eq_pow_sum]; rfl

end Theory.ColorPerturb
