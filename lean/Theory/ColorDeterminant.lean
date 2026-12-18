module
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# A determinant bound for fractional coloring

The incidence columns are binary. Surplus variables give negative
unit columns. Allowing a column-dependent sign on the border deals
with both kinds at once. We use a Schur complement to compute the
bordered determinant and the trace of its Gram matrix to bound it.
The resulting inequality uses natural powers only.
-/

namespace Theory.ColorDeterminant

open Matrix Finset Module
open scoped Matrix

variable {V I : Type} [Fintype V] [DecidableEq V]

/-- Product bound at a specified positive arithmetic mean. -/
theorem product_bound {W : Type} [Fintype W] (z : W → ℝ) (h : ∀ i, 0 ≤ z i)
    {m : ℝ} (hm : 0 < m) (sum : (∑ i, z i) = Fintype.card W * m) :
    (∏ i, z i) ≤ m ^ Fintype.card W := by
  have point (i) : z i ≤ m * Real.exp (z i / m - 1) := by
    rw [mul_comm, ← div_le_iff₀ hm]
    simpa using Real.add_one_le_exp (z i / m - 1)
  have total : (∑ i, (z i / m - 1)) = 0 := by
    rw [sum_sub_distrib, ← sum_div, sum, mul_div_cancel_right₀ _ hm.ne']
    simp
  calc
    _ ≤ ∏ i, (m * Real.exp (z i / m - 1)) :=
      prod_le_prod₀ (fun i _ => h i) (fun i _ => point i)
    _ = _ := by rw [prod_mul_distrib,← Real.exp_sum,total]; simp

/-- A matrix of signs has squared determinant at most n^n.
This is the needed case of Hadamard's inequality. -/
theorem sign_bound [Nonempty V] (A : Matrix V V ℝ) (h : ∀ i j, A i j ^ 2 = 1) :
    A.det ^ 2 ≤ (Fintype.card V : ℝ) ^ Fintype.card V := by
  let G := Aᴴ * A
  have hg : G.IsHermitian := isHermitian_conjTranspose_mul_self A
  have tr : G.trace = (Fintype.card V : ℝ) * Fintype.card V := by
    simp [G, Matrix.trace, Matrix.mul_apply, ← sq, h]
  have sum : (∑ i, hg.eigenvalues i) =
      (Fintype.card V : ℝ) * Fintype.card V := by
    simpa only [RCLike.ofReal_real_eq_id,id] using hg.trace_eq_sum_eigenvalues.symm.trans tr
  have pos : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have b := product_bound _ (eigenvalues_conjTranspose_mul_self_nonneg A) pos sum
  have eq : G.det = ∏ i, hg.eigenvalues i := by
    simpa only [RCLike.ofReal_real_eq_id,id] using hg.det_eq_prod_eigenvalues
  rw [← eq] at b
  simpa [G,Matrix.det_mul,sq] using b

/-- Column j contains only zero and a single sign. -/
def Signed (A : Matrix V I ℤ) : Prop :=
  ∀ j, ∃ c : ℤ, c^2 = 1 ∧ ∀ i, A i j = 0 ∨ A i j = c

/-- Squared form of the bound 2^n |det A| ≤ (n+1)^((n+1)/2). -/
def Bound (n d : ℕ) : Prop := 2^(2*n) * d^2 ≤ (n+1)^(n+1)

theorem Bound.capped {n d : ℕ} (h : Bound n d) : d ≤ (n+1)^(n+1) := by
  have dp : d ≤ d^2 := by nlinarith
  exact dp.trans ((Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0 < 2))).trans h)

theorem Bound.down {n d k : ℕ} (h : Bound n d) (hk : k ≤ d) : Bound n k :=
  (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk 2)).trans h

theorem natAbs_cast (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

/-- Binary columns and negative unit columns both satisfy this bound. -/
theorem signed_bound {A : Matrix V V ℤ} (h : Signed A) :
    Bound (Fintype.card V) A.det.natAbs := by
  choose c sign values using h
  let M : Matrix V V ℝ := A.map (fun x => (x:ℝ))
  let B : Matrix Unit V ℝ := Matrix.of fun _ j => (c j : ℝ)
  let C : Matrix V Unit ℝ := Matrix.of fun _ _ => 1
  let Z := fromBlocks 1 B C (C * B + (-2:ℝ) • M)
  have cb (i j) : (C * B) i j = (c j : ℝ) := by
    simp [C,B,Matrix.mul_apply]
  have cs (j) : (c j : ℝ)^2 = 1 := by exact_mod_cast sign j
  have sz (i j) : Z i j ^ 2 = 1 := by
    rcases i with ⟨⟩|i <;> rcases j with ⟨⟩|j
    · simp [Z]
    · exact cs j
    · exact one_pow _
    change (C * B + (-2:ℝ) • M) i j ^ 2 = 1
    rw [Matrix.add_apply,cb,Matrix.smul_apply,smul_eq_mul]
    change ((c j : ℝ) + -2 * (A i j : ℝ))^2 = 1
    rcases values j i with e|e
    · simp [e,cs]
    rw [e,show (c j : ℝ) + -2 * (c j : ℝ) = -(c j : ℝ) by ring,neg_sq,cs]
  have dz : Z.det = (-2:ℝ) ^ Fintype.card V * (A.det : ℝ) := by
    dsimp only [Z]
    rw [det_fromBlocks_one₁₁,add_sub_cancel_left,det_smul,Int.cast_det]
  have b := sign_bound Z sz
  rw [dz,mul_pow,← pow_mul,Nat.mul_comm (Fintype.card V) 2,pow_mul,neg_sq,
      Fintype.card_sum,Fintype.card_unit,Nat.add_comm 1] at b
  have ht : (A.det.natAbs : ℝ)^2 = (A.det : ℝ)^2 := by
    rw [natAbs_cast,sq_abs]
  rw [← ht, ← pow_mul] at b
  unfold Bound
  exact_mod_cast b


/-! ## Integral solutions by a common scaling -/

/-- The real column map of an integer matrix. -/
def columns (M : Matrix V I ℤ) (i : I) (v : V) : ℝ := M v i

/-- Apply the adjugate to a real solution with integral right side one.
A single absolute determinant clears every entry at the same time. -/
theorem cramer_integral {M : Matrix V V ℤ} {x : V → ℝ}
    (hx : ∀ j, 0 ≤ x j) (rhs : (M.map fun z => (z:ℝ)) *ᵥ x = 1) (j : V) :
    ∃ u : ℕ, (u : ℝ) = M.det.natAbs * x j := by
  let A := M.map fun z => (z:ℝ)
  have lin : A.cramer 1 = A.det • x := by
    rw [cramer_eq_adjugate_mulVec,← rhs,mulVec_mulVec]
    change (A.adjugate * A) *ᵥ x = _
    rw [adjugate_mul,smul_mulVec,one_mulVec]
  have hj := congrFun lin j
  let U := M.updateCol j 1
  have cast : (U.det : ℝ) = A.det * x j := by
    rw [Int.cast_det]
    unfold U
    rw [map_updateCol, show (fun z : ℤ => (z:ℝ)) ∘ (1 : V → ℤ) = 1 by ext; simp]
    exact hj
  refine ⟨U.det.natAbs,?_⟩
  rw [natAbs_cast,natAbs_cast,cast,abs_mul,abs_of_nonneg (hx j),Int.cast_det]

omit [DecidableEq V] in
/-- Complete an independent partial list of columns to a square
choice of columns. The same ordering reindexes the coordinates. -/
theorem choose_basis [Fintype I] {A : I → V → ℝ} {s : Set I}
    (all : Submodule.span ℝ (Set.range A) = ⊤) (li : LinearIndepOn ℝ A s) :
    ∃ e : V → I, Function.Injective e ∧ s ⊆ Set.range e ∧ LinearIndependent ℝ (A ∘ e) := by
  classical
  let su := Set.subset_univ s
  let T := li.extend su
  have indep : LinearIndependent ℝ (T.domRestrict A) :=
    (li.linearIndepOn_extend su).linearIndependent_restrict
  have span : ⊤ ≤ Submodule.span ℝ (Set.range (T.domRestrict A)) := by
    rw [Set.range_domRestrict]
    exact le_of_eq ((li.span_image_extend_eq_span_image su).trans
      (by rw [Set.image_univ,all])).symm
  let basis := Module.Basis.mk indep span
  let e : V ≃ T := Fintype.equivOfCardEq
    ((Module.finrank_pi ℝ).symm.trans (Module.finrank_eq_card_basis basis))
  refine ⟨fun v => (e v).val, Subtype.val_injective.comp e.injective, ?_,
    indep.comp e e.injective⟩
  intro i hi
  obtain ⟨v,hv⟩ := e.surjective ⟨i,li.subset_extend su hi⟩
  exact ⟨v,congrArg Subtype.val hv⟩

/-- A nonnegative solution supported on independent columns of a
full-row-rank signed incidence matrix can be implemented in integral
units with at most the determinant bound as multiplicity. -/
theorem integral [Fintype I] {M : Matrix V I ℤ} (sgn : Signed M)
    (span : Submodule.span ℝ (Set.range (columns M)) = ⊤)
    (x : I → ℝ) (hx : ∀ i, 0 ≤ x i)
    (rhs : ∑ i, x i • columns M i = 1)
    (li : LinearIndepOn ℝ (columns M) {i | x i ≠ 0}) :
    ∃ t : ℕ, 0 < t ∧ Bound (Fintype.card V) t ∧
      ∀ i, ∃ u : ℕ, (u : ℝ) = t * x i := by
  classical
  obtain ⟨e,inj,cover,indep⟩ := choose_basis span li
  let N := M.submatrix id e
  let A := N.map fun z => (z:ℝ)
  have signs : Signed N := fun j => sgn (e j)
  have cols : LinearIndependent ℝ A.col := indep
  have unit : IsUnit A.det := (A.isUnit_iff_isUnit_det).mp (linearIndependent_col_iff_isUnit.mp cols)
  have ne : N.det ≠ 0 := by
    intro hn
    have hz : (N.det : ℝ) = A.det := Int.cast_det _
    rw [hn,Int.cast_zero] at hz
    exact unit.ne_zero hz.symm
  have off (i) (hi : i ∉ Set.range e) : x i = 0 := by
    by_contra nn
    exact hi (cover nn)
  have sol : A *ᵥ (x ∘ e) = 1 := by
    apply Eq.trans _ rhs
    ext v
    change (∑ j, A v j * x (e j)) = _
    rw [Finset.sum_apply]
    apply Fintype.sum_of_injective e inj
    · intro i hi
      rw [off i hi,zero_smul]
      rfl
    · intro j
      exact mul_comm _ _
  refine ⟨N.det.natAbs,Int.natAbs_pos.mpr ne,signed_bound signs,?_⟩
  intro i
  by_cases h : i ∈ Set.range e
  · obtain ⟨v,rfl⟩ := h
    exact cramer_integral (M := N) (x:=x ∘ e) (fun j => hx (e j)) sol v
  exact ⟨0,by rw [off i h,mul_zero,Nat.cast_zero]⟩

end Theory.ColorDeterminant
