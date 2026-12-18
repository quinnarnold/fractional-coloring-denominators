module
public import Theory.ColorExtrema
public import Theory.ColorLimit
import Mathlib.Tactic.NormNum

/-!
# Fractional coloring, Theorems 1 and 2

The case `Quantity.denominator` ranges over all graphs of the given order.
The case `Quantity.multiplicity` takes the least optimal multiplicity only
for graphs of fractional chromatic number three. The second theorem displays
the graph conditions without the construction parameters.
-/

public section
namespace Theory.ColorPaper
open ColorExtrema ColorLP ColorValue GraphEdge Filter Topology

/-- Both maxima are attained. The deficit from n log₂(n)/2 is between
n/2 and Cn/2, with the sharper determinant estimate also recorded. -/
theorem theorem1 :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ i : Quantity,
      IsGreatest (possible i n) (maximum i n) ∧
      n * bits n / 2 - C * (n:ℝ) / 2 ≤ bits (maximum i n) ∧
      bits (maximum i n) ≤ n * bits n / 2 - (n:ℝ) / 2 ∧
      bits (maximum i n) ≤ n * bits n / 2 - n + (bits (n+1) + 1/Real.log 2)/2 :=
  ColorExtrema.corollary

/-- The same pairs satisfy the finite gap estimate and the limit.
Here a/b is the reduced fractional chromatic number after insertion,
and p n is the increase multiplied by the least optimal multiplicity q. -/
theorem theorem2 {ε : ℝ} (he : 0 < ε) :
    ∃ (C : ℕ) (p : ℕ → ℝ), Tendsto p atTop (𝓝 (1/3)) ∧
      ∀ᶠ n in atTop, ∃ (V : Type) (_ : Fintype V) (H : SimpleGraph V)
        (u v : V) (q a b : ℕ),
        Fintype.card V = n ∧ (∀ x y, Relation.ReflTransGen H.Adj x y) ∧
        u ≠ v ∧ ¬ H.Adj u v ∧ 1 < q ∧ (n:ℝ)^((n:ℝ)/2) ≤ (2:ℝ)^(C*n)*q ∧
        Minimum H.Adj 3 1 ∧
        (∀ t, 0 < t → ((∃ F, Colouring H.Adj (3*t) t F) ↔ q ∣ t)) ∧
        (∀ t F, Colouring H.Adj (3*t) t F → (F u ∩ F v).card * q = t) ∧
        Chromatic H.Adj 4 ∧ Chromatic (AddEdge H.Adj u v) 4 ∧
        (∃ S : Finset V, (S.card:ℝ) ≤ (n:ℝ)^ε ∧
          ∀ x y, AddEdge H.Adj u v x y → x ∈ S ∨ y ∈ S) ∧
        Minimum (AddEdge H.Adj u v) a b ∧ a.Coprime b ∧
        3 < (a:ℝ)/b ∧ (a:ℝ)/b ≤ 3 + 4/(9*(q:ℝ)) ∧
        p n = (q:ℝ)*((a:ℝ)/b-3) ∧ (q:ℝ) ≤ b * p n := by
  obtain ⟨C,p,hp,pairs⟩ := ColorLimit.theorem_one he
  refine ⟨C,p,hp,?_⟩
  filter_upwards [pairs,hp.eventually_lt_const (show (1:ℝ)/3 < 4/9 by norm_num)]
    with n pair small
  obtain ⟨V,f,G,u,v,k,q,a,b,card,R,⟨S,hS,cover⟩,cap,big,I,eq,den⟩ := pair
  let H : SimpleGraph V := ⟨G,⟨fun _ _ => R.symmetric⟩,⟨R.loopless⟩⟩
  refine ⟨V,f,H,u,v,q,a,b,card,R.connected,R.ne,R.nonedge,R.large,big,
    R.old_value,fun t _ => R.spectrum t,fun _ _ => R.overlap,R.old_chromatic,
    R.new_chromatic,⟨S,(Nat.cast_le.mpr hS).trans cap,cover⟩,
    I.value,I.reduced,I.gap.1,?_,eq,den⟩
  have pos : 0 < (q:ℝ) := Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one R.large)
  rw [eq,mul_comm] at small
  rw [add_comm,← sub_le_iff_le_add,div_mul_eq_div_div]
  exact (le_div_iff₀ pos).mpr small.le

end Theory.ColorPaper
end
