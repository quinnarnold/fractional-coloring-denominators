module
public import Theory.ColorBinary
public import Theory.ColorAxis
import Mathlib.Tactic.Ring

/-!
# Decoding the count of passing tests

The product partition of each directed path is independent of the
coloring. Its axis counts depend on one cell coordinate each. Name
the bit predicates of these one-coordinate tables, then apply the
binary multiplication and addition certificates. The outside sums
are list sums, so repeated rectangles retain their multiplicities.

The score certificate uses only the cell labels and axis parts.
It requires no marginal counts or size comparisons.
Its additional cost depends on the number of keys and grids, the axis
count and the bit width. There is no charge per test or per color.
-/

@[expose] public section
noncomputable section
namespace Theory.ColorScores

open Finset Theory.ColorData Theory.ColorAxis Theory.ColorBinary
  Theory.ColorInverse Theory.ColorFamilies Theory.ColorOrder Theory.ColorPerturb

variable {α : Type} [DecidableEq α] [Fintype α]
variable {β : Type} [DecidableEq β] {ι : Type} {r : ℕ}

def groupCost (r b : ℕ) : ℕ :=
  2^(r+1) * (r * (4*b + 416*b^2) + 399*b)

def keyCount (gs : List (Frame r)) : ℕ :=
  (gs.map fun g => g.plan.keys.length).sum

/-- Four vertices per input bit name, 416 b² per multiplication,
399 b per addition. Each group needs at most 2^(r+1) products.
The list folds include their initial additions to zero. -/
def Cost (r : ℕ) (gs : List (Frame r)) (b : ℕ) : ℕ :=
  gs.length * (399*b) + keyCount gs * (groupCost r b + 399*b)

/-- The table argument is just one mask. The other coordinates in
the tuple below play no role in the local hits on axis j. -/
def table (R : ι → Box r Mask) (k : ι) (j : Fin r) (z : Mask) : ℕ :=
  Nat.card (LocalHits R (Plan.passes (fun _ => z)) k j)

def axis {γ : Type} (R : ι → Box r Mask) (u : γ → Tuple r)
    (k : ι) (j : Fin r) (x : γ) : ℕ := table R k j (u x j)

theorem axis_hits {γ : Type} (R : ι → Box r Mask) (u : γ → Tuple r)
    (k : ι) (j : Fin r) (x : γ) :
    axis R u k j x = Nat.card (LocalHits R (Plan.passes (u x)) k j) := rfl

theorem table_bits (g : Frame r) (b : ℕ) (u : α → Tuple r)
    (R : ι → Box r Mask) (k : ι) (j : Fin r) :
    LogicCert (4*b) (fun D B f => ∀ v, Labels g u D B f v →
      ReadsBits b B f (axis R u k j) (axis R v k j)) := by
  let p (l : ℕ) (z : Mask) := (table R k j z).testBit l = true
  let _ : ∀ l, DecidablePred (p l) := fun _ _ => inferInstanceAs (Decidable (_ = true))
  have h := LogicCert.all (range b)
    (p := fun l D B f => ∀ v, Labels g u D B f v →
      f (univ.filter fun a => p l (u a j)) = B.filter fun x => p l (v x j))
    (fun l _ => ColorAxis.lookup g u j (p l))
  rw [card_range,mul_comm b] at h
  apply h.imp
  intro D B f _ gates v hv l hl
  exact gates l (mem_range.mpr hl) v hv

theorem product_bits [Fintype ι] (g : Frame r) (b : ℕ) (u : α → Tuple r)
    (R : ι → Box r Mask) :
    LogicCert (Fintype.card ι * (r * (4*b + 416*b^2) + 399*b))
      (fun D B f => ∀ v, Labels g u D B f v →
        ReadsBits b B f (fun a => ∑ k, ∏ j, axis R u k j a)
          (fun x => ∑ k, ∏ j, axis R v k j x)) := by
  let p : ι → Fin r → Goal α := fun k j D B f => ∀ v, Labels g u D B f v →
    ReadsBits b B f (axis R u k j) (axis R v k j)
  have lookup := LogicCert.all (univ : Finset ι)
    (p := fun k D B f => ∀ j ∈ univ, p k j D B f)
    (fun k _ => LogicCert.all univ (p := p k) (fun j _ => table_bits g b u R k j))
  have gates := sum_products b (axis R u)
  rw [card_univ,card_univ,Fintype.card_fin] at lookup
  rw [Fintype.card_fin] at gates
  have budget : Fintype.card ι * (r*(4*b)) +
      Fintype.card ι * (r*(416*b^2)+399*b) ≤
      Fintype.card ι * (r * (4*b + 416*b^2) + 399*b) := by
    apply le_of_eq
    ring
  apply ((lookup.and gates).mono budget).imp
  intro D B f _ h v hv
  exact h.2 (axis R v) fun k j => h.1 k (mem_univ _) j (mem_univ _) v hv

abbrev Index (g : Frame r) := Key (8*g.L) g.tail g.L r

def groupTests (g : Frame r) (i : Index g) (B : Finset β) (u : β → Tuple r) :=
  (pairs (g.plan.path i)).map fun z => rectangle B u z.1 z.2

theorem group_bits (g : Frame r) (b : ℕ) (u : α → Tuple r) (i : Index g) :
    LogicCert (groupCost r b) (fun D B f => ∀ v, Labels g u D B f v →
      ReadsBits b B f (score (groupTests g i univ u)) (score (groupTests g i B v))) := by
  obtain ⟨I,fi,R,hc,_,eq⟩ := g.score_products i
  let _ := fi
  have size : Fintype.card I ≤ 2^(r+1) := by omega
  apply ((product_bits g b u R).mono (Nat.mul_le_mul_right _ size)).imp
  intro D B f _ h v hv
  exact (h v hv).congr (fun a => (eq univ u a (mem_univ _)).1.symm)
    (fun x hx => (eq B v x hx).1.symm)

/-! ## Combining all groups and all grids -/

theorem score_flatMap (s : List ι) (test : ι → List (Finset β)) (x : β) :
    score (s.flatMap test) x = (s.map fun i => score (test i) x).sum := by
  induction s with
  | nil => simp [score]
  | cons i s ih =>
    simp only [score,List.flatMap_cons,List.map_append,List.sum_append,
      List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]

def frameTests (g : Frame r) (B : Finset β) (u : β → Tuple r) :=
  g.tests.map fun z => rectangle B u z.1 z.2

theorem score_frame (g : Frame r) (B : Finset β) (u : β → Tuple r) (x : β) :
    score (frameTests g B u) x =
      (g.plan.keys.map fun i => score (groupTests g i B u) x).sum := by
  rw [frameTests,Frame.tests,List.map_flatMap,score_flatMap]
  rfl

theorem frame_bits (g : Frame r) (b : ℕ) (u : α → Tuple r) :
    LogicCert (g.plan.keys.length * (groupCost r b + 399*b))
      (fun D B f => ∀ v, Labels g u D B f v →
        ReadsBits b B f (score (frameTests g univ u)) (score (frameTests g B v))) := by
  have groups := list_all g.plan.keys (Function.const _ (groupCost r b))
    (fun i D B f => ∀ v, Labels g u D B f v →
      ReadsBits b B f (score (groupTests g i univ u)) (score (groupTests g i B v)))
    (fun i _ => group_bits g b u i)
  rw [List.map_const,List.sum_replicate,nsmul_eq_mul,Nat.cast_id] at groups
  have adders := list_sum b g.plan.keys (fun i => score (groupTests g i univ u))
  rw [mul_add]
  apply (groups.and adders).imp
  intro D B f _ h v hv
  have bits := h.2 (fun i => score (groupTests g i B v)) fun i hi => h.1 i hi v hv
  exact bits.congr (fun a => (score_frame g univ u a).symm)
    (fun x _ => (score_frame g B v x).symm)

theorem score_batch (gs : List (Frame r)) (B : Finset β)
    (U : Frame r → β → Tuple r) (x : β) :
    score (batch gs B U) x = (gs.map fun g => score (frameTests g B (U g)) x).sum :=
  score_flatMap gs (fun g => frameTests g B (U g)) x

theorem batch_bits (gs : List (Frame r)) (b : ℕ) (U : Frame r → α → Tuple r) :
    LogicCert (Cost r gs b) (fun D B f => ∀ V : Frame r → ℕ → Tuple r,
      (∀ g ∈ gs, Labels g (U g) D B f (V g)) →
      ReadsBits b B f (score (batch gs univ U)) (score (batch gs B V))) := by
  have frames := list_all gs (fun g => g.plan.keys.length * (groupCost r b + 399*b))
    (fun g D B f => ∀ v, Labels g (U g) D B f v →
      ReadsBits b B f (score (frameTests g univ (U g))) (score (frameTests g B v)))
    (fun g _ => frame_bits g b (U g))
  rw [List.sum_map_mul_right gs (fun g => g.plan.keys.length)] at frames
  have adders := list_sum b gs (fun g => score (frameTests g univ (U g)))
  apply (adders.and frames).imp
  intro D B f _ h V hv
  have bits := h.1 (fun g => score (frameTests g B (V g)))
    (fun g hg => h.2 g hg (V g) (hv g hg))
  exact bits.congr (fun a => (score_batch gs univ U a).symm)
    (fun x _ => (score_batch gs B V x).symm)

/-- One source dictionary works for every matching decoding on every
target palette, for arbitrary bit width including zero. -/
theorem scores (gs : List (Frame r)) (b : ℕ) (U : Frame r → α → Tuple r) :
    LogicCert (Cost r gs b) (fun D B f => ∀ V : Frame r → ℕ → Tuple r,
      (∀ g ∈ gs, Labels g (U g) D B f (V g)) →
      ∀ j < b, f (signal univ (batch gs univ U) j) = signal B (batch gs B V) j) :=
  batch_bits gs b U

/-- Optionally include the output signals themselves among the names. -/
theorem named_scores (gs : List (Frame r)) (b : ℕ) (U : Frame r → α → Tuple r) :
    LogicCert (4*b + Cost r gs b) (fun D B f =>
      (∀ j < b, signal univ (batch gs univ U) j ∈ D.names) ∧
      ∀ V : Frame r → ℕ → Tuple r,
        (∀ g ∈ gs, Labels g (U g) D B f (V g)) →
        ∀ j < b, f (signal univ (batch gs univ U) j) = signal B (batch gs B V) j) :=
  (name_bits b (score (batch gs univ U))).and (scores gs b U)

end Theory.ColorScores
end
