module
public import Theory.ColorJoins
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The stability program for a compiled color table

The extra certificate uses the existing test vertices. It adds names
and split incidences for the thresholds, axes, binary counter and joins.
All comparisons are made on a single source. Its decoded labels extend
to the whole weighted palette before applying the counter identity.

* price gives the finite price bound at any chain of the stated length
  that starts at the designated signal and ends empty.
* initial gives the error at the start of the chain independently of
  whether a chain has been attached.
-/

@[expose] public section
noncomputable section
namespace Theory.ColorProgram

open Finset ColorData ColorInverse ColorBuild ColorLayout ColorLamp ColorDecoded
  ColorControls ColorControls.Indexed ColorStability

variable {α β W : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {r H n D₀ : ℕ} {gs : List (Frame r)} {hr : 0 < r} {A : ℤ}
  {D : Book α} {hD : D.Good} {χ : Coloring W β ℚ} {b : Triangle χ}
  {M : Layout (Grid gs) r n} {V : Frame r → β → Tuple r}

/-- The first summand pays for the axis partitions. The second pays
for one positive threshold per arity. The third pays for the count
bits and the fourth for their average and its prescribed target. -/
def coreCost (r H : ℕ) (gs : List (Frame r)) :=
  let l := bits gs
  gs.length*(r*(2^H*13)) + r*(34*r+4) + ColorScores.Cost r gs l +
    (47*l+(34*(l+r)+4))

/-- Only thresholds for positive support sizes are needed. -/
theorem levels (S : Source α hr gs A) :
    Cert (r*(34*r+4)) (fun D _ _ =>
      ∀ {W β : Type} [Fintype β] [DecidableEq β] {χ : Coloring W β ℚ}
        {b : Triangle χ} {hD : D.Good} (e : Lamp hD b),
      ∀ j, 1 ≤ j → j ≤ r → (e.s (S.L j)).Prescribed j (1/2^j)) := by
  have all := ColorSignals.indexed r (n := 34*r+4)
    (p := fun j D _ _ => ∀ {W β : Type} [Fintype β] [DecidableEq β]
      {χ : Coloring W β ℚ} {b : Triangle χ} {hD : D.Good} (e : Lamp hD b),
      (e.s (S.L (j+1))).Prescribed (j+1) (1/2^(j+1)))
    (fun j hj => ((ColorGates.unit (Nat.succ_pos j) (S.levels (j+1) hj)).mono
      (show 34*(j+1)+4 ≤ 34*r+4 by omega)).imp (fun _ _ _ _ h => h.2))
  rw [Nat.mul_comm] at all
  apply all.imp
  intro D _ _ _ h W β _ _ χ b hD e j pos hj
  cases j with
  | zero => omega
  | succ j => exact h j hj e

section Core

variable {S : Source α hr gs A} {e : Lamp hD b}

def labels (gs : List (Frame r)) (V : Frame r → β → Tuple r) (d : Grid gs) := V d.val

/-- The weighted gates shared by all the rows. All assertions
use the same assignment V, including the arbitrary fallback colors. -/
structure Core (S : Source α hr gs A) (e : Lamp hD b) (M : Layout (Grid gs) r n)
    (V : Frame r → β → Tuple r) : Prop where
  decoded : Decoded e gs S.U V
  pairs : PairsTested M e.C (labels gs V)
  steps : ∀ i ∈ M.T, e.C.Tested r (M.events b (labels gs V) i)
  counter : Nonempty (e.C.Counter M.T (M.events b (labels gs V)) r (bits gs))

theorem core (S : Source α hr gs A) (high : ∀ d ∈ gs, d.height ≤ H) :
    Cert (coreCost r H gs) (fun D _ _ => S.tests ⊆ D.tests →
      ∀ {W β : Type} [Fintype β] [DecidableEq β] {χ : Coloring W β ℚ}
        {b : Triangle χ} {hD : D.Good} (e : Lamp hD b)
        {n : ℕ} {M : Layout (Grid gs) r n}, Identifies M → ∃ V, Core S e M V) := by
  have choices := (choice_cert S.tab high).and (levels S)
  have scores := scores_cert gs (bits gs) S.U
  have gates := ColorGates.circuit hr (by rw [batch_length]; exact space gs)
    S.tab.fixed.1 S.ctr
  apply ((choices.and scores).and gates).imp
  intro D _ _ _ all incl W β _ _ χ b hD e n M h
  obtain ⟨⟨⟨choose,unit⟩,read⟩,calcBits⟩ := all
  obtain ⟨V,dec⟩ := choose e
  obtain ⟨start,step,target⟩ := calcBits e
  refine ⟨V,dec,?_,?_,?_⟩
  · intro d X fit hn miss
    exact dec.pair incl (unit e) d.property X ((h.fits d X).mp fit) hn
      (fun hx => miss ((h.retained d X).mpr hx))
  · intro i hi
    exact dec.step incl (unit e) hr (M.g i).property _ _
      ((M.g i).val.in_tests.mp (h.test i hi))
  · refine ⟨{
      bits := Controls.scoreBits b M.T (M.events b (labels gs V))
      wire := fun j => e.s (signal univ (batch gs univ S.U) j)
      acc := fun j => e.s (S.acc j)
      sub := fun _ _ => filter_subset _ _
      binary := Controls.score_identity h.fit
      read := ?_
      start := start
      step := step
      target := ?_ }⟩
    · intro j hj
      rw [show labels gs V = (fun d => V d.val) from rfl,h.score_bits]
      exact read dec j hj
    · rw [batch_length] at target
      rw [h.count]
      exact target

variable [DecidableEq (Grid gs)]

/-- Discarded terms and the interior comparison force the actual
unscaled residual recorded by the stability program. -/
theorem Core.within (c : Core S e M V) {i : ℕ} (hi : i ∈ M.T) :
    Moments.Interior e.C r (M.events b (labels gs V) i)
      (residual M.matrix (M.coordinates b (labels gs V)) i) :=
  ⟨c.steps i hi,_,_,_,_,rfl,c.pairs.projection hi,congrArg abs (M.identify _ _ hi)⟩

end Core

/-! ## The program on one weighted palette -/

/-- A decoded palette gives an actual program and the signed endpoint
computations. None of these requires the final chain. -/
structure Run (S : Source α hr gs A) (e : Lamp hD b)
    (M : Layout (Grid gs) r n) [DecidableEq (Grid gs)]
    (V : Frame r → β → Tuple r) (D₀ : ℕ) : Prop where
  program : Nonempty (Program e.C r (bits gs) n
    (ColorPadding.mass r (gs.map Frame.height)) D₀ M.matrix (M.coordinates b (labels gs V)))
  first : Moments.Initial e.C r (e.s (S.P 0))
    ((A.sign : ℚ) * M.coordinates b (labels gs V) 0)
  last : Moments.Terminal e.C r (M.coordinates b (labels gs V) n)

section Run

variable [DecidableEq (Grid gs)] {S : Source α hr gs A} {e : Lamp hD b}

theorem Core.run (c : Core S e M V) (h : Identifies M)
    (budget : e.C.Budget D₀) (len : bits gs ≤ D₀)
    (between : ∀ i < n, i ∉ M.T → Moments.Boundary e.C r
      (residual M.matrix (M.coordinates b (labels gs V)) i))
    (first : Moments.Initial e.C r (e.s (S.P 0))
      ((A.sign : ℚ) * M.coordinates b (labels gs V) 0))
    (last : Moments.Terminal e.C r (M.coordinates b (labels gs V) n)) :
    Run S e M V D₀ := by
  obtain ⟨ctr⟩ := c.counter
  refine ⟨⟨{
    axes := M.positive
    size := le_trans (Nat.succ_le_succ (Nat.zero_le _)) h.size
    count := (Nat.le_succ _).trans h.size
    budget := budget
    length := len
    T := M.T
    events := M.events b (labels gs V)
    rows := M.rows
    minimal := h.minimal
    counter := ctr
    within := fun _ hi => c.within hi
    between := between }⟩,first,last⟩

/-- The union is charged to the control budget, independently of the
number of tests incident to its signals. -/
theorem Run.exceptional (run : Run S e M V D₀) :
    χ.mass e.C.Ω ≤ 2 * (D₀:ℚ) * χ.δ := by
  obtain ⟨p⟩ := run.program
  simpa only [Coloring.budget,mul_assoc] using p.budget.exceptional

/-- The absolute residual estimate uses the unscaled layout matrix. -/
theorem Run.residuals (run : Run S e M V D₀) :
    (∑ i ∈ range n, |residual M.matrix (M.coordinates b (labels gs V)) i|) ≤
      rowFactor r * ColorPadding.mass r (gs.map Frame.height) * D₀ * χ.δ := by
  obtain ⟨p⟩ := run.program
  simpa only [Coloring.budget,mul_assoc] using p.residuals

/-- The signed estimate survives before any identification of the
terminal child of a halving chain. -/
theorem Run.initial (run : Run S e M V D₀) (h : Identifies M)
    (conn : Connected r gs 1 A) :
    |(2:ℚ)^r * ((e.s (S.P 0)).size - 2^depth gs / (q gs A:ℚ))| ≤
      priceLoss r (ColorPadding.mass r (gs.map Frame.height)) D₀ * χ.δ := by
  obtain ⟨p⟩ := run.program
  have rows := p.residuals
  have start := run.first.error p.budget p.axes
  have finish := run.last.error p.budget p.axes
  rw [Coloring.budget,← mul_assoc] at rows start finish
  obtain ⟨one,exactRows,hs,hq⟩ := h.parameters conn
  let c := M.coordinates b (labels gs V)
  have start' : |(2:ℚ)^r * (e.s (S.P 0)).size - A.sign * ratio h.a c 0| ≤
      Moments.firstLoss r * D₀ * χ.δ := by
    rw [ratio,one,div_one]
    exact start
  have growth := M.doubling one exactRows
  have lead : ∀ i < n, 5/8 ≤ |M.matrix i i| :=
    fun i hi => le_trans (by norm_num) (M.leading i hi)
  have pivot := pivot_from_preceding growth (by norm_num) M.small lead exactRows
  rw [show (5/8 : ℚ) - 1/8 = 1/2 by norm_num] at pivot
  have v := factor_four growth M.small pivot exactRows c
  have a := initial_error (M.nonzero one exactRows) hs hq c (e.s (S.P 0)).size
  have t := div_le_self (abs_nonneg (c n - 1/4)) (growth.lower n le_rfl)
  unfold priceLoss
  linarith only [a,v,t,rows,start',finish]

/-- The supplied chain may be built separately from the source
dictionary. Only its first signal and its length are fixed here. -/
theorem Run.price (run : Run S e M V D₀) (h : Identifies M)
    (conn : Connected r gs 1 A) (P : ℕ → Signal b)
    (root : P 0 = e.s (S.P 0)) (halves : ∀ j < depth gs, (P j).Half (P (j+1)))
    (empty : (P (depth gs)).Empty) :
    1 / ColorStability.cost r (depth gs)
      (priceLoss r (ColorPadding.mass r (gs.map Frame.height)) D₀) ≤ (q gs A:ℚ) * χ.δ := by
  obtain ⟨p⟩ := run.program
  obtain ⟨one,rows,hs,hq⟩ := h.parameters conn
  have first := run.first
  rw [← root] at first
  exact (p.price P one (M.doubling one rows) M.small M.leading rows
    first run.last hs hq halves empty).2

end Run

/-! ## One certificate for both endpoint estimates -/

/-- Total extra cost, measured in graph vertices. No term is charged
per interior test. -/
def cost (r H : ℕ) (gs : List (Frame r)) :=
  coreCost r H gs + ColorJoins.cost r gs

theorem cost_eq (r H : ℕ) (gs : List (Frame r)) :
    cost r H gs =
      gs.length*(r*(2^H*13)) + r*(34*r+4) +
      (gs.length*(399*bits gs) + ColorScores.keyCount gs *
        (ColorScores.groupCost r (bits gs) + 399*bits gs)) +
      (47*bits gs+(34*(bits gs+r)+4)) +
      ((ColorScores.keyCount gs + gs.length)*(76*r+46) + (110*r+89)) := rfl

/-- The gates determine a program for any realization of the layout,
with the same labels for all control budgets. -/
theorem program (S : Source α hr gs A) (high : ∀ d ∈ gs, d.height ≤ H) :
    Cert (cost r H gs) (fun D _ _ => S.tests ⊆ D.tests →
      ∀ {W β : Type} [Fintype β] [DecidableEq β] {χ : Coloring W β ℚ}
        {b : Triangle χ} {hD : D.Good} (e : Lamp hD b)
        {n : ℕ} {M : Layout (Grid gs) r n} [DecidableEq (Grid gs)], Identifies M →
      ∃ V, ∀ D₀, 1 ≤ D₀ → e.C.count ≤ D₀ → bits gs ≤ D₀ → Run S e M V D₀) := by
  apply ((core S high).and (ColorJoins.program S)).imp
  intro D _ _ _ data incl W β _ _ χ b hD e n M _ layout
  obtain ⟨V,c⟩ := data.1 incl e layout
  have endpoints := data.2 e V c.decoded layout c.pairs
  exact ⟨V,fun _ pos budget len =>
    c.run layout ⟨budget,pos⟩ len endpoints.between endpoints.first endpoints.last⟩

/-- One set of dictionary entries suffices for the initial estimate
and for the price at every halving chain attached to this signal. -/
theorem estimates (S : Source α hr gs A) (conn : Connected r gs 1 A)
    (axes : 2 ≤ r) (high : ∀ d ∈ gs, d.height ≤ H) :
    Cert (cost r H gs) (fun D _ _ => D.tests = S.tests →
      ∀ {W β : Type} [Fintype β] [DecidableEq β] {χ : Coloring W β ℚ}
        {b : Triangle χ} {hD : D.Good} (e : Lamp hD b) (D₀ : ℕ),
      1 ≤ D₀ → e.C.count ≤ D₀ → bits gs ≤ D₀ →
      |(2:ℚ)^r * ((e.s (S.P 0)).size - 2^depth gs / (q gs A:ℚ))| ≤
        priceLoss r (ColorPadding.mass r (gs.map Frame.height)) D₀ * χ.δ ∧
      ∀ P : ℕ → Signal b, P 0 = e.s (S.P 0) →
        (∀ j < depth gs, (P j).Half (P (j+1))) → (P (depth gs)).Empty →
        1 / ColorStability.cost r (depth gs)
          (priceLoss r (ColorPadding.mass r (gs.map Frame.height)) D₀) ≤ (q gs A:ℚ) * χ.δ) := by
  classical
  obtain ⟨n,M,h⟩ := ColorLayout.build conn axes
  apply (program S high).imp
  intro D _ _ _ get eq W β _ _ χ b hD e D₀ pos budget len
  obtain ⟨V,run⟩ := get eq.symm.subset e h
  have c := run D₀ pos budget len
  exact ⟨c.initial h conn,c.price h conn⟩

/-- Initial error bound for a weighted palette, with no chain assumptions. -/
theorem initial (S : Source α hr gs A) (conn : Connected r gs 1 A)
    (axes : 2 ≤ r) (high : ∀ d ∈ gs, d.height ≤ H) :
    Cert (cost r H gs) (fun D _ _ => D.tests = S.tests →
      ∀ {W β : Type} [Fintype β] [DecidableEq β] {χ : Coloring W β ℚ}
        {b : Triangle χ} {hD : D.Good} (e : Lamp hD b) (D₀ : ℕ),
      1 ≤ D₀ → e.C.count ≤ D₀ → bits gs ≤ D₀ →
      |(2:ℚ)^r * ((e.s (S.P 0)).size - 2^depth gs / (q gs A:ℚ))| ≤
        priceLoss r (ColorPadding.mass r (gs.map Frame.height)) D₀ * χ.δ) := by
  apply (estimates S conn axes high).imp
  intro D _ _ _ get eq W β _ _ χ b hD e D₀ pos budget len
  exact (get eq e D₀ pos budget len).1

/-- The lower bound after insertion, for every admissible budget and
every chain with the specified root and an empty final signal. -/
theorem price (S : Source α hr gs A) (conn : Connected r gs 1 A)
    (axes : 2 ≤ r) (high : ∀ d ∈ gs, d.height ≤ H) :
    Cert (cost r H gs) (fun D _ _ => D.tests = S.tests →
      ∀ {W β : Type} [Fintype β] [DecidableEq β] {χ : Coloring W β ℚ}
        {b : Triangle χ} {hD : D.Good} (e : Lamp hD b) (D₀ : ℕ),
      1 ≤ D₀ → e.C.count ≤ D₀ → bits gs ≤ D₀ →
      ∀ P : ℕ → Signal b, P 0 = e.s (S.P 0) →
        (∀ j < depth gs, (P j).Half (P (j+1))) → (P (depth gs)).Empty →
        1 / ColorStability.cost r (depth gs)
          (priceLoss r (ColorPadding.mass r (gs.map Frame.height)) D₀) ≤ (q gs A:ℚ) * χ.δ) := by
  apply (estimates S conn axes high).imp
  intro D _ _ _ get eq W β _ _ χ b hD e D₀ pos budget len
  exact (get eq e D₀ pos budget len).2

end Theory.ColorProgram
end
