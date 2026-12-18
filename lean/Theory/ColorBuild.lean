module
public import Theory.ColorTests
public import Theory.ColorEnds
public import Theory.ColorScores
public import Theory.ColorValue
import Mathlib.Tactic.Ring

/-!
# Compiling a color table into a graph

Use the allocation on one palette at the claimed least multiplicity
as a source of subsets. Every dictionary test costs a single vertex.
Only the names and the disjoint unions used by the computations have
to be counted in addition. Extra true comparisons, names and splits
are allowed. This permits certificates for the stability proof without
repeating any tests.
-/

@[expose] public section
noncomputable section
namespace Theory.ColorBuild

open Finset Theory.ColorData Theory.ColorAxis Theory.ColorInverse
  Theory.ColorFamilies Theory.ColorOrder Theory.ColorPerturb

variable {α : Type} [Fintype α] [DecidableEq α]
  {r H n : ℕ} {hr : 0 < r} {gs : List (Frame r)} {A : ℤ}

structure Source (α : Type) [Fintype α] [DecidableEq α] (hr : 0 < r)
    (gs : List (Frame r)) (A : ℤ) where
  U : Frame r → α → Tuple r
  tab : Table hr gs A 1 univ U
  start : Frame r
  head : gs.head? = some start
  P : ℕ → Finset α
  excess : Excess (signed univ (U start) start.first ⟨0,hr⟩ A.sign)
    (univ : Finset α).card r (depth gs) 1 P
  L : ℕ → Finset α
  levels : ∀ j ≤ r, 2^j * (L j).card = (univ : Finset α).card
  acc : ℕ → Finset α
  ctr : Circuit univ (batch gs univ U) (bits gs) r acc

abbrev Ground (gs : List (Frame r)) (A : ℤ) :=
  Palette (1 * blocks A (topWidth gs)) (bits gs)

theorem source (axes : 2 ≤ r) (conn : Connected r gs 1 A) (hn : A ≠ 0) :
    Nonempty (Source (Ground gs A) ((by decide : 0 < 2).trans_le axes) gs A) := by
  obtain ⟨U,tab,_⟩ := conn.realize axes hn 1
  let g := gs.head conn.nonempty
  have hg : gs.head? = some g := List.head?_eq_some_head conn.nonempty
  obtain ⟨P,hP⟩ := tab.edge g hg
  obtain ⟨L,le,_⟩ := ColorSignals.fixed_thresholds tab.fixed
  obtain ⟨v,hv⟩ := tab.interior.2
  exact ⟨⟨U,tab,g,hg,P,hP,L,le,v,hv⟩⟩

def cost (r H : ℕ) (gs : List (Frame r)) :=
  let b := bits gs
  (r+1)*(34*r+4) + gs.length*(r*(2^H*13)) +
    (34*(b+r)+34*(r+2)) + ColorEnds.cost r gs + ColorScores.Cost r gs b +
    (47*b+34*(b+r)) + 21*r + (13+34*r+13*depth gs)

namespace Source

variable (S : Source α hr gs A)

def tests := ColorTests.tests gs S.U S.L

structure Decodes (D : Book α) (B : Finset ℕ) (f : Finset α → Finset ℕ) : Prop where
  levels : ∀ j ≤ r, S.L j ∈ D.names
  labels : ∃ V : Frame r → ℕ → Tuple r, ∀ d ∈ gs, Match d (S.U d) D B f (V d)
  named : ∀ j ≤ depth gs, S.P j ∈ D.names
  halves : ∀ j < depth gs, Half (f (S.P j)) (f (S.P (j+1)))
  table : S.tests ⊆ D.tests → ∃ V : Frame r → ℕ → Tuple r,
    Table hr gs A (f (S.P (depth gs))).card B V

theorem exact_cert (high : ∀ g ∈ gs, g.height ≤ H) :
    Cert (cost r H gs) S.Decodes := by
  have threshold := ColorSignals.indexed (r+1)
    (p := fun j D B f => S.L j ∈ D.names ∧ 2^j * (f (S.L j)).card = B.card)
    (n := 34*r+4) (fun j hj => (ColorSignals.threshold (S.levels j (by omega))).mono (by omega))
  rw [Nat.mul_comm] at threshold
  have a := (threshold.and (grids S.tab high)).and (ColorSignals.fixed S.tab.fixed)
  have b := ((a.and (ColorEnds.transfer S.tab)).and
    (ColorScores.scores gs (bits gs) S.U).cert).and (ColorSignals.circuit S.ctr)
  have c := ColorEnds.adjusted S.start (S.U S.start) S.start.first ⟨0,hr⟩ A.sign
  apply ((b.and c.cert).and (ColorSignals.excess_named S.excess)).imp
  intro D B f rd hh
  obtain ⟨⟨⟨⟨⟨⟨⟨lv,⟨V,hV⟩⟩,fix⟩,ends⟩,sc⟩,ct⟩,ad⟩,_,named,ex⟩ := hh
  refine ⟨fun j hj => (lv j (by omega)).1,⟨V,hV⟩,named,ex.next,fun htests => ?_⟩
  obtain ⟨om,st⟩ := ColorTests.transfer htests rd (fun j hj => (lv j (by omega)).2) hV
  obtain ⟨bd,cr,tm⟩ := ends V hV
  refine ⟨V,fix,fun g hg => (hV g hg).cells,fun g hg => (hV g hg).marginal,om,
    ⟨st,ct _ (by rw [batch_length,batch_length]) (sc V fun g hg => (hV g hg).toLabels)⟩,
    bd,cr,tm,?_⟩
  intro d hd
  have eq : d = S.start := Option.some.inj (hd.symm.trans S.head)
  subst d
  rw [ad _ (hV _ (List.mem_of_mem_head? S.head)).toLabels] at ex
  exact ⟨_,ex⟩

/-- Presenting the data once leaves room for any additional
certificates with true incidences on the same source palette. -/
theorem install (high : ∀ g ∈ gs, g.height ≤ H) {Q : Goal α} (extra : Cert n Q) :
    ∃ D : Book α, D.Good ∧ D.tests = S.tests ∧
      3 + 4 * D.names.card + D.splits.card ≤ cost r H gs + n + 12 ∧
      ∀ B f, Reads D B f → S.Decodes D B f ∧ Q D B f := by
  obtain ⟨D,hD,e,c,a⟩ :=
    ColorTests.assemble S.tab S.levels ((S.exact_cert high).and extra)
      (fun _ _ H => ⟨H.1.levels,H.1.labels⟩)
  exact ⟨D,hD,e,by omega,a⟩

include S in
theorem card (conn : Connected r gs 1 A) (hn : A ≠ 0) :
    Fintype.card α = q gs A := by
  have e := S.tab.exact_period conn hn
  rwa [card_univ,one_mul] at e

theorem root : (S.P 0).card = 2^depth gs := by
  rw [S.excess.root_size,mul_one]

theorem period {D : Book α} {B : Finset ℕ} {f : Finset α → Finset ℕ}
    (conn : Connected r gs 1 A) (hn : A ≠ 0)
    (h : S.Decodes D B f) (ht : S.tests ⊆ D.tests) :
    B.card = (f (S.P (depth gs))).card * Fintype.card α ∧
    (f (S.P 0)).card = 2^depth gs * (f (S.P (depth gs))).card := by
  obtain ⟨V,t⟩ := h.table ht
  rw [S.card conn hn]
  exact ⟨t.exact_period conn hn,chain_sized (P := fun j => f (S.P j)) h.halves⟩

end Source

open Theory.GraphEdge

def Covers {V : Type} (G : V → V → Prop) (u v : V) (k : ℕ) :=
  ∃ S : Finset V, S.card ≤ k ∧ ∀ x y, AddEdge G u v x y → x ∈ S ∨ y ∈ S

def Pair (n k q : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G : V → V → Prop) (u v : V),
    Fintype.card V = n ∧ ColorValue.Result G u v q ∧ Covers G u v k

theorem gt_one (gs : List (Frame r)) (hn : A ≠ 0) : 1 < q gs A := by
  have h : 0 < A.natAbs := Int.natAbs_pos.mpr hn
  exact lt_of_lt_of_le (show 1 < 4 * A.natAbs by omega)
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 2)))

/-- A single pair of actual finite graphs, using the ordered tests
and the arithmetic certificate. The listed upper bound on the cover
does not charge the tests or the padding leaves. -/
theorem pair {k : ℕ} (axes : 2 ≤ r) (conn : Connected r gs 1 A) (hn : A ≠ 0)
    (eff : ∀ d ∈ gs, d.Efficient)
    (high : ∀ g ∈ gs, g.height ≤ H)
    (limit : cost r H gs + 12 ≤ k)
    (fit : ColorPadding.testCount r (gs.map Frame.height) + k ≤ n) :
    Pair n k (q gs A) := by
  obtain ⟨S⟩ := source axes conn hn
  obtain ⟨D,hD,eq,control,read⟩ :=
    S.install high (Cert.free (P := fun _ _ _ => True) (by simp))
  have ntest : D.tests.card ≤ ColorPadding.testCount r (gs.map Frame.height) := by
    rw [eq]; exact ColorTests.count_padding (by omega) eff S.U S.L
  have atEmpty := (read _ _ (ColorTests.emptyReading D)).1
  have p := atEmpty.named (depth gs) le_rfl
  obtain ⟨pad,order,G,u,v,H⟩ := ColorGraph.build_at hD p
    (show 3 + 4*D.names.card + D.splits.card + D.tests.card ≤ n by omega)
  have result := ColorValue.result H S.excess.overlap
    (by rw [S.card conn hn]; exact gt_one gs hn)
    (fun B f rd => (S.period conn hn (read B f rd).1 eq.ge).1)
  rw [S.card conn hn] at result
  obtain ⟨cover,size,ok⟩ := H.cover
  exact ⟨_,inferInstance,G,u,v,order,result,cover,by omega,ok⟩

end Theory.ColorBuild
end
