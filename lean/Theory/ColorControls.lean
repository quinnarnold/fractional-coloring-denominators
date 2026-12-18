module
public import Theory.ColorStability
public import Theory.ColorPerturb
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto

@[expose] public section
namespace Theory.ColorControls

open Finset

/-!
# Stability of color calculations with a larger palette

Each label is a color class with nonnegative weight. The incident
weights at every vertex sum to one. Every graph edge used in a gadget
requires disjointness of the palettes at its endpoints. The excess cost
is the total weight minus three. Only the listed control triangles enter
the common exceptional set, even when the same mirrors feed many tests.

* Controls.exceptional, Split.error, Signal.Average.error and
  Controls.Test.slack cover the local error estimates for any
  linearly ordered field. Controls.Counter.total sums the low-bit-first
  averages. Split.one_step and chain give the separate final loss along the chain.
* Moments.Discarded.error and Moments.Projection.error handle the signed
  ordinary tests and the perturbed product tests over the rationals.
  This includes all finite multiple colorings, via Coloring.ofMulti.
* Indexed.Layout lists the retained masks, grid names and interior rows.
  The layout specifies distinctness, full support, private bits, the
  large-h cutoff and the order of every other retained term. From these
  data Layout.parameters gives the integer solution, its nonvanishing
  final entry, the sign and the positive multiplicity q.
* Indexed.Wiring specifies the tests, joins and gates for that layout.
  Decoder.ofTrees chooses the extended labels of binary partitions.
  Decoder.Built certifies Boolean computations from the underlying
  lookup and gate incidences. Among the wiring inputs are such
  certificates for the score bits and the ordinary reads.
  Indexed.Wiring.residuals proves the absolute error bound with an
  explicit factor depending only on r. Indexed.Wiring.price combines
  it with triangular stability and the last chain. Without the edge,
  Indexed.Wiring.multiplicity proves exact overlap and q ∣ t.

These are finite implications. The existence of the described layouts
and wiring for the prescribed graph sizes, the efficient construction
of Boolean score circuits, the coloring realizing q and the asymptotic
estimates on m and D are separate arguments.
-/

variable {V α K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [DecidableEq α] [Fintype α]

/-- Finite color labels. A color may have zero weight. -/
structure Coloring (V α K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] where
  w : α → K
  nonneg : ∀ x, 0 ≤ w x
  atV : V → Finset α
  unit : ∀ v, ∑ x ∈ atV v, w x = 1

namespace Coloring

variable (χ : Coloring V α K)

def mass (S : Finset α) := ∑ x ∈ S, χ.w x

def δ := χ.mass univ - 3

def edge (u v : V) := Disjoint (χ.atV u) (χ.atV v)

section
variable (I : α → V → Prop) [∀ x, DecidablePred (I x)]
    (w : α → K) (nn : ∀ x, 0 ≤ w x)
    (h : ∀ v, (∑ x with I x v, w x) = 1)

/-- I x is the set of vertices using color x. -/
def ofFamily : Coloring V α K where
  w := w
  nonneg := nn
  atV v := univ.filter fun x => I x v
  unit := h

omit [DecidableEq α] in
theorem ofFamily_edge (G : V → V → Prop)
    (indep : ∀ x u v, I x u → I x v → ¬ G u v) {u v : V} (e : G u v) :
    (ofFamily I w nn h).edge u v := by
  exact disjoint_left.mpr fun {x} hu hv => indep x u v (mem_filter.mp hu).2 (mem_filter.mp hv).2 e

end

/-- In a (k:t)-coloring all labels have weight 1/t. -/
def ofMulti (P : V → Finset α) {t : ℕ} (ht : 0 < t)
    (sz : ∀ v, (P v).card = t) : Coloring V α K where
  w _ := (t : K)⁻¹
  nonneg _ := inv_nonneg.mpr (Nat.cast_nonneg _)
  atV := P
  unit v := by
    rw [sum_const,nsmul_eq_mul,sz,mul_inv_cancel₀ (Nat.cast_pos.mpr ht).ne']

omit [DecidableEq α] in
theorem ofMulti_delta (P : V → Finset α) {t : ℕ} (ht : 0 < t)
    (sz : ∀ v, (P v).card = t) :
    (ofMulti (K := K) P ht sz).δ = (Fintype.card α : K) / t - 3 := by
  simp [δ,mass,ofMulti,div_eq_mul_inv,nsmul_eq_mul]

section
omit [Fintype α] [DecidableEq α]
theorem vertex (v : V) : χ.mass (χ.atV v) = 1 := χ.unit v

theorem pos (S : Finset α) : 0 ≤ χ.mass S := sum_nonneg fun x _ => χ.nonneg x

theorem mono {S T : Finset α} (h : S ⊆ T) : χ.mass S ≤ χ.mass T :=
  sum_le_sum_of_subset_of_nonneg h fun x _ _ => χ.nonneg x

end

section
omit [Fintype α]
theorem union {S T : Finset α} (h : Disjoint S T) :
    χ.mass (S ∪ T) = χ.mass S + χ.mass T := sum_union h

theorem union_inter (S T : Finset α) :
    χ.mass (S ∪ T) + χ.mass (S ∩ T) = χ.mass S + χ.mass T := sum_union_inter

theorem union_le (S T : Finset α) : χ.mass (S ∪ T) ≤ χ.mass S + χ.mass T :=
  (le_add_of_nonneg_right (χ.pos (S ∩ T))).trans (χ.union_inter S T).le

theorem union_cover {S T R : Finset α} (h : S ⊆ T ∪ R) :
    χ.mass S ≤ χ.mass T + χ.mass R := (χ.mono h).trans (χ.union_le T R)

theorem biUnion_le {ι : Type} (S : Finset ι) (F : ι → Finset α) :
    χ.mass (S.biUnion F) ≤ ∑ i ∈ S, χ.mass (F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [mass]
  | @insert i S hi ih =>
    rw [biUnion_insert,sum_insert hi]
    exact (χ.union_le _ _).trans (add_le_add le_rfl ih)

theorem diff {S T : Finset α} (h : S ⊆ T) :
    χ.mass (T \ S) = χ.mass T - χ.mass S := eq_sub_of_add_eq (sum_sdiff h)

/-- An error set affects a membership test by at most its mass. -/
theorem agree {S T O : Finset α} (h : ∀ x ∉ O, x ∈ S ↔ x ∈ T) :
    |χ.mass S - χ.mass T| ≤ χ.mass O := by
  have st : S ⊆ T ∪ O := by
    intro x hx
    by_cases ho : x ∈ O
    · exact mem_union_right T ho
    · exact mem_union_left O ((h x ho).mp hx)
  have ts : T ⊆ S ∪ O := by
    intro x hx
    by_cases ho : x ∈ O
    · exact mem_union_right S ho
    · exact mem_union_left O ((h x ho).mpr hx)
  exact abs_sub_le_iff.mpr ⟨by linarith [χ.union_cover st], by linarith [χ.union_cover ts]⟩

end

end Coloring

variable {χ : Coloring V α K}

/-- The three fields x,w,d also name the reference vertices A,B,C. -/
structure Triangle (χ : Coloring V α K) where
  x : V
  w : V
  d : V
  xw : χ.edge x w
  wd : χ.edge w d
  xd : χ.edge x d

namespace Triangle

variable (t : Triangle χ)

def hole := univ \ (χ.atV t.x ∪ (χ.atV t.w ∪ χ.atV t.d))

theorem cover {z : α} (hz : z ∉ t.hole) :
    z ∈ χ.atV t.x ∨ z ∈ χ.atV t.w ∨ z ∈ χ.atV t.d := by
  simpa only [hole,mem_sdiff,mem_univ,true_and,not_not,mem_union] using hz

theorem hole_mass : χ.mass t.hole = χ.δ := by
  rw [hole,χ.diff (subset_univ _), χ.union (disjoint_union_right.mpr ⟨t.xw,t.xd⟩),
    χ.union t.wd,χ.vertex,χ.vertex,χ.vertex, Coloring.δ]
  ring

include t in
theorem delta_nonneg : 0 ≤ χ.δ := t.hole_mass ▸ χ.pos t.hole

end Triangle

abbrev Triangle.A (b : Triangle χ) := χ.atV b.x
abbrev Triangle.B (b : Triangle χ) := χ.atV b.w
abbrev Triangle.C (b : Triangle χ) := χ.atV b.d

structure Signal (b : Triangle χ) where
  t : Triangle χ
  xa : χ.edge t.x b.x
  wb : χ.edge t.w b.w
  dc : χ.edge t.d b.d

variable {b : Triangle χ} {s h i j : Signal b} {z : α}

namespace Signal

def U (s : Signal b) := s.t.A ∩ b.B

def mark (s : Signal b) := s.t.B ∩ b.C

def size (s : Signal b) := χ.mass s.U

def Full (s : Signal b) := χ.edge s.t.x b.d

def Empty (s : Signal b) := χ.edge s.t.x b.w

def Incl (i h : Signal b) := χ.edge i.t.x h.t.d

def Comp (i j : Signal b) := χ.edge i.t.w j.t.x

def Copy (i j : Signal b) := i.Comp j ∧ j.Comp i

theorem x_mass (s : Signal b) :
    s.size + χ.mass (s.t.A ∩ b.C) + χ.mass (s.t.A ∩ b.hole) = 1 := by
  have ex : Disjoint s.t.A b.A := s.xa
  have ax : (s.U ∪ (s.t.A ∩ b.C)) ∪ (s.t.A ∩ b.hole) = s.t.A := by
    ext x
    simp only [U,Triangle.hole,Triangle.A,Triangle.B,Triangle.C,mem_sdiff,mem_univ,
      true_and,mem_union,mem_inter,disjoint_left] at ex ⊢
    grind
  have bc : Disjoint s.U (s.t.A ∩ b.C) :=
    (show Disjoint b.B b.C from b.wd).mono inter_subset_right inter_subset_right
  have off : Disjoint (s.U ∪ (s.t.A ∩ b.C)) (s.t.A ∩ b.hole) := by
    simp only [U, Triangle.hole, Triangle.A, Triangle.B, Triangle.C, disjoint_left,
      mem_union,mem_inter,mem_sdiff]
    grind
  have m := congrArg χ.mass ax
  rw [χ.union off,χ.union bc,Triangle.A,χ.vertex] at m
  exact m

theorem c_mass (s : Signal b) :
    χ.mass s.mark + χ.mass (s.t.A ∩ b.C) + χ.mass (b.C ∩ s.t.hole) = 1 := by
  have dc : Disjoint s.t.C b.C := s.dc
  have ax : (s.mark ∪ (s.t.A ∩ b.C)) ∪ (b.C ∩ s.t.hole) = b.C := by
    ext x
    simp only [mark,Triangle.hole,Triangle.A,Triangle.B,Triangle.C,mem_sdiff,mem_univ,
      true_and,mem_union,mem_inter,disjoint_left] at dc ⊢
    grind
  have bc : Disjoint s.mark (s.t.A ∩ b.C) :=
    (show Disjoint s.t.A s.t.B from s.t.xw).symm.mono inter_subset_left inter_subset_left
  have off : Disjoint (s.mark ∪ (s.t.A ∩ b.C)) (b.C ∩ s.t.hole) := by
    simp only [mark, Triangle.hole, Triangle.A, Triangle.B, Triangle.C, disjoint_left,
      mem_union,mem_inter,mem_sdiff]
    grind
  have m := congrArg χ.mass ax
  rw [χ.union off,χ.union bc,Triangle.C,χ.vertex] at m
  exact m

theorem size_mark (s : Signal b) : |χ.mass s.mark - s.size| ≤ χ.δ := by
  have hc := (χ.mono (inter_subset_right (s₁ := b.C) (s₂ := s.t.hole))).trans
    s.t.hole_mass.le
  have hx := (χ.mono (inter_subset_right (s₁ := s.t.A) (s₂ := b.hole))).trans
    b.hole_mass.le
  rw [abs_le]
  constructor <;> linarith only [hx,hc,s.c_mass,s.x_mass,χ.pos (s.t.A ∩ b.hole),
    χ.pos (b.C ∩ s.t.hole)]

theorem Full.hole (f : s.Full) : χ.mass (b.B \ s.U) ≤ χ.δ := by
  have hz : s.t.A ∩ b.C = ∅ := disjoint_iff_inter_eq_empty.mp f
  have e := s.x_mass
  rw [hz,show χ.mass ∅ = 0 by simp [Coloring.mass],add_zero] at e
  have hx := (χ.mono (inter_subset_right (s₁ := s.t.A) (s₂ := b.hole))).trans
    b.hole_mass.le
  rw [χ.diff (show s.U ⊆ b.B from inter_subset_right),Triangle.B,χ.vertex]
  exact (show 1 - s.size ≤ χ.δ by linarith only [e,hx])

theorem Full.near (f : s.Full) : |s.size - 1| ≤ χ.δ := by
  have a := f.hole
  have h := χ.mono (show s.U ⊆ b.B from inter_subset_right)
  rw [χ.diff (show s.U ⊆ b.B from inter_subset_right),Triangle.B,χ.vertex] at a
  rw [Triangle.B,χ.vertex] at h
  change |χ.mass s.U - 1| ≤ χ.δ
  rw [abs_of_nonpos (by linarith : χ.mass s.U - 1 ≤ 0)]
  linarith

omit [Fintype α] in
theorem Empty.zero (e : s.Empty) : s.size = 0 := by
  have h : s.U = ∅ := disjoint_iff_inter_eq_empty.mp e
  simp [size,h,Coloring.mass]

theorem Comp.le (e : i.Comp j) : i.size ≤ j.size + 2 * χ.δ := by
  have sub : i.mark ⊆ b.C \ (j.t.A ∩ b.C) := by
    intro x hx
    obtain ⟨hw,hc⟩ := mem_inter.mp hx
    exact mem_sdiff.mpr ⟨hc,fun he => disjoint_left.mp e hw (mem_inter.mp he).1⟩
  have bound := χ.mono sub
  rw [χ.diff inter_subset_right,Triangle.C,χ.vertex] at bound
  have hj := (χ.mono (inter_subset_right (s₁ := j.t.A) (s₂ := b.hole))).trans
    b.hole_mass.le
  linarith only [bound,j.x_mass,hj,(abs_le.mp i.size_mark).1]

theorem Copy.error (e : i.Copy j) : |i.size - j.size| ≤ 2 * χ.δ := by
  rw [abs_le]
  constructor <;> linarith only [e.1.le,e.2.le]

theorem dual (hz : z ∈ b.B) (ok : z ∉ s.t.hole) :
    z ∈ s.U ↔ z ∉ s.t.C := by
  exact ⟨fun h => disjoint_left.mp s.t.xd (mem_inter.mp h).1,fun h =>
    mem_inter.mpr ⟨(s.t.cover ok).resolve_right
      (not_or.mpr ⟨disjoint_right.mp s.wb hz,h⟩),hz⟩⟩

theorem Incl.at (e : i.Incl h) (ok : z ∉ h.t.hole) (hz : z ∈ i.U) : z ∈ h.U :=
  (dual (mem_inter.mp hz).2 ok).mpr (disjoint_left.mp e (mem_inter.mp hz).1)

end Signal

structure Mirror (s : Signal b) where
  y : V
  cy : χ.edge b.d y
  dy : χ.edge s.t.d y

def Mirror.t (m : Mirror s) : Triangle χ := ⟨b.d,s.t.d,m.y,
  (show Disjoint s.t.C b.C from s.dc).symm,m.dy,m.cy⟩

theorem Mirror.agree (m : Mirror s) (hz : z ∈ b.B)
    (hs : z ∉ s.t.hole) (hm : z ∉ m.t.hole) : z ∈ χ.atV m.y ↔ z ∈ s.U := by
  rw [Signal.dual hz hs]
  exact ⟨fun h => disjoint_right.mp m.dy h,fun h =>
    ((m.t.cover hm).resolve_left (disjoint_left.mp b.wd hz)).resolve_left h⟩

structure Split (h i j : Signal b) where
  left : i.Incl h
  right : j.Incl h
  m : Mirror j
  z : V
  xy : χ.edge i.t.x m.y
  yz : χ.edge m.y z
  xz : χ.edge i.t.x z
  zx : χ.edge z h.t.x

namespace Split

variable (g : Split h i j)

def t : Triangle χ := ⟨i.t.x,g.m.y,g.z,g.xy,g.yz,g.xz⟩

/-- These four triangles alone suffice for the local size estimate. -/
def holes := h.t.hole ∪ j.t.hole ∪ g.m.t.hole ∪ g.t.hole

theorem holes_le : χ.mass g.holes ≤ 4 * χ.δ := by
  have a := χ.union_le h.t.hole j.t.hole
  have d := χ.union_le (h.t.hole ∪ j.t.hole) g.m.t.hole
  have e := χ.union_le (h.t.hole ∪ j.t.hole ∪ g.m.t.hole) g.t.hole
  unfold holes
  linarith only [a,d,e,h.t.hole_mass,j.t.hole_mass,g.m.t.hole_mass,g.t.hole_mass]

theorem exact_at (hz : z ∈ b.B) (ok : z ∉ g.holes) :
    (z ∈ h.U ↔ z ∈ i.U ∨ z ∈ j.U) ∧ ¬ (z ∈ i.U ∧ z ∈ j.U) := by
  simp only [holes,mem_union,not_or] at ok
  have y := g.m.agree hz ok.1.1.2 ok.1.2
  constructor
  · constructor
    · intro p
      have xy := (or_assoc.mpr (g.t.cover ok.2)).resolve_right (disjoint_right.mp g.zx (mem_inter.mp p).1)
      exact xy.imp (fun a => mem_inter.mpr ⟨a,hz⟩) y.mp
    · exact Or.rec (g.left.at ok.1.1.1) (g.right.at ok.1.1.1)
  · exact fun pair => disjoint_left.mp g.xy (mem_inter.mp pair.1).1 (y.mpr pair.2)

include g

/-- Each direction charges at most two holes. -/
theorem error : |h.size - i.size - j.size| ≤ 2 * χ.δ := by
  have parent : h.U ⊆ (i.U ∪ j.U) ∪ (g.t.hole ∪ j.t.hole) := by
    intro x hx
    obtain ⟨hh,hb⟩ := mem_inter.mp hx
    by_cases hs : x ∈ g.t.hole
    · exact mem_union_right _ (mem_union_left _ hs)
    by_cases hj : x ∈ j.t.hole
    · exact mem_union_right _ (mem_union_right _ hj)
    apply mem_union_left
    rcases (or_assoc.mpr (g.t.cover hs)).resolve_right (disjoint_right.mp g.zx hh) with a|a
    · exact mem_union_left _ (mem_inter.mpr ⟨a,hb⟩)
    · exact mem_union_right _ ((Signal.dual hb hj).mpr (disjoint_right.mp g.m.dy a))
  have kids : i.U ∪ j.U ⊆ h.U ∪ h.t.hole := by
    intro x hx
    by_cases hole : x ∈ h.t.hole
    · exact mem_union_right _ hole
    exact mem_union_left _ ((mem_union.mp hx).elim (g.left.at hole) (g.right.at hole))
  have both : i.U ∩ j.U ⊆ g.m.t.hole := by
    intro x hx
    obtain ⟨hi,hj⟩ := mem_inter.mp hx
    obtain ⟨xj,hb⟩ := mem_inter.mp hj
    by_contra hole
    have y := ((g.m.t.cover hole).resolve_left (disjoint_left.mp b.wd hb)).resolve_left
      (disjoint_left.mp j.t.xd xj)
    exact disjoint_left.mp g.xy (mem_inter.mp hi).1 y
  have p := χ.union_cover parent
  have c := χ.union_cover kids
  have d := χ.mono both
  rw [h.t.hole_mass] at c
  rw [g.m.t.hole_mass] at d
  have e := χ.union_le g.t.hole j.t.hole
  rw [g.t.hole_mass,j.t.hole_mass] at e
  rw [abs_le,Signal.size,Signal.size,Signal.size]
  constructor
  · linarith only [c,d,χ.union_inter i.U j.U]
  · linarith only [p,e,χ.union_le i.U j.U]

theorem halves (same : i.Copy j) :
    |i.size - h.size / 2| ≤ 2 * χ.δ ∧ |j.size - h.size / 2| ≤ 2 * χ.δ := by
  have h₁ := abs_le.mp g.error
  have h₂ := abs_le.mp same.error
  constructor <;> rw [abs_le] <;> constructor <;>
    linarith only [h₁.1,h₁.2,h₂.1,h₂.2,b.delta_nonneg]

end Split

namespace Signal

def Half (h i : Signal b) := ∃ j : Signal b, Nonempty (Split h i j) ∧ i.Copy j

def Add (h i j : Signal b) := ∃ i' j' : Signal b, Nonempty (Split h i' j') ∧
  i'.Copy i ∧ j'.Copy j

def Average (h i j : Signal b) := ∃ i' j' : Signal b,
  i.Half i' ∧ j.Half j' ∧ h.Add i' j'

theorem Half.error (f : h.Half i) : |i.size - h.size / 2| ≤ 2 * χ.δ := by
  obtain ⟨j,⟨g⟩,e⟩ := f
  exact (g.halves e).1

theorem Add.error (f : h.Add i j) : |h.size - i.size - j.size| ≤ 6 * χ.δ := by
  obtain ⟨i',j',⟨g⟩,e,e'⟩ := f
  have u := abs_le.mp g.error
  have v := abs_le.mp e.error
  have w := abs_le.mp e'.error
  rw [abs_le]
  constructor <;> linarith only [u.1,u.2,v.1,v.2,w.1,w.2]

theorem Average.error (f : h.Average i j) :
    |h.size - (i.size + j.size)/2| ≤ 10 * χ.δ := by
  obtain ⟨i',j',e,e',g⟩ := f
  have u := abs_le.mp g.error
  have v := abs_le.mp e.error
  have w := abs_le.mp e'.error
  rw [abs_le]
  constructor <;> linarith only [u.1,u.2,v.1,v.2,w.1,w.2]

end Signal

namespace Signal

/-- The designated full parent or the complement of an empty signal,
in either order of the children. -/
def One (s : Signal b) : Prop := s.Full ∨ ∃ p e : Signal b,
  p.Full ∧ e.Empty ∧ (Nonempty (Split p e s) ∨ Nonempty (Split p s e))

theorem One.error (f : s.One) : |s.size - 1| ≤ 3 * χ.δ := by
  rcases f with f | ⟨p,e,hp,he,split⟩
  · linarith only [f.near,b.delta_nonneg]
  have h := abs_le.mp hp.near
  rcases split with v | v <;>
    obtain ⟨g⟩ := v <;>
    have u := abs_le.mp g.error <;>
    rw [abs_le] <;> constructor <;>
    linarith only [u.1,u.2,h.1,h.2,he.zero]

/-- The j-th piece is obtained by j consecutive equal splits. -/
inductive Piece : ℕ → Signal b → Prop where
  | top {s : Signal b} : s.One → Piece 0 s
  | half {s t : Signal b} {d : ℕ} : Piece d s → s.Half t → Piece (d+1) t

theorem Piece.error {d : ℕ} (f : s.Piece d) :
    |s.size - 1 / 2^d| ≤ 4 * χ.δ := by
  induction f with
  | top g =>
    rw [pow_zero,div_one]
    linarith only [g.error,b.delta_nonneg]
  | @half s' t d _ g ih =>
    have x := abs_le.mp ih
    have y := abs_le.mp g.error
    rw [pow_succ,← div_div,abs_le]
    constructor <;> linarith only [x.1,x.2,y.1,y.2]

/-- A sum of at most l selected pieces. A singleton may be used directly. -/
inductive Pieces : ℕ → K → Signal b → Prop where
  | empty {s : Signal b} : s.Empty → Pieces 0 0 s
  | singleton {s : Signal b} {d : ℕ} : s.Piece d → Pieces 1 (1/2^d) s
  | add {s i j : Signal b} {l d : ℕ} {x : K} :
    Pieces l x i → j.Piece d → s.Add i j → Pieces (l+1) (x + 1/2^d) s
  | more {s : Signal b} {l m : ℕ} {x : K} : Pieces l x s → l ≤ m → Pieces m x s

variable {x : K} {l : ℕ}

theorem Pieces.error (f : s.Pieces l x) :
    |s.size - x| ≤ (10 * l : K) * χ.δ := by
  induction f with
  | empty e => simp [e.zero]
  | singleton g =>
    rw [Nat.cast_one,mul_one]
    linarith only [g.error,b.delta_nonneg]
  | @add s i j l d x _ e g ih =>
    have u := abs_le.mp ih
    have v := abs_le.mp e.error
    have w := abs_le.mp g.error
    rw [Nat.cast_add,Nat.cast_one,abs_le]
    constructor <;> linarith only [u.1,u.2,v.1,v.2,w.1,w.2]
  | more _ h ih =>
    exact ih.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by norm_num)) b.delta_nonneg)

def Prescribed (s : Signal b) (l : ℕ) (x : K) :=
  ∃ t : Signal b, t.Pieces l x ∧ s.Copy t

omit [Fintype α] [DecidableEq α] in
theorem self_copy (s : Signal b) : s.Copy s :=
  let h := (show Disjoint s.t.A s.t.B from s.t.xw).symm
  ⟨h,h⟩

omit [Fintype α] [DecidableEq α] in
theorem Pieces.prescribed (f : s.Pieces l x) : s.Prescribed l x := ⟨s,f,s.self_copy⟩

theorem Prescribed.error (f : s.Prescribed l x) :
    |s.size - x| ≤ (10 * l + 2 : K) * χ.δ := by
  obtain ⟨t,a,e⟩ := f
  have h := (abs_sub_le s.size t.size x).trans (add_le_add e.error a.error)
  linarith only [h]

end Signal

/-- Index only signal, mirror and split triangles. Extra records and
duplicates are harmless. A test vertex has no record requirement. -/
structure Controls (b : Triangle χ) where
  full : Signal b
  designated : full.Full
  count : ℕ
  triangles : Fin count → Triangle χ

def Coloring.budget (χ : Coloring V α K) (D : ℕ) := (D : K) * χ.δ

namespace Controls

variable (C : Controls b)

/-- The single exceptional set, inside B. -/
def Ω := b.B \ C.full.U ∪ (b.B ∩ (univ.biUnion fun v => (C.triangles v).hole))

def Good (x : α) := x ∈ b.B ∧ x ∉ C.Ω

def Recorded (t : Triangle χ) := ∃ v, C.triangles v = t

def Uses (g : Split h i j) := C.Recorded h.t ∧ C.Recorded j.t ∧
  C.Recorded g.m.t ∧ C.Recorded g.t

def Reads (s : Signal b) (E : Finset α) := E ⊆ b.B ∧
  ∀ x, C.Good x → (x ∈ s.U ↔ x ∈ E)

def Budget (D : ℕ) := C.count ≤ D ∧ 1 ≤ D

theorem exceptional : χ.mass C.Ω ≤ ((C.count : K) + 1) * χ.δ := by
  let U := univ.biUnion fun v => (C.triangles v).hole
  have h : χ.mass (b.B ∩ U) ≤ (C.count : K) * χ.δ := by
    apply (χ.mono inter_subset_right).trans
    apply (χ.biUnion_le univ (fun v => (C.triangles v).hole)).trans
    simp [Triangle.hole_mass, nsmul_eq_mul]
  apply (χ.union_le _ _).trans
  exact (add_le_add C.designated.hole h).trans (by ring_nf; exact le_rfl)

variable {C : Controls b} {D : ℕ} {E F : Finset α}

theorem Budget.delta (h : C.Budget D) : χ.δ ≤ χ.budget D :=
  le_mul_of_one_le_left b.delta_nonneg (by exact_mod_cast h.2)

theorem Budget.nonneg (h : C.Budget D) : 0 ≤ χ.budget D := b.delta_nonneg.trans h.delta

theorem Budget.exceptional (h : C.Budget D) : χ.mass C.Ω ≤ 2 * χ.budget D := by
  apply C.exceptional.trans
  rw [Coloring.budget,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ b.delta_nonneg
  have a : (C.count : K) ≤ D := Nat.cast_le.mpr h.1
  have d : (1 : K) ≤ D := by exact_mod_cast h.2
  linarith only [a,d]

theorem Good.full (hz : C.Good z) : z ∈ C.full.U := by
  by_contra h
  exact hz.2 (mem_union_left _ (mem_sdiff.mpr ⟨hz.1,h⟩))

theorem Recorded.covers {t : Triangle χ} (ht : C.Recorded t) (hz : C.Good z) :
    z ∉ t.hole := by
  obtain ⟨v,rfl⟩ := ht
  exact fun x => hz.2 (mem_union_right _
    (mem_inter.mpr ⟨hz.1,mem_biUnion.mpr ⟨v,mem_univ _,x⟩⟩))

theorem Uses.exact_at {g : Split h i j} (ctrl : C.Uses g) (hz : C.Good z) :
    (z ∈ h.U ↔ z ∈ i.U ∨ z ∈ j.U) ∧ ¬ (z ∈ i.U ∧ z ∈ j.U) := by
  apply g.exact_at hz.1
  simp only [Split.holes,mem_union,not_or]
  exact ⟨⟨⟨ctrl.1.covers hz,ctrl.2.1.covers hz⟩,ctrl.2.2.1.covers hz⟩,
    ctrl.2.2.2.covers hz⟩

theorem Reads.error (readout : C.Reads s E) : |s.size - χ.mass E| ≤ χ.mass C.Ω := by
  apply χ.agree
  intro x ok
  by_cases hx : x ∈ b.B
  · exact readout.2 x ⟨hx,ok⟩
  · exact iff_of_false (fun u => hx (mem_inter.mp u).2) (fun e => hx (readout.1 e))

theorem reads_full : C.Reads C.full b.B :=
  ⟨Subset.rfl,fun _ hz => iff_of_true hz.full hz.1⟩

theorem Reads.copy (fromSignal : C.Reads i E) (l : i.Incl j) (r : j.Incl i)
    (a : C.Recorded i.t) (d : C.Recorded j.t) : C.Reads j E :=
  ⟨fromSignal.1,fun x ok => (Iff.intro (r.at (a.covers ok)) (l.at (d.covers ok))).trans
    (fromSignal.2 x ok)⟩

theorem Reads.compl {g : Split C.full i j} (ctrl : C.Uses g)
    (input : C.Reads i E) : C.Reads j (b.B \ E) := by
  refine ⟨sdiff_subset,?_⟩
  intro x hz
  have u := ctrl.exact_at hz
  have v := input.2 x hz
  have w := hz.full
  rw [mem_sdiff,and_iff_right hz.1]
  tauto

theorem Reads.inter {g : Split h i j} (ctrl : C.Uses g)
    (left : C.Reads h E) (right : C.Reads s F)
    (inc : i.Incl s) (m : Mirror s) (sep : χ.edge j.t.x m.y)
    (a : C.Recorded s.t) (d : C.Recorded m.t) : C.Reads i (E ∩ F) := by
  refine ⟨inter_subset_left.trans left.1,?_⟩
  intro x hz
  have u := ctrl.exact_at hz
  have ei : x ∈ i.U → x ∈ s.U := inc.at (a.covers hz)
  have ej (hj : x ∈ j.U) (hs : x ∈ s.U) : False :=
    disjoint_left.mp sep (mem_inter.mp hj).1 ((m.agree hz.1 (a.covers hz) (d.covers hz)).mpr hs)
  rw [mem_inter, ← left.2 x hz, ← right.2 x hz]
  tauto

end Controls

namespace Controls

variable {C : Controls b} {I J : Type} {parts : I → Signal b} {label : α → I}

/-- A binary partition tree, with leaf labels in the disjoint sum
of the two child label sets. -/
inductive Partition (C : Controls b) : Signal b → (I : Type) → (I → Signal b) → Prop
  | leaf (s : Signal b) : Partition C s Unit (fun _ => s)
  | node {h i j : Signal b} {I J : Type} {p : I → Signal b} {q : J → Signal b}
    {g : Split h i j} : C.Uses g → Partition C i I p → Partition C j J q →
      Partition C h (I ⊕ J) (Sum.elim p q)

theorem Partition.unique (p : C.Partition s I parts) (hz : C.Good z) :
    (z ∈ s.U ↔ ∃ a, z ∈ (parts a).U) ∧
    (∀ a a', z ∈ (parts a).U → z ∈ (parts a').U → a = a') := by
  induction p with
  | leaf s => simp
  | @node h i j I J p q g ctrl _ _ a d =>
    have split := ctrl.exact_at hz
    constructor
    · rw [split.1,a.1,d.1]
      constructor
      · rintro (⟨u,hu⟩ | ⟨v,hv⟩)
        · exact ⟨Sum.inl u,hu⟩
        · exact ⟨Sum.inr v,hv⟩
      · rintro ⟨u | v,he⟩
        · exact Or.inl ⟨u,he⟩
        · exact Or.inr ⟨v,he⟩
    · rintro (u | v) (u' | v') hx hy
      · exact congrArg Sum.inl (a.2 u u' hx hy)
      · exact (split.2 ⟨a.1.mpr ⟨u,hx⟩,d.1.mpr ⟨v',hy⟩⟩).elim
      · exact (split.2 ⟨a.1.mpr ⟨u',hy⟩,d.1.mpr ⟨v,hx⟩⟩).elim
      · exact congrArg Sum.inr (d.2 v v' hx hy)

def Selected (C : Controls b) (parts : I → Signal b) (label : α → I) :=
  ∀ x, C.Good x → ∀ a, x ∈ (parts a).U ↔ label x = a

/-- Every assignment on exceptional colors extends the unique good labels. -/
theorem Partition.extend (p : C.Partition C.full I parts) (fallback : α → I) :
    ∃ label, C.Selected parts label ∧ ∀ x, ¬ C.Good x → label x = fallback x := by
  classical
  have choose (x) (ok : C.Good x) : ∃ a, x ∈ (parts a).U :=
    (p.unique ok).1.mp ok.full
  let label := fun x => if h : C.Good x then (choose x h).choose else fallback x
  refine ⟨label,?_,fun x hx => dite_eq_right hx⟩
  intro x ok a
  have h : x ∈ (parts (label x)).U := by
    rw [show label x = _ from dite_eq_left ok]
    exact (choose x ok).choose_spec
  exact ⟨(p.unique ok).2 _ _ h,fun e => e ▸ h⟩

/-- A lookup is one split and an inclusion edge per input letter. -/
theorem Selected.lookup (sel : C.Selected parts label) {g : Split C.full i j}
    (ctrl : C.Uses g) (hi : C.Recorded i.t) (A : I → Prop) [DecidablePred A]
    (yes : ∀ u, A u → (parts u).Incl i) (no : ∀ u, ¬ A u → (parts u).Incl j) :
    C.Reads i (b.B.filter fun x => A (label x)) := by
  refine ⟨filter_subset _ _,?_⟩
  intro x ok
  rw [mem_filter,and_iff_right ok.1]
  have h := (sel x ok (label x)).mpr rfl
  constructor
  · intro hx
    by_contra hA
    exact (ctrl.exact_at ok).2 ⟨hx,(no _ hA).at (ctrl.2.1.covers ok) h⟩
  · exact fun hA => (yes _ hA).at (hi.covers ok) h

/-- The graph requirements on a mirror which removes a given part. -/
def Excludes (C : Controls b) (v : V) (s : Signal b) :=
  C.Recorded s.t ∧ ∃ m : Mirror s, C.Recorded m.t ∧ χ.edge v m.y

/-- An event is tested by a single vertex. Every good color outside
the event belongs to at least one excluded part. -/
def Test (C : Controls b) (v : V) (L : Signal b) (E : Finset α) :=
  χ.edge v b.x ∧ χ.edge v L.t.w ∧
    ∀ x, C.Good x → x ∉ E → ∃ s, x ∈ s.U ∧ C.Excludes v s

variable {v : V} {L : Signal b} {E : Finset α} {D r p : ℕ}

theorem rectangle {axes : Type} {parts : axes → I → Signal b}
    {idx : axes → α → I} {accept : axes → I → Prop}
    (sel : ∀ a, C.Selected (parts a) (idx a))
    (rect : ∀ x, x ∈ b.B → (x ∈ E ↔ ∀ a, accept a (idx a x)))
    (va : χ.edge v b.x) (vw : χ.edge v L.t.w)
    (ban : ∀ a u, ¬ accept a u → C.Excludes v (parts a u)) :
    C.Test v L E := by
  refine ⟨va,vw,?_⟩
  intro x ok hx
  obtain ⟨a,fail⟩ := not_forall.mp ((rect x ok.1).not.mp hx)
  exact ⟨parts a (idx a x),(sel a x ok _).mpr rfl,ban _ _ fail⟩

theorem Test.available (test : C.Test v L E) :
    1 ≤ χ.mass E + χ.mass C.Ω + (1 - χ.mass L.mark) + χ.δ := by
  have sub : χ.atV v ⊆ E ∪ C.Ω ∪ (b.C \ L.mark) ∪ b.hole := by
    intro x hx
    by_cases off : x ∈ b.hole
    · exact mem_union_right _ off
    apply mem_union_left
    rcases (b.cover off).resolve_left (disjoint_left.mp test.1 hx) with hb | hc
    · apply mem_union_left
      by_cases bad : x ∈ C.Ω
      · exact mem_union_right _ bad
      apply mem_union_left
      by_contra fail
      have ok : C.Good x := ⟨hb,bad⟩
      obtain ⟨s,hx',hs,m,hm,edge⟩ := test.2.2 x ok fail
      exact disjoint_left.mp edge hx
        ((m.agree hb (hs.covers ok) (hm.covers ok)).mpr hx')
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hc,fun hm =>
        disjoint_left.mp test.2.1 hx (mem_inter.mp hm).1⟩)
  have e := χ.union_cover sub
  have m := χ.union_le (E ∪ C.Ω) (b.C \ L.mark)
  have g : χ.mass (b.C \ L.mark) = 1 - χ.mass L.mark := by
    rw [χ.diff (show L.mark ⊆ b.C from inter_subset_right),Triangle.C,χ.vertex]
  rw [χ.vertex,b.hole_mass] at e
  linarith only [e,m,χ.union_le E C.Ω,g]

/-- Loss in a test on p ≤ r axes, independent of the number of mirrors used. -/
theorem Test.slack (test : C.Test v L E) (budget : C.Budget D) (hp : p ≤ r)
    (threshold : L.Prescribed p (1/2^p)) :
    -((10 * (r : K) + 6) * χ.budget D) ≤ χ.mass E - 1 / 2^p := by
  have t := (abs_le.mp threshold.error).1
  have a := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hp : (p : K) ≤ r) b.delta_nonneg
  have u := mul_le_mul_of_nonneg_left budget.delta (Nat.cast_nonneg r)
  linarith only [t,a,u,(abs_le.mp L.size_mark).1,test.available,budget.delta,budget.exceptional]

end Controls

namespace Controls

/-- A test vertex and its threshold may depend on the row. -/
def Tested (C : Controls b) (p : ℕ) (E : Finset α) :=
  ∃ v L, C.Test v L E ∧ L.Prescribed p (1/2^p)

variable {C : Controls b} {D r p l n m : ℕ} {E : Finset α}

def loss (r : ℕ) (K : Type) [Field K] : K := 10 * (r : K) + 6

theorem Tested.slack (test : C.Tested p E) (budget : C.Budget D) (hp : p ≤ r) :
    -(loss r K * χ.budget D) ≤ χ.mass E - 1 / 2^p := by
  obtain ⟨_,_,t,h⟩ := test
  exact t.slack budget hp h

theorem loss_nonneg : 0 ≤ loss r K := by
  unfold loss
  exact add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (by norm_num)

/-- The count in binary is an explicit hypothesis on decoded indices.
The marks read by the actual gates can differ on the exceptional set.
The index j = 0 always refers to the least significant bit. -/
structure Counter (C : Controls b) (T : Finset ℕ) (E : ℕ → Finset α) (r l : ℕ) where
  bits : ℕ → Finset α
  wire : ℕ → Signal b
  acc : ℕ → Signal b
  sub : ∀ i ∈ T, E i ⊆ b.B
  binary : ∀ x ∈ b.B, (∑ j ∈ range l, if x ∈ bits j then (2 : K)^j else 0) =
    ∑ i ∈ T, if x ∈ E i then (1 : K) else 0
  read : ∀ j < l, C.Reads (wire j) (bits j)
  start : (acc 0).Empty
  step : ∀ j < l, (acc (j+1)).Average (acc j) (wire j)
  target : (acc l).Prescribed (l+r) ((T.card : K) / 2^r / 2^l)

variable {T : Finset ℕ} {events : ℕ → Finset α}

namespace Counter

variable (ctr : C.Counter T events r l)

def value (j : ℕ) := ∑ i ∈ range j, (2 : K)^i * χ.mass (ctr.bits i)

/-- Double counting on the extended indices, including exceptional colors. -/
theorem count : ctr.value l = ∑ i ∈ T, χ.mass (events i) := by
  have eq := sum_congr (s₁ := b.B) (s₂ := b.B) (f := fun x =>
    χ.w x * ∑ j ∈ range l, if x ∈ ctr.bits j then (2 : K)^j else 0)
    (g := fun x => χ.w x * ∑ i ∈ T, if x ∈ events i then (1 : K) else 0)
    rfl (fun x hx => congrArg (χ.w x * ·) (ctr.binary x hx))
  simp only [mul_sum,mul_ite,mul_zero,mul_one] at eq
  rw [sum_comm, sum_comm (s := b.B) (t := T)] at eq
  unfold value
  refine Eq.trans ?_ (Eq.trans eq ?_)
  · apply sum_congr rfl
    intro j hj
    rw [sum_ite_mem,inter_eq_right.mpr (ctr.read j (mem_range.mp hj)).1,← sum_mul,mul_comm]
    rfl
  · apply sum_congr rfl
    intro i hi
    rw [sum_ite_mem,inter_eq_right.mpr (ctr.sub i hi)]
    rfl

theorem step_error (budget : C.Budget D) {j : ℕ} (hj : j < l) :
    |(ctr.acc (j+1)).size - ((ctr.acc j).size + χ.mass (ctr.bits j))/2| ≤
      11 * χ.budget D := by
  have t := abs_le.mp (ctr.step j hj).error
  have y := abs_le.mp ((ctr.read j hj).error.trans budget.exceptional)
  rw [abs_le]
  constructor <;> linarith only [t.1,t.2,y.1,y.2,budget.delta]

/-- The geometric series is kept as an exact finite factor 2^j - 1. -/
theorem acc_error (budget : C.Budget D) {j : ℕ} (hj : j ≤ l) :
    |(2 : K)^j * (ctr.acc j).size - ctr.value j| ≤
      (2^j - 1) * (22 * χ.budget D) := by
  induction j with
  | zero => simp [value,ctr.start.zero]
  | succ j ih =>
    have u := abs_le.mp (ih (by omega))
    have h := abs_le.mp (ctr.step_error budget hj)
    have a : (0 : K) ≤ 2^(j+1) := (pow_pos (by norm_num) _).le
    have lo := mul_le_mul_of_nonneg_left h.1 a
    have hi := mul_le_mul_of_nonneg_left h.2 a
    rw [pow_succ] at lo hi
    rw [pow_succ,value,sum_range_succ,abs_le]
    change -( _ ) ≤ _ - (ctr.value j + _) ∧ _ - (ctr.value j + _) ≤ _
    constructor <;> linarith only [lo,hi,u.1,u.2]

theorem target_error (budget : C.Budget D) (length : l ≤ D) :
    |(ctr.acc l).size - (T.card : K) / 2^r / 2^l| ≤ (10 * r + 12 : K) * χ.budget D := by
  have b₁ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr length : (l : K) ≤ D) b.delta_nonneg
  have b₂ := mul_le_mul_of_nonneg_left budget.delta (Nat.cast_nonneg r)
  have t := ctr.target.error
  rw [Nat.cast_add] at t
  change (l : K) * χ.δ ≤ χ.budget D at b₁
  linarith only [b₁,b₂,budget.delta,t]

include ctr in
theorem total (budget : C.Budget D) (length : l ≤ D) :
    |∑ i ∈ T, (χ.mass (events i) - 1/2^r)| ≤
      (2 : K)^l * ((10 * r + 34) * χ.budget D) := by
  rw [sum_sub_distrib,← ctr.count,sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
  have a : (0 : K) < 2^l := pow_pos (by norm_num) _
  have t := abs_le.mp (ctr.target_error budget length)
  have lo := mul_le_mul_of_nonneg_left t.1 a.le
  have hi := mul_le_mul_of_nonneg_left t.2 a.le
  rw [mul_sub,mul_div_cancel₀ _ a.ne'] at lo hi
  have u := abs_le.mp (ctr.acc_error budget le_rfl)
  rw [abs_le]
  constructor <;> linarith only [lo,hi,u.1,u.2,budget.nonneg]

end Counter

def slack (_b : Triangle χ) (T : Finset ℕ) (events : ℕ → Finset α) (r i : ℕ) :=
  if i ∈ T then χ.mass (events i) - 1/2^r else 0

theorem sum_slack (ctr : C.Counter T events r l) (budget : C.Budget D)
    (length : l ≤ D) (rows : T ⊆ range n) :
    (∑ i ∈ range n, slack b T events r i) ≤ (2 : K)^l * ((10 * r + 34) * χ.budget D) := by
  unfold slack
  rw [sum_ite_mem,inter_eq_right.mpr rows]
  exact (abs_le.mp (ctr.total budget length)).2

theorem low_slack (tests : ∀ i ∈ T, C.Tested r (events i)) (budget : C.Budget D)
    (i : ℕ) : -(loss r K * χ.budget D) ≤ slack b T events r i := by
  unfold slack
  split
  · next hi => exact (tests i hi).slack budget le_rfl
  · exact neg_nonpos.mpr (mul_nonneg loss_nonneg budget.nonneg)

theorem bit_count (hm : 1 ≤ m) (rows : T ⊆ range n) (hn : n ≤ m)
    (minimal : ∀ a < l, 2^a ≤ T.card) : (2 : K)^l ≤ 2 * (m : K) := by
  have h : T.card ≤ m := (card_le_card rows).trans ((card_range n).le.trans hn)
  cases l with
  | zero =>
    rw [pow_zero]
    exact_mod_cast (by omega : 1 ≤ 2*m)
  | succ l =>
    rw [pow_succ,mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast ((minimal l (by omega)).trans h))
      (by norm_num)

end Controls

/-! The remaining Walsh statements use the rational coefficients
of ColorPerturb. A palette of arbitrary positive integral multiplicity
becomes a rational coloring by Coloring.ofMulti. -/
namespace Moments

open Theory.ColorOrder Theory.ColorPerturb Controls

variable {χ : Coloring V α ℚ} {b : Triangle χ} {C : Controls b}
  {r p D : ℕ} {u : α → Point r Mask} {X Y Z : Point r Mask}
  {S J : Finset (Fin r)} {σ : Fin r → ℚ}

def proper (S : Finset (Fin r)) := (S.powerset.erase ∅).erase S

theorem proper_mem (h : J ∈ proper S) : J.Nonempty ∧ J ⊂ S := by
  obtain ⟨hne,h⟩ := mem_erase.mp h
  obtain ⟨hn,hj⟩ := mem_erase.mp h
  exact ⟨nonempty_iff_ne_empty.mpr hn,Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hj,hne⟩⟩

theorem proper_size (S : Finset (Fin r)) : ((proper S).card : ℚ) ≤ 2^S.card - 1 := by
  have h0 : ∅ ∈ S.powerset := mem_powerset.mpr (empty_subset _)
  have h := Nat.add_le_add_right (card_le_card (erase_subset S (S.powerset.erase ∅))) 1
  rw [card_erase_add_one h0,card_powerset] at h
  rw [le_sub_iff_add_le]
  exact_mod_cast h

def event (b : Triangle χ) (S : Finset (Fin r)) (f : α → Fin r → ℚ) :=
  b.B.filter fun x => ∀ a ∈ S, f x a = 1

def integrate (b : Triangle χ) (S : Finset (Fin r)) (f : α → Fin r → ℚ) :=
  ∑ x ∈ b.B, χ.w x * ∏ a ∈ S, f x a

def moment (b : Triangle χ) (u : α → Point r Mask) (Z : Point r Mask) :=
  ∑ x ∈ b.B, χ.w x * parity Z (u x)

section
omit [Fintype α] [DecidableEq α]

/-- Inclusion-exclusion with signs, integrated on B. -/
theorem expand (b : Triangle χ) (nonempty : S.Nonempty) (f : α → Fin r → ℚ)
    (sgn : ∀ x a, f x a = 1 ∨ f x a = -1) :
    2^S.card * χ.mass (event b S f) =
      1 + integrate b S f + ∑ J ∈ proper S, integrate b J f := by
  have loc (x : α) :
      (∏ i ∈ S, (1 + f x i)) = if ∀ i ∈ S, f x i = 1 then (2:ℚ)^S.card else 0 := by
    split
    · next h =>
      rw [← prod_const]
      exact prod_congr rfl fun i hi => by rw [h i hi]; norm_num
    · next h =>
      push Not at h
      obtain ⟨i,hi,hf⟩ := h
      exact prod_eq_zero hi (by rw [(sgn x i).resolve_left hf]; norm_num)
  have e0 : ∅ ∈ S.powerset := mem_powerset.mpr (empty_subset _)
  have e1 : S ∈ S.powerset.erase ∅ :=
    mem_erase.mpr ⟨nonempty.ne_empty,mem_powerset.mpr (subset_refl _)⟩
  have empty : integrate b (∅ : Finset (Fin r)) f = 1 := by
    simpa [integrate] using χ.unit b.w
  calc
    _ = ∑ x ∈ b.B, χ.w x * ∏ a ∈ S, (1 + f x a) := by
      rw [event, Coloring.mass,sum_filter,mul_sum]
      exact sum_congr rfl fun x _ => by rw [loc]; split <;> ring
    _ = ∑ J ∈ S.powerset, integrate b J f := by
      simp_rw [prod_one_add,mul_sum]
      rw [sum_comm]
      rfl
    _ = _ := by
      rw [← add_sum_erase _ _ e0, ← add_sum_erase _ _ e1,empty,add_assoc]
      rfl

end

def restrict (Z : Point r Mask) (J : Finset (Fin r)) : Point r Mask :=
  fun a => if a ∈ J then Z a else ∅

theorem support_restrict (sub : J ⊆ support Z) : support (restrict Z J) = J := by
  ext i
  by_cases h : i ∈ J
  · simp [support,restrict,h,(mem_filter.mp (sub h)).2]
  · simp [support,restrict,h]

theorem restrict_all (Z : Point r Mask) : restrict Z (support Z) = Z := by
  funext a
  by_cases h : Z a = ∅ <;> simp [support,restrict,h]

def signed (u : α → Point r Mask) (Z : Point r Mask) (σ : Fin r → ℚ)
    (x : α) (i : Fin r) := σ i * w (Z i) (u x i)

def ordinary (b : Triangle χ) (u : α → Point r Mask) (Z : Point r Mask) (σ : Fin r → ℚ) :=
  event b (support Z) (signed u Z σ)

def Signs (σ : Fin r → ℚ) := ∀ i, σ i = 1 ∨ σ i = -1

theorem Signs.abs (h : Signs σ) (J : Finset (Fin r)) : |∏ i ∈ J, σ i| = 1 := by
  rw [abs_prod]
  exact prod_eq_one fun i _ => by rcases h i with e | e <;> simp [e]

section
omit [Fintype α] [DecidableEq α]

theorem integral_signed (b : Triangle χ) (u : α → Point r Mask) (Z : Point r Mask)
    (σ : Fin r → ℚ) (J : Finset (Fin r)) :
    integrate b J (signed u Z σ) =
      (∏ i ∈ J, σ i) * moment b u (restrict Z J) := by
  rw [integrate,moment,mul_sum]
  apply sum_congr rfl
  intro x _
  have e : parity (restrict Z J) (u x) = ∏ i ∈ J, w (Z i) (u x i) := by
    calc
      _ = ∏ i, if i ∈ J then w (Z i) (u x i) else 1 := by
        apply prod_congr rfl
        intro i _
        by_cases hi : i ∈ J
        · simp [restrict,hi]
        · simp [restrict,hi,w]
      _ = _ := by rw [← prod_filter,filter_mem_eq_inter,univ_inter]
  simp only [e,signed,prod_mul_distrib]
  ring

theorem ordinary_error (hs : (support Z).Nonempty) (sgn : Signs σ)
    {B : ℚ} (nn : 0 ≤ B)
    (lower : ∀ J ∈ proper (support Z), |moment b u (restrict Z J)| ≤ B) :
    |(2:ℚ)^(support Z).card * χ.mass (ordinary b u Z σ) - 1 -
        (∏ i ∈ support Z, σ i) * moment b u Z| ≤ (2^(support Z).card - 1) * B := by
  have e := expand b hs (signed u Z σ) (by
    intro x a
    rcases sgn a with h | h <;> rcases w_sign (Z a) (u x a) with g | g <;>
      norm_num [signed,h,g])
  rw [ordinary,e,add_sub_right_comm,add_sub_cancel_left,
    integral_signed b u Z σ (support Z),restrict_all,add_sub_cancel_left]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (proper_size _) nn)
  rw [← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro J hJ
  rw [integral_signed,abs_mul,sgn.abs,one_mul]
  exact lower J hJ

end

end Moments

namespace Moments

open Theory.ColorOrder Theory.ColorPerturb Controls

variable {χ : Coloring V α ℚ} {b : Triangle χ} {C : Controls b}
  {r p D : ℕ} {u : α → Point r Mask} {X Y Z : Point r Mask}
  {S J : Finset (Fin r)} {σ : Fin r → ℚ}

def flipAt (a i : Fin r) : ℚ := if i = a then -1 else 1

theorem flip_prod {a : Fin r} (ha : a ∈ S) : ∏ i ∈ S, flipAt a i = -1 := by
  simp [flipAt,ha]

theorem signs_flip (a : Fin r) : Signs (flipAt a) := by
  intro i
  by_cases hi : i = a <;> simp [flipAt,hi]

/-- A discarded tuple has a pair of tests, with one axis reversed,
and has the same certificates on all proper nonempty supports. -/
inductive Discarded (C : Controls b) (u : α → Point r Mask) : Point r Mask → Prop
  | pair {Z : Point r Mask} {a : Fin r} :
      a ∈ support Z →
      C.Tested (support Z).card (ordinary b u Z (fun _ => 1)) →
      C.Tested (support Z).card (ordinary b u Z (flipAt a)) →
      (∀ J ∈ proper (support Z), Discarded C u (restrict Z J)) →
      Discarded C u Z

def H (r : ℕ) : ℕ → ℚ
  | 0 => 0
  | p+1 => 2^(p+1) * loss r ℚ + (2^(p+1) - 1) * H r p

theorem H_nonneg (r p : ℕ) : 0 ≤ H r p := by
  induction p with
  | zero => rw [H]
  | succ p ih =>
    rw [H]
    exact add_nonneg (mul_nonneg (pow_pos (by norm_num) _).le loss_nonneg)
      (mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) ih)

theorem support_size (Z : Point r Mask) : (support Z).card ≤ r :=
  (card_le_univ _).trans (Fintype.card_fin _).le

theorem Discarded.error (budget : C.Budget D) (cert : Discarded C u Z)
    (hp : (support Z).card ≤ p) :
    |moment b u Z| ≤ H r p * χ.budget D := by
  induction p generalizing Z with
  | zero =>
    obtain ⟨ha,_,_,_⟩ := cert
    exact (not_lt_of_ge hp (card_pos.mpr ⟨_,ha⟩)).elim
  | succ p ih =>
    cases cert with
    | @pair Z a ha pos neg lower =>
      have sub (J) (hJ : J ∈ proper (support Z)) :
          |moment b u (restrict Z J)| ≤ H r p * χ.budget D := by
        have lt := (proper_mem hJ).2
        apply ih (lower J hJ)
        rw [support_restrict lt.1]
        exact Nat.le_of_lt_succ ((card_lt_card lt).trans_le hp)
      have scale : (0 : ℚ) < 2^(support Z).card := pow_pos (by norm_num) _
      have nn := mul_nonneg (H_nonneg r p) budget.nonneg
      have one := ordinary_error ⟨a,ha⟩ (show Signs (r := r) (fun _ => 1) from
        fun _ => Or.inl rfl) nn sub
      have two := ordinary_error ⟨a,ha⟩ (signs_flip a) nn sub
      rw [prod_const_one, one_mul] at one
      rw [flip_prod ha,neg_one_mul] at two
      have lo := mul_le_mul_of_nonneg_left (pos.slack budget (support_size Z)) scale.le
      have hi := mul_le_mul_of_nonneg_left (neg.slack budget (support_size Z)) scale.le
      rw [mul_sub,mul_div_cancel₀ _ scale.ne'] at lo hi
      have exp : (2:ℚ)^(support Z).card ≤ 2^(p+1) := pow_le_pow_right₀ (by norm_num) hp
      have ea := mul_le_mul_of_nonneg_right exp (mul_nonneg (loss_nonneg (r := r)) budget.nonneg)
      have eb := mul_le_mul_of_nonneg_right exp nn
      rw [H,abs_le]
      constructor <;> linarith only [lo,hi,ea,eb,(abs_le.mp one).2,(abs_le.mp two).2]

/-- A retained full-support tuple does not itself need a pair of tests. -/
def Ordinary (C : Controls b) (u : α → Point r Mask) (Z : Point r Mask) :=
  support Z = univ ∧ ∀ J ∈ proper (support Z), Discarded C u (restrict Z J)

def readingLoss (r : ℕ) : ℚ := (2^r - 1) * H r r + 2 * 2^r

theorem reading_nonneg (r : ℕ) : 0 ≤ readingLoss r :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (H_nonneg r r))
    (mul_nonneg (by norm_num) (pow_pos (by norm_num) _).le)

theorem Ordinary.error (cert : Ordinary C u Z) (budget : C.Budget D)
    (hr : 0 < r) (sgn : Signs σ) :
    |(2:ℚ)^r * χ.mass (ordinary b u Z σ) - 1 - (∏ i, σ i) * moment b u Z| ≤
      ((2^r - 1) * H r r) * χ.budget D := by
  have nz : (support Z).Nonempty := ⟨⟨0,hr⟩,by rw [cert.1]; exact mem_univ _⟩
  have g := ordinary_error nz sgn (mul_nonneg (H_nonneg r r) budget.nonneg)
    (fun J h => (cert.2 J h).error budget (support_size _))
  rw [cert.1,card_univ,Fintype.card_fin,← mul_assoc] at g
  exact g

/-- The ordinary intersection is computed by a signal. Its accuracy
includes both omitted moments and the common exceptional set. -/
def Reading (C : Controls b) (r : ℕ) (s : Signal b) (x : ℚ) :=
  ∃ (u : α → Point r Mask) (Z : Point r Mask) (σ : Fin r → ℚ),
    Ordinary C u Z ∧ Signs σ ∧ C.Reads s (ordinary b u Z σ) ∧ x = (∏ i, σ i) * moment b u Z

theorem Reading.error {s : Signal b} {x : ℚ} (readout : Reading C r s x)
    (budget : C.Budget D) (hr : 0 < r) :
    |(2:ℚ)^r * s.size - 1 - x| ≤ readingLoss r * χ.budget D := by
  obtain ⟨u,Z,σ,cert,sgn,t,rfl⟩ := readout
  have g := abs_le.mp (cert.error budget hr sgn)
  have v := abs_le.mp (t.error.trans budget.exceptional)
  have a : (0:ℚ) ≤ 2^r := (pow_pos (by norm_num) _).le
  have l := mul_le_mul_of_nonneg_left v.1 a
  have h := mul_le_mul_of_nonneg_left v.2 a
  rw [readingLoss,abs_le]
  constructor <;> linarith only [g.1,g.2,l,h]

end Moments

namespace Moments

open Theory.ColorOrder Theory.ColorPerturb Controls

variable {χ : Coloring V α ℚ} {b : Triangle χ} {C : Controls b}
  {r p D : ℕ} {u : α → Point r Mask} {X Y Z : Point r Mask}
  {J : Finset (Fin r)} {keep : Finset (Point r Mask)}

def factors (u : α → Point r Mask) (X Y : Point r Mask) (x : α) (a : Fin r) :=
  test (X a) (Y a) (u x a)

section
omit [DecidableEq α] [Fintype α]

theorem partial_sum (b : Triangle χ) (u : α → Point r Mask)
    (box : Boxes X Y) (J : Finset (Fin r)) :
    integrate b J (factors u X Y) =
      ∑ Z ∈ Fintype.piFinset (onAxes X Y J), partRow X Y J Z * moment b u Z := by
  simp only [integrate,factors,projected_expansion box,mul_sum,moment]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem full_sum (b : Triangle χ) (u : α → Point r Mask) (box : Boxes X Y) :
    integrate b univ (factors u X Y) =
      ∑ Z ∈ grid X Y, row X Y Z * moment b u Z := by
  change (∑ x ∈ b.B, χ.w x * fullTest X Y (u x)) = _
  simp only [full_expansion box,mul_sum,moment]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end

theorem partial_mass (box : Boxes X Y) (J : Finset (Fin r)) :
    (∑ Z ∈ Fintype.piFinset (onAxes X Y J), |partRow X Y J Z|) ≤ 3^J.card := by
  let val (a : Fin r) (S : Mask) := |if a ∈ J then coeff (X a) (Y a) S else 1|
  have step (a : Fin r) :
      (∑ S ∈ onAxes X Y J a, val a S) ≤ if a ∈ J then 3 else 1 := by
    by_cases ha : a ∈ J
    · simpa [val,onAxes,ha] using mass_le (box a)
    · simp [val,onAxes,ha]
  calc
    _ = ∏ i, ∑ S ∈ onAxes X Y J i, val i S := by
      rw [prod_univ_sum]
      simp only [partRow,abs_prod,val]
    _ ≤ ∏ i, if i ∈ J then (3 : ℚ) else 1 :=
      prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (fun i _ => step i)
    _ = _ := by rw [← prod_filter,filter_mem_eq_inter,univ_inter,prod_const]

theorem coefficient_cost (hr : 0 < r) :
    (3:ℚ)^r + ∑ J ∈ proper (univ : Finset (Fin r)), (3:ℚ)^J.card = 4^r - 1 := by
  let S := (univ : Finset (Fin r))
  have ne : S.Nonempty := ⟨⟨0,hr⟩,mem_univ _⟩
  have e0 : ∅ ∈ S.powerset := mem_powerset.mpr (empty_subset _)
  have e1 : S ∈ S.powerset.erase ∅ :=
    mem_erase.mpr ⟨ne.ne_empty,mem_powerset.mpr (subset_refl _)⟩
  have e : (4:ℚ)^r = ∑ J ∈ S.powerset, (3:ℚ)^J.card := by
    have k := prod_one_add (f := fun _ => (3:ℚ)) S
    simpa [S,show (1:ℚ)+3=4 by norm_num] using k
  rw [← add_sum_erase _ _ e0,← add_sum_erase _ _ e1,card_empty,pow_zero,
    show S.card = r by simp [S]] at e
  change _ + ∑ J ∈ (S.powerset.erase ∅).erase S, (3:ℚ)^J.card = _
  linarith only [e]

/-- The retained mask set and the tests on all omitted nonconstant tuples.
No condition on how close a discarded moment is to zero appears here. -/
structure Projection (C : Controls b) (u : α → Point r Mask) (X Y : Point r Mask)
    (keep : Finset (Point r Mask)) : Prop where
  boxes : Boxes X Y
  sub : keep ⊆ grid X Y
  lower : ∀ J ∈ proper (univ : Finset (Fin r)), ∀ Z ∈ Fintype.piFinset (onAxes X Y J),
    Discarded C u Z
  omitted : ∀ Z ∈ grid X Y \ keep, Discarded C u Z

namespace Projection

variable (cert : Projection C u X Y keep) (budget : C.Budget D)

include cert budget

theorem partial_error {J : Finset (Fin r)} (hJ : J ∈ proper (univ : Finset (Fin r))) :
    |integrate b J (factors u X Y)| ≤ 3^J.card * (H r r * χ.budget D) := by
  rw [partial_sum b u cert.boxes J]
  exact Theory.ColorStability.discarded (partial_mass cert.boxes J)
    (fun Z hz => (cert.lower J hJ Z hz).error budget (support_size _))
    (mul_nonneg (H_nonneg r r) budget.nonneg)

theorem full_error :
    |integrate b univ (factors u X Y) - ∑ Z ∈ keep, row X Y Z * moment b u Z| ≤
      3^r * (H r r * χ.budget D) := by
  rw [full_sum b u cert.boxes,← sum_sdiff_eq_sub cert.sub]
  have m := (sum_le_sum_of_subset_of_nonneg (sdiff_subset (s := grid X Y) (t := keep))
    (fun Z _ _ => abs_nonneg (row X Y Z))).trans (row_mass cert.boxes)
  exact Theory.ColorStability.discarded m
    (fun Z hz => (cert.omitted Z hz).error budget (support_size _))
    (mul_nonneg (H_nonneg r r) budget.nonneg)

theorem error (hr : 0 < r) :
    |(2:ℚ)^r * (χ.mass (ColorPerturb.rectangle b.B u X Y) - 1 / 2^r) -
        ∑ Z ∈ keep, row X Y Z * moment b u Z| ≤
      ((4^r - 1) * H r r) * χ.budget D := by
  let S := (univ : Finset (Fin r))
  have ne : S.Nonempty := ⟨⟨0,hr⟩,mem_univ _⟩
  have eq := expand b ne (factors u X Y) (fun _ _ => test_sign _ _ _)
  have id : event b S (factors u X Y) = ColorPerturb.rectangle b.B u X Y := by
    ext x
    simp [S,event,ColorPerturb.rectangle,factors]
  rw [id,show S.card = r by simp [S]] at eq
  have parts : |∑ J ∈ proper S, integrate b J (factors u X Y)| ≤
      (∑ J ∈ proper S, (3:ℚ)^J.card) * (H r r * χ.budget D) := by
    rw [sum_mul]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ h => cert.partial_error budget h)
  rw [mul_sub,mul_div_cancel₀ _ (pow_pos (by norm_num : (0:ℚ) < 2) r).ne',
    eq,← coefficient_cost hr,mul_assoc,add_mul]
  have a := cert.full_error budget
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp a).1,(abs_le.mp a).2,
    (abs_le.mp parts).1,(abs_le.mp parts).2]

end Projection

end Moments

/-! Unscaled row costs. The only normalization is color mass. -/

namespace Moments

open Theory.ColorOrder Theory.ColorPerturb Controls

variable {χ : Coloring V α ℚ} {b : Triangle χ} {C : Controls b}
  {r D : ℕ} {P : Signal b} {E : Finset α} {x y e : ℚ}

def interiorLoss (r : ℕ) : ℚ := (4^r - 1) * H r r

def boundaryLoss (r : ℕ) : ℚ := 3 * readingLoss r + 2^r * (10 * r + 16)

def rowLoss (r : ℕ) : ℚ := interiorLoss r + boundaryLoss r

def firstLoss (r : ℕ) : ℚ := readingLoss r + 2^r * (10 * r + 4)

def lastLoss (r : ℕ) : ℚ := readingLoss r + 2^r * (10 * r + 22)

theorem interior_nonneg (r : ℕ) : 0 ≤ interiorLoss r :=
  mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (H_nonneg r r)

theorem boundary_nonneg (r : ℕ) : 0 ≤ boundaryLoss r :=
  add_nonneg (mul_nonneg (by norm_num) (reading_nonneg r)) (mul_nonneg
    (pow_pos (by norm_num) _).le
    (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (by norm_num)))

theorem row_nonneg (r : ℕ) : 0 ≤ rowLoss r := add_nonneg (interior_nonneg r) (boundary_nonneg r)

/-- A within-group row identifies the retained linear form with its
evaluation on the moments. The overall sign is unrestricted. -/
def Interior (C : Controls b) (r : ℕ) (E : Finset α) (e : ℚ) :=
  C.Tested r E ∧ ∃ (u : α → Point r Mask) (X Y : Point r Mask) (keep : Finset (Point r Mask)),
    E = ColorPerturb.rectangle b.B u X Y ∧ Projection C u X Y keep ∧
    |e| = |∑ Z ∈ keep, row X Y Z * moment b u Z|

theorem Interior.error (rec : Interior C r E e) (budget : C.Budget D) (hr : 0 < r) :
    |e| ≤ (2:ℚ)^r * |χ.mass E - 1 / 2^r| + interiorLoss r * χ.budget D := by
  obtain ⟨_,u,X,Y,keep,rfl,cert,eq⟩ := rec
  rw [eq]
  let a := (2:ℚ)^r * (χ.mass (ColorPerturb.rectangle b.B u X Y) - 1 / 2^r)
  let d := ∑ Z ∈ keep, row X Y Z * moment b u Z
  have h : |d| ≤ |a| + |a-d| := by
    have tri := abs_sub_le d a 0
    rw [sub_zero,sub_zero,abs_sub_comm d a,add_comm] at tri
    exact tri
  have ok := cert.error budget hr
  unfold a at h
  rw [abs_mul,abs_of_nonneg (pow_pos (by norm_num : (0:ℚ) < 2) r).le] at h
  exact h.trans (add_le_add le_rfl ok)

def Boundary (C : Controls b) (r : ℕ) (e : ℚ) :=
  ∃ (old new fixed left right : Signal b) (x y : ℚ), Reading C r old x ∧
    Reading C r new y ∧ fixed.Prescribed r (1 / 2^r) ∧ left.Add new fixed ∧
    right.Add old old ∧ left.Copy right ∧ |e| = |y-2*x|

/-- Each comparison of two additions has an absolute error at most 14δ.
The dyadic threshold contributes another (10r+2)δ. -/
theorem Boundary.error (rec : Boundary C r e) (budget : C.Budget D) (hr : 0 < r) :
    |e| ≤ boundaryLoss r * χ.budget D := by
  obtain ⟨old,new,fixed,left,right,x,y,a,d,f,l,q,copy,eq⟩ := rec
  have u := abs_le.mp (a.error budget hr)
  have v := abs_le.mp (d.error budget hr)
  have ef := abs_le.mp f.error
  have el := abs_le.mp l.error
  have er := abs_le.mp q.error
  have ec := abs_le.mp copy.error
  have lift : (10 * (r : ℚ) + 16) * χ.δ ≤ (10 * r + 16) * χ.budget D :=
    mul_le_mul_of_nonneg_left budget.delta
      (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (by norm_num))
  have h : |new.size + 1 / 2^r - 2 * old.size| ≤ (10 * r + 16 : ℚ) * χ.budget D := by
    rw [abs_le]
    constructor <;> linarith only [ef.1,ef.2,el.1,el.2,er.1,er.2,ec.1,ec.2,lift]
  have w : (0:ℚ) < 2^r := pow_pos (by norm_num) _
  have lo := mul_le_mul_of_nonneg_left (abs_le.mp h).1 w.le
  have hi := mul_le_mul_of_nonneg_left (abs_le.mp h).2 w.le
  rw [mul_sub,mul_add,mul_div_cancel₀ _ w.ne'] at lo hi
  rw [eq,abs_le,boundaryLoss]
  constructor <;> linarith only [u.1,u.2,v.1,v.2,lo,hi]

def Initial (C : Controls b) (r : ℕ) (P : Signal b) (x : ℚ) :=
  ∃ h fixed, Reading C r h x ∧ fixed.Prescribed r (1 / 2^r) ∧
    (Nonempty (Split h fixed P) ∨ Nonempty (Split h P fixed))

theorem Initial.error (rec : Initial C r P x) (budget : C.Budget D) (hr : 0 < r) :
    |(2:ℚ)^r * P.size - x| ≤ firstLoss r * χ.budget D := by
  obtain ⟨h,fixed,a,f,split⟩ := rec
  have u := abs_le.mp (a.error budget hr)
  have ef := abs_le.mp f.error
  have lift : (10 * (r : ℚ) + 4) * χ.δ ≤ (10 * r + 4) * χ.budget D :=
    mul_le_mul_of_nonneg_left budget.delta
      (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (by norm_num))
  have g : |h.size - 1 / 2^r - P.size| ≤ (10 * r + 4 : ℚ) * χ.budget D := by
    rcases split with s | s <;> obtain ⟨t⟩ := s <;> have k := abs_le.mp t.error <;>
      rw [abs_le] <;> constructor <;> linarith only [k.1,k.2,ef.1,ef.2,lift]
  have w : (0:ℚ) < 2^r := pow_pos (by norm_num) _
  have lo := mul_le_mul_of_nonneg_left (abs_le.mp g).1 w.le
  have hi := mul_le_mul_of_nonneg_left (abs_le.mp g).2 w.le
  rw [mul_sub,mul_sub,mul_div_cancel₀ _ w.ne'] at lo hi
  rw [abs_le,firstLoss]
  constructor <;> linarith only [u.1,u.2,lo,hi]

def Terminal (C : Controls b) (r : ℕ) (x : ℚ) :=
  ∃ h, Reading C r h x ∧ h.Prescribed (r+2) (5 / 2^(r+2))

theorem Terminal.error (rec : Terminal C r x) (budget : C.Budget D) (hr : 0 < r) :
    |x - 1 / 4| ≤ lastLoss r * χ.budget D := by
  obtain ⟨h,a,f⟩ := rec
  have u := abs_le.mp (a.error budget hr)
  have lift : (10 * ((r+2 : ℕ) : ℚ) + 2) * χ.δ ≤ (10 * r + 22) * χ.budget D := by
    apply le_trans (mul_le_mul_of_nonneg_left budget.delta
      (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (by norm_num)))
    rw [Nat.cast_add,Nat.cast_ofNat]
    exact le_of_eq (by ring)
  have w : (0:ℚ) < 2^r := pow_pos (by norm_num) _
  have v := abs_le.mp (f.error.trans lift)
  have lo := mul_le_mul_of_nonneg_left v.1 w.le
  have hi := mul_le_mul_of_nonneg_left v.2 w.le
  have pow : (2:ℚ)^r * (5 / 2^(r+2)) = 5/4 := by
    rw [pow_add,← div_div,← mul_div_assoc,mul_div_cancel₀ _ w.ne']
    norm_num
  rw [mul_sub,pow] at lo hi
  rw [abs_le,lastLoss]
  constructor <;> linarith only [u.1,u.2,lo,hi]

end Moments

open Theory.ColorStability
open Controls Moments

section Program

variable {χ : Coloring V α ℚ} {b : Triangle χ} {C : Controls b}
  {r l n m D : ℕ} {L : ℕ → ℕ → ℚ} {c : ℕ → ℚ}

/-- Input data for the unscaled estimate. The n rows are numbered from
0 to n-1, with n+1 retained coordinates. The graph-to-row identifications
in Interior and Boundary are explicit. Interior rows have a single test
each and the step subset is T. -/
structure Program (C : Controls b) (r l n m D : ℕ) (L : ℕ → ℕ → ℚ) (c : ℕ → ℚ) where
  axes : 0 < r
  size : 1 ≤ m
  count : n ≤ m
  budget : C.Budget D
  length : l ≤ D
  T : Finset ℕ
  events : ℕ → Finset α
  rows : T ⊆ range n
  minimal : ∀ j < l, 2^j ≤ T.card
  counter : C.Counter T events r l
  within : ∀ i ∈ T, Interior C r (events i) (residual L c i)
  between : ∀ i < n, i ∉ T → Boundary C r (residual L c i)

def rowFactor (r : ℕ) : ℚ := 2^r * (2 * (10 * r + 34) + 2 * loss r ℚ) + rowLoss r

namespace Program

variable (A : Program C r l n m D L c)

theorem slack_lower (i : ℕ) :
    -(loss r ℚ * χ.budget D) ≤ slack b A.T A.events r i :=
  low_slack (fun j hj => (A.within j hj).1) A.budget _

theorem row_error (i : ℕ) (hi : i < n) :
    |residual L c i| ≤ 2^r * |slack b A.T A.events r i| + rowLoss r * χ.budget D := by
  unfold slack
  by_cases h : i ∈ A.T
  · rw [ite_eq_left h]
    exact ((A.within i h).error A.budget A.axes).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (boundary_nonneg r)) A.budget.nonneg))
  · rw [ite_eq_right h,abs_zero,mul_zero,zero_add]
    exact ((A.between i hi h).error A.budget A.axes).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (interior_nonneg r)) A.budget.nonneg)

include A

/-- The absolute residual sum costs at most C_r m D δ. Neither the
number of incident edges at tests nor the scaled diagonal entries enter
the estimate. -/
theorem residuals :
    (∑ i ∈ range n, |residual L c i|) ≤ rowFactor r * m * χ.budget D := by
  have q := sum_slack A.counter A.budget A.length A.rows
  have nn : 0 ≤ loss r ℚ * χ.budget D := mul_nonneg loss_nonneg A.budget.nonneg
  have nn' : 0 ≤ rowLoss r * χ.budget D := mul_nonneg (row_nonneg _) A.budget.nonneg
  have nn'' : 0 ≤ ((10 * r + 34 : ℚ) * χ.budget D) := mul_nonneg
    (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (by norm_num)) A.budget.nonneg
  have pos : (0 : ℚ) ≤ 2^r := (pow_pos (by norm_num) _).le
  have h := residual_budget (z := fun _ => loss r ℚ * χ.budget D)
    (b := fun _ => rowLoss r * χ.budget D)
    (fun i _ => A.slack_lower i) q pos A.row_error
  simp only [sum_const,nsmul_eq_mul,card_range,abs_of_nonneg nn] at h
  have size : (n : ℚ) ≤ m := Nat.cast_le.mpr A.count
  have s := mul_le_mul_of_nonneg_right (bit_count A.size A.rows A.count A.minimal) nn''
  have z := mul_le_mul_of_nonneg_right size nn
  have e := mul_le_mul_of_nonneg_right size nn'
  apply h.trans
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add s (mul_le_mul_of_nonneg_left z (by norm_num : (0 : ℚ) ≤ 2))) pos) e)
  exact le_of_eq (by unfold rowFactor; ring)

end Program

end Program

/-! A weighted version of the sharp final chain loss of PaletteLoss. -/

namespace Split

private def hit (S : Finset α) (x : α) : ℕ := if x ∈ S then 1 else 0

omit [Fintype α] in
private theorem two {S T : Finset α} (h : Disjoint S T) (x : α) :
    hit S x + hit T x ≤ 1 := by
  by_cases hx : x ∈ S
  · simp [hit,hx,disjoint_left.mp h hx]
  · simp [hit,hx]
    split <;> omega

variable (g : Split h i j)

omit [Fintype α] in
private theorem local_count (copy : j.Comp i) (x : α) :
    hit h.U x + 2 * hit (i.t.A \ b.B) x + hit j.t.B x + hit j.t.C x +
      hit (χ.atV g.m.y) x + hit (χ.atV g.z) x + hit b.A x + hit b.B x + hit b.C x ≤ 3 := by
  by_cases hb : x ∈ b.B
  · have u := two (show Disjoint h.t.A (χ.atV g.z) from
      (show Disjoint (χ.atV g.z) h.t.A from g.zx).symm) x
    have v := two g.m.dy x
    have a : x ∉ b.A := disjoint_right.mp b.xw hb
    have c : x ∉ b.C := disjoint_left.mp b.wd hb
    have w : x ∉ j.t.B := disjoint_right.mp j.wb hb
    simp [hit,Signal.U,hb,a,c,w] at u v ⊢
    simp only [Triangle.A,Triangle.C] at u v ⊢
    omega
  by_cases hx : x ∈ i.t.A
  · have a : x ∉ b.A := disjoint_left.mp i.xa hx
    have w : x ∉ j.t.B := disjoint_right.mp copy hx
    have y : x ∉ χ.atV g.m.y := disjoint_left.mp g.xy hx
    have zz : x ∉ χ.atV g.z := disjoint_left.mp g.xz hx
    have d := two j.dc x
    simp [hit,Signal.U,hb,hx,a,w,y,zz] at d ⊢
    simp only [Triangle.C] at d ⊢
    omega
  · have a := two b.xd x
    have d := two j.t.wd x
    have v := two g.yz x
    simp [hit,Signal.U,hb,hx] at a d v ⊢
    simp only [Triangle.A,Triangle.B,Triangle.C] at a d v ⊢
    omega

private theorem weighted (χ : Coloring V α K) (S : Finset α) :
    (∑ x, χ.w x * (hit S x : K)) = χ.mass S := by
  simp [hit,mul_ite,sum_ite_mem,Coloring.mass]

include g in
theorem one_step (copy : j.Comp i) : h.size ≤ 2 * i.size + 3 * χ.δ := by
  have bound := sum_le_sum (s := univ) fun x _ =>
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (g.local_count copy x)) (χ.nonneg x)
  have e (a b : K) : a * (2 * b) = 2 * (a * b) := mul_left_comm a 2 b
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,mul_add,e,sum_add_distrib,← mul_sum,
    weighted,Triangle.A,Triangle.B,Triangle.C,χ.vertex] at bound
  rw [← sum_mul] at bound
  have q : i.size + χ.mass (i.t.A \ b.B) = 1 :=
    (sum_inter_add_sum_sdiff i.t.A b.B χ.w).trans (χ.vertex i.t.x)
  unfold Coloring.δ Signal.size
  unfold Signal.size at q
  change χ.mass h.U + 2 * χ.mass (i.t.A \ b.B) + 1 + 1 + 1 + 1 + 1 + 1 + 1 ≤
    χ.mass univ * 3 at bound
  linarith only [bound,q]

end Split

theorem Signal.Half.sharp (f : h.Half i) : h.size ≤ 2 * i.size + 3 * χ.δ := by
  obtain ⟨j,⟨g⟩,e⟩ := f
  exact g.one_step e.2

theorem chain (P : ℕ → Signal b) {R : ℕ}
    (halves : ∀ j < R, (P j).Half (P (j+1))) (empty : (P R).Empty) :
    (P 0).size ≤ 3 * (2^R - 1) * χ.δ := by
  have aux (j : ℕ) (hj : j ≤ R) :
      (P 0).size + 3 * χ.δ ≤ 2^j * ((P j).size + 3 * χ.δ) := by
    induction j with
    | zero => simp
    | succ j ih =>
      apply (ih (by omega)).trans
      rw [pow_succ,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (pow_pos (by norm_num) _).le
      linarith only [(halves j hj).sharp]
  have result := aux R le_rfl
  rw [empty.zero] at result
  linarith only [result]

/-- The finite multiplier of δ in the initial error, before dividing
by 2^(r+R). It depends on the controls through D linearly. -/
def priceLoss (r m D : ℕ) : ℚ :=
  firstLoss r * D + 4 * (rowFactor r * m * D) + lastLoss r * D

/-- Quantitative transfer through the actual final split chain.
The homogeneous system, growth and small earlier coefficients are
inputs. The unscaled error budget and the halving inequality are derived. -/
theorem Program.price {χ : Coloring V α ℚ} {b : Triangle χ} {C : Controls b}
    {r l n m D R : ℕ} {L : ℕ → ℕ → ℚ} {a c : ℕ → ℚ} {σ q : ℚ}
    (A : Program C r l n m D L c) (P : ℕ → Signal b)
    (one : a 0 = 1) (growth : Doubling a n) (small : Small L (1/8) n)
    (leading : ∀ i < n, 3/4 ≤ |L i i|) (exactRows : ∀ i < n, residual L a i = 0)
    (first : Initial C r (P 0) (σ * c 0)) (last : Terminal C r (c n))
    (hs : σ * |a n| = a n) (hq : q = 4 * |a n| * 2^(r+R))
    (halves : ∀ j < R, (P j).Half (P (j+1))) (empty : (P R).Empty) :
    |(2:ℚ)^r * ((P 0).size - 2^R / q)| ≤ priceLoss r m D * χ.δ ∧
      1 / cost r R (priceLoss r m D) ≤ q * χ.δ := by
  have rows := A.residuals
  have start := first.error A.budget A.axes
  have finish := last.error A.budget A.axes
  rw [Coloring.budget, ← mul_assoc] at rows start finish
  rw [show c 0 = ratio a c 0 by simp [ratio,one]] at start
  have lead : ∀ i < n, 5/8 ≤ |L i i| := fun i h => le_trans (by norm_num) (leading i h)
  have pivot := pivot_from_preceding growth (by norm_num) small lead exactRows
  rw [show (5/8 : ℚ) - 1/8 = 1/2 by norm_num] at pivot
  exact quantitative growth small pivot exactRows rows start finish hs hq b.delta_nonneg
    (chain P halves empty)

/-! Canonical score bits and construction of a counter from binary gates. -/

namespace Signal

/-- The order of the exponents in a binary expansion.
An omitted bit keeps the current sum, while a set bit adds the
next piece. The resulting denominator is 2^l. -/
inductive Dyadic : ℕ → ℕ → Signal b → Prop where
  | start {s : Signal b} : s.Empty → Dyadic 0 0 s
  | first {l : ℕ} {s : Signal b} : s.Piece (l+1) → Dyadic 1 (l+1) s
  | skip {m l : ℕ} {s : Signal b} : Dyadic m l s → Dyadic (2*m) (l+1) s
  | take {m l : ℕ} {s i j : Signal b} :
    Dyadic m l i → j.Piece (l+1) → s.Add i j → Dyadic (2*m+1) (l+1) s

omit [Fintype α] [DecidableEq α] in
theorem Dyadic.pieces {m l : ℕ} (d : s.Dyadic m l) :
    s.Pieces l ((m:K) / 2^l) := by
  induction d with
  | start e => simpa using (Pieces.empty e)
  | @first l s f =>
    rw [Nat.cast_one]
    exact Pieces.more (Pieces.singleton f) (by omega)
  | @skip m l s _ ih =>
    rw [Nat.cast_mul,Nat.cast_ofNat,pow_succ',mul_div_mul_left _ _ (by norm_num : (2:K) ≠ 0)]
    exact Pieces.more ih (Nat.le_succ _)
  | @take m l s i j _ unit add ih =>
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,add_div,pow_succ',
      mul_div_mul_left _ _ (by norm_num : (2:K) ≠ 0), ← pow_succ']
    exact Pieces.add ih unit add

end Signal

namespace Controls

variable {C : Controls b} {l m r : ℕ} {T : Finset ℕ} {events : ℕ → Finset α}

theorem bit_sum (hm : m < 2^l) :
    (∑ j ∈ range l, if m.testBit j then 2^j else 0) = m := by
  induction l generalizing m with
  | zero => simp at hm; simp [hm]
  | succ l ih =>
    have half : m / 2 < 2^l := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by
      simpa [pow_succ] using hm)
    have e (j : ℕ) : (if m.testBit (j+1) then 2^(j+1) else 0) =
        2 * (if (m/2).testBit j then 2^j else 0) := by
      rw [Nat.testBit_succ,pow_succ',mul_ite,mul_zero]
    rw [sum_range_succ']
    simp_rw [e, ← mul_sum, ih half,Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h] <;> omega

def score (T : Finset ℕ) (events : ℕ → Finset α) (x : α) :=
  (T.filter fun i => x ∈ events i).card

def scoreBits (b : Triangle χ) (T : Finset ℕ) (events : ℕ → Finset α) (j : ℕ) :=
  b.B.filter fun x => (score T events x).testBit j

omit [Fintype α] in
theorem score_identity (fit : T.card < 2^l) (x : α) (hx : x ∈ b.B) :
    (∑ j ∈ range l, if x ∈ scoreBits b T events j then (2:K)^j else 0) =
      ∑ i ∈ T, if x ∈ events i then (1:K) else 0 := by
  have hm := lt_of_le_of_lt (card_filter_le (s := T) (fun i => x ∈ events i)) fit
  have hi := bit_sum (show score T events x < 2^l from hm)
  calc
    _ = ∑ j ∈ range l, ((if (score T events x).testBit j then 2^j else 0 : ℕ) : K) := by
      apply sum_congr rfl
      intro j _
      cases h : (score T events x).testBit j <;> simp [scoreBits,hx,h]
    _ = _ := by rw [← Nat.cast_sum,hi]; simp [score]

/-- The count identity is automatic when the circuit reads the bits of
the number of passing steps on all good colors. On exceptional colors the
index assignments can be arbitrary. The last comparison uses the binary
expansion of the number of steps with l+r fractional positions. -/
def Counter.ofScore (fit : T.card < 2^l) (wire acc : ℕ → Signal b)
    (sub : ∀ i ∈ T, events i ⊆ b.B)
    (read : ∀ j < l, C.Reads (wire j) (scoreBits b T events j))
    (start : (acc 0).Empty) (step : ∀ j < l, (acc (j+1)).Average (acc j) (wire j))
    {target : Signal b} (built : target.Dyadic T.card (l+r))
    (copy : (acc l).Copy target) : C.Counter T events r l where
  bits := scoreBits b T events
  wire := wire
  acc := acc
  sub := sub
  binary := score_identity fit
  read := read
  start := start
  step := step
  target := by
    refine ⟨target,?_,copy⟩
    rw [div_div,← pow_add,Nat.add_comm r l]
    exact built.pieces

end Controls

/-! Indexed construction of the graph-to-row data.

A slot j has a grid name g j and a tuple Z j. Coordinates on different
grids are distinguished by their names even if the tuples coincide.
The ordering hypotheses are local to within-group rows. -/

namespace Indexed

open Theory.ColorOrder Theory.ColorPerturb

variable {G : Type} {r n : ℕ}

/-- Positions 0,...,n list the retained tuples. Each grid uses its
own sets of bit positions. The step set T excludes all group joins. -/
structure Layout (G : Type) (r n : ℕ) where
  g : ℕ → G
  Z : ℕ → Point r Mask
  ambient : G → Point r Mask
  T : Finset ℕ
  axes : 2 ≤ r
  rows : T ⊆ range n
  distinct : ∀ i ≤ n, ∀ j ≤ n, g i = g j → Z i = Z j → i = j
  full : ∀ j ≤ n, support (Z j) = univ
  inside : ∀ j ≤ n, ∀ a, Z j a ⊆ ambient (g j) a
  same : ∀ i ∈ T, g (i+1) = g i
  privateBits : ∀ i ∈ T, Boxes (Z i) (Z (i+1))
  cutoff : ∀ i ∈ T, ∀ a, 4 * (r:ℚ) ≤ denom (Z i a) (Z (i+1) a)
  earlier : ∀ i ∈ T, ∀ j ≤ n, g j = g i → Z j ∈ grid (Z i) (Z (i+1)) → j ≤ i+1

namespace Layout

variable (M : Layout G r n)

def Fits (g : G) (z : Point r Mask) := ∀ a, z a ⊆ M.ambient g a

def Retained (g : G) (z : Point r Mask) := ∃ j ≤ n, M.g j = g ∧ M.Z j = z

include M in
theorem positive : 0 < r := (by omega : 0 < 2).trans_le M.axes

theorem full_of_retained {g : G} {z : Point r Mask} (h : M.Retained g z) :
    support z = univ := by
  obtain ⟨j,hj,_,rfl⟩ := h
  exact M.full _ hj

theorem fits_step {i : ℕ} (hi : i ∈ M.T) {z : Point r Mask}
    (ok : ∀ a, z a = ∅ ∨ z a ∈ terms (M.Z i a) (M.Z (i+1) a)) :
    M.Fits (M.g i) z := by
  have lt := mem_range.mp (M.rows hi)
  have h := M.inside (i+1) lt
  rw [M.same i hi] at h
  intro a
  rcases ok a with e | e
  · exact e ▸ empty_subset _
  · exact (term_subset e).elim (fun u => u.trans (M.inside _ lt.le _)) (fun u => u.trans (h _))

end Layout

variable {χ : Coloring V α ℚ} {b : Triangle χ} {C : Controls b}
  {M : Layout G r n} {U : G → α → Point r Mask} {g : G} {z : Point r Mask}

/-- Just two threshold tests per omitted nonconstant tuple, without
a recursive condition. -/
def PairsTested (M : Layout G r n) (C : Controls b) (U : G → α → Point r Mask) :=
  ∀ g z, M.Fits g z → (support z).Nonempty → ¬ M.Retained g z →
    ∃ a ∈ support z, C.Tested (support z).card (ordinary b (U g) z (fun _ => 1)) ∧
      C.Tested (support z).card (ordinary b (U g) z (flipAt a))

namespace PairsTested

variable (pairs : PairsTested M C U)

include pairs

theorem discarded (fit : M.Fits g z) (hn : (support z).Nonempty) (miss : ¬ M.Retained g z) :
    Discarded C (U g) z := by
  suffices step : ∀ p, ∀ Z, (support Z).card ≤ p → M.Fits g Z →
      (support Z).Nonempty → ¬ M.Retained g Z → Discarded C (U g) Z from
    step _ _ le_rfl fit hn miss
  intro p
  induction p with
  | zero =>
    intro Z hp _ nz _
    exact (not_lt_of_ge hp (card_pos.mpr nz)).elim
  | succ p ih =>
    intro Z hp f h d
    obtain ⟨a,ha,left,right⟩ := pairs g Z f h d
    refine Discarded.pair ha left right ?_
    intro J hJ
    obtain ⟨ne,strict⟩ := proper_mem hJ
    have e := support_restrict strict.1
    have lt := card_lt_card strict
    apply ih
    · rw [e]
      omega
    · intro i
      by_cases hi : i ∈ J
      · simpa [Moments.restrict,hi] using f i
      · simp [Moments.restrict,hi]
    · rwa [e]
    · intro yes
      have eq := M.full_of_retained yes
      rw [e] at eq
      have a := support_size Z
      rw [eq,card_univ,Fintype.card_fin] at lt
      omega

theorem ordinary_at {j : ℕ} (hj : j ≤ n) : Ordinary C (U (M.g j)) (M.Z j) := by
  refine ⟨M.full j hj,?_⟩
  intro J hJ
  obtain ⟨ne,strict⟩ := proper_mem hJ
  have e := support_restrict strict.1
  apply pairs.discarded
  · intro i
    by_cases hi : i ∈ J
    · simpa [Moments.restrict,hi] using M.inside _ hj i
    · simp [Moments.restrict,hi]
  · rwa [e]
  · intro yes
    have eq := M.full_of_retained yes
    rw [e] at eq
    exact (Finset.ssubset_iff_subset_ne.mp strict).2 (eq.trans (M.full j hj).symm)

end PairsTested

variable [DecidableEq G]

namespace Layout

variable (M : Layout G r n)

/-- The slots among the first i+2 which use the same grid as slot i. -/
def prefixSlots (i : ℕ) := (range (i+2)).filter fun j => M.g j = M.g i

def keep (i : ℕ) := (M.prefixSlots i).image M.Z ∩ grid (M.Z i) (M.Z (i+1))

theorem missing {i : ℕ} (hi : i ∈ M.T) {z : Point r Mask}
    (hz : z ∈ grid (M.Z i) (M.Z (i+1)) \ M.keep i) : ¬ M.Retained (M.g i) z := by
  obtain ⟨inside,omitZ⟩ := mem_sdiff.mp hz
  rintro ⟨j,hj,hg,rfl⟩
  have e := M.earlier i hi j hj hg inside
  exact omitZ (mem_inter.mpr ⟨mem_image.mpr ⟨j,mem_filter.mpr
    ⟨mem_range.mpr (by omega),hg⟩,rfl⟩,inside⟩)

theorem prefix_injective {i : ℕ} (hi : i ∈ M.T) :
    Set.InjOn M.Z (↑(M.prefixSlots i)) := by
  intro j jmem k kmem eq
  obtain ⟨jrange,jg⟩ := mem_filter.mp jmem
  obtain ⟨krange,kg⟩ := mem_filter.mp kmem
  have a := mem_range.mp jrange
  have d := mem_range.mp krange
  have lt := mem_range.mp (M.rows hi)
  exact M.distinct j (by omega) k (by omega) (jg.trans kg.symm) eq

end Layout

theorem PairsTested.projection (pairs : PairsTested M C U) {i : ℕ} (hi : i ∈ M.T) :
    Projection C (U (M.g i)) (M.Z i) (M.Z (i+1)) (M.keep i) := by
  have boxes := M.privateBits i hi
  refine ⟨boxes, inter_subset_right, ?_, ?_⟩
  · intro J hJ Z hZ
    have hj := proper_mem hJ
    have e := projected_support boxes J hZ
    apply pairs.discarded
    · apply M.fits_step hi
      intro a
      have hx := Fintype.mem_piFinset.mp hZ a
      by_cases ha : a ∈ J
      · exact Or.inr (by simpa [onAxes,ha] using hx)
      · exact Or.inl (by simpa [onAxes,ha] using hx)
    · rw [e]; exact hj.1
    · exact fun yes => (Finset.ssubset_iff_subset_ne.mp hj.2).2
        (e.symm.trans (M.full_of_retained yes))
  · intro Z hZ
    have hz := (mem_sdiff.mp hZ).1
    apply pairs.discarded _ _ (M.missing hi hZ)
    · exact M.fits_step hi (fun a => Or.inr (Fintype.mem_piFinset.mp hz a))
    · let a : Fin r := ⟨0,M.positive⟩
      exact ⟨a,mem_filter.mpr ⟨mem_univ _,(boxes.full hz a).ne_empty⟩⟩

end Indexed

namespace Indexed.Layout

open Theory.ColorOrder Theory.ColorPerturb

variable {G : Type} {r n : ℕ} (M : Layout G r n)

def coordinates {χ : Coloring V α ℚ} (b : Triangle χ) (U : G → α → Point r Mask) (j : ℕ) :=
  moment b (U (M.g j)) (M.Z j)

def events {χ : Coloring V α ℚ} (b : Triangle χ) (U : G → α → Point r Mask) (i : ℕ) :=
  ColorPerturb.rectangle b.B (U (M.g i)) (M.Z i) (M.Z (i+1))

variable [DecidableEq G]

/-- The actual unscaled coefficients. Rows outside T are the doubled
boundary conditions. The to-be-solved coordinate is i+1. -/
def matrix (i j : ℕ) : ℚ :=
  if i ∈ M.T then
    if M.g j = M.g i then row (M.Z i) (M.Z (i+1)) (M.Z j) else 0
  else if j = i+1 then 1 else if j = i then -2 else 0

theorem late {i j : ℕ} (hj : j ≤ n) (future : i+1 < j) : M.matrix i j = 0 := by
  by_cases hi : i ∈ M.T
  · rw [matrix,ite_eq_left hi]
    split
    · next eq =>
      exact row_zero fun h => (Nat.not_le_of_gt future) (M.earlier i hi j hj eq h)
    · rfl
  · simp [matrix,hi,show j ≠ i+1 by omega,show j ≠ i by omega]

omit [DecidableEq α] [Fintype α] in
theorem identify {χ : Coloring V α ℚ} (b : Triangle χ) (U : G → α → Point r Mask)
    {i : ℕ} (hi : i ∈ M.T) :
    residual M.matrix (M.coordinates b U) i =
      ∑ Z ∈ M.keep i, row (M.Z i) (M.Z (i+1)) Z * moment b (U (M.g i)) Z := by
  have prune (Z) (hz : Z ∈ (M.prefixSlots i).image M.Z) (drop : Z ∉ M.keep i) :
      row (M.Z i) (M.Z (i+1)) Z * moment b (U (M.g i)) Z = 0 := by
    rw [row_zero (fun z => drop (mem_inter.mpr ⟨hz,z⟩)),zero_mul]
  rw [sum_subset (show M.keep i ⊆ (M.prefixSlots i).image M.Z from inter_subset_left) prune,
    sum_image (M.prefix_injective hi)]
  simp only [residual,matrix,hi,ite_true,ite_mul,zero_mul]
  rw [← sum_filter]
  apply sum_congr rfl
  intro j hj
  rw [coordinates,(mem_filter.mp hj).2]

theorem join {i : ℕ} (hi : i ∉ M.T) (x : ℕ → ℚ) :
    residual M.matrix x i = x (i+1) - 2 * x i := by
  have z : ∑ j ∈ range i, M.matrix i j * x j = 0 := by
    apply sum_eq_zero
    intro j hj
    have lt := mem_range.mp hj
    simp [matrix,hi,lt.ne,show j ≠ i+1 by omega]
  rw [residual,sum_range_succ,sum_range_succ,z]
  simp [matrix,hi]
  ring

omit [DecidableEq G] in
theorem eta_bound {i : ℕ} (hi : i ∈ M.T) (a : Fin r) :
    eta (M.Z i a) (M.Z (i+1) a) ≤ 1/8 := by
  have r8 : (8 : ℚ) ≤ 4 * r := by
    have a : (2 : ℚ) ≤ r := by exact_mod_cast M.axes
    linarith only [a]
  have t := mul_le_mul_of_nonneg_right (r8.trans (M.cutoff i hi a))
    (eta_pos (M.Z i a) (M.Z (i+1) a)).le
  rw [denom_eta] at t
  linarith only [t]

theorem leading (i : ℕ) (_ : i < n) : 3 / 4 ≤ |M.matrix i i| := by
  by_cases hi : i ∈ M.T
  · rw [matrix,ite_eq_left hi,ite_eq_left rfl]
    apply le_trans _ (le_abs_self _)
    linarith only [small_sum M.positive (M.cutoff i hi),row_old_lb (M.Z i) (M.Z (i+1))]
  · norm_num [matrix,hi]

theorem small : Small M.matrix (1/8) n := by
  intro i hi j hj
  by_cases h : i ∈ M.T
  · rw [matrix,ite_eq_left h]
    split
    · next eq =>
      have ne : M.Z j ≠ M.Z i :=
        fun e => hj.ne (M.distinct j (by omega) i hi.le eq e)
      exact row_other ne (M.eta_bound h)
    · norm_num
  · norm_num [matrix,h,hj.ne,show j ≠ i+1 by omega]

theorem step_diagonal {i : ℕ} (hi : i ∈ M.T) :
    |M.matrix i (i+1)| ≤ 1/8 := by
  rw [matrix,ite_eq_left hi,ite_eq_left (M.same i hi)]
  exact row_other ((M.privateBits i hi).ne M.positive).symm (M.eta_bound hi)

theorem diagonal (i : ℕ) : M.matrix i (i+1) ≠ 0 := by
  by_cases h : i ∈ M.T
  · rw [matrix,ite_eq_left h,ite_eq_left (M.same i h)]
    intro z
    have a := scaled_new_abs (M.privateBits i h)
    simp [z] at a
  · simp [matrix,h]

end Indexed.Layout

namespace Indexed.Layout

open Theory.ColorOrder Theory.ColorPerturb

variable {G : Type} {r n : ℕ} (M : Layout G r n)

def multiplier (i : ℕ) :=
  if i ∈ M.T then scale (M.Z i) (M.Z (i+1)) else (1:ℚ)

theorem multiplier_pos (i : ℕ) : 0 < M.multiplier i := by
  unfold multiplier
  split
  · exact scale_pos _ _
  · exact one_pos

variable [DecidableEq G]

theorem scaled_entry (i j : ℕ) : ∃ z : ℤ, M.multiplier i * M.matrix i j = z := by
  by_cases h : i ∈ M.T
  · rw [matrix,multiplier,ite_eq_left h,ite_eq_left h]
    split
    · exact row_integral _ _ _
    · exact ⟨0,by simp⟩
  · rw [matrix,multiplier,ite_eq_right h,ite_eq_right h,one_mul]
    split
    · exact ⟨1,by simp⟩
    · split
      · exact ⟨-2,by norm_num⟩
      · exact ⟨0,by simp⟩

theorem scaled_diagonal (i : ℕ) : |M.multiplier i * M.matrix i (i+1)| = 1 := by
  rw [abs_mul,abs_of_pos (M.multiplier_pos i)]
  by_cases h : i ∈ M.T
  · rw [matrix,multiplier,ite_eq_left h,ite_eq_left h,ite_eq_left (M.same i h)]
    exact scaled_new_abs (M.privateBits i h)
  · simp [matrix,multiplier,h]

/-- Clearing denominators is needed for integrality only. -/
theorem extend (i : ℕ) (a : ℕ → ℚ) (previous : ∀ j ≤ i, ∃ z : ℤ, a j = z) :
    ∃ z : ℤ, (∑ j ∈ range (i+1), M.matrix i j * a j) + M.matrix i (i+1) * z = 0 := by
  have sums (F : Finset ℕ) (h : F ⊆ range (i+1)) :
      ∃ z : ℤ, (∑ j ∈ F, M.multiplier i * (M.matrix i j * a j)) = z := by
    induction F using Finset.induction_on with
    | empty => exact ⟨0,by simp⟩
    | @insert j F hj ih =>
      obtain ⟨v,hv⟩ := ih ((subset_insert _ _).trans h)
      obtain ⟨p,hp⟩ := previous j (Nat.le_of_lt_succ (mem_range.mp (h (mem_insert_self _ _))))
      obtain ⟨q,hq⟩ := M.scaled_entry i j
      exact ⟨q*p+v,by rw [sum_insert hj,← mul_assoc,hq,hp,hv,Int.cast_add,Int.cast_mul]⟩
  obtain ⟨z,hz⟩ := sums (range (i+1)) Subset.rfl
  rw [← mul_sum] at hz
  have d := M.scaled_diagonal i
  by_cases pos : 0 ≤ M.multiplier i * M.matrix i (i+1)
  · rw [abs_of_nonneg pos] at d
    refine ⟨-z,mul_left_cancel₀ (M.multiplier_pos i).ne' ?_⟩
    rw [mul_zero,mul_add,hz,← mul_assoc,d,one_mul,Int.cast_neg,add_neg_cancel]
  · rw [abs_of_neg (lt_of_not_ge pos)] at d
    refine ⟨z,mul_left_cancel₀ (M.multiplier_pos i).ne' ?_⟩
    rw [mul_zero,mul_add,hz,← mul_assoc,show M.multiplier i * M.matrix i (i+1) = -1
      by linarith only [d],neg_one_mul,add_neg_cancel]

/-- All grid joins and all ordinary steps have a common integer solution. -/
theorem solve :
    ∃ a : ℕ → ℚ, a 0 = 1 ∧ (∀ i < n, residual M.matrix a i = 0) ∧
      (∀ j ≤ n, ∃ z : ℤ, a j = z) := by
  suffices aux : ∀ k, ∃ a : ℕ → ℚ, a 0 = 1 ∧ (∀ i < k, residual M.matrix a i = 0) ∧
      (∀ j ≤ k, ∃ z : ℤ, a j = z) from aux n
  intro k
  induction k with
  | zero => exact ⟨fun _ => 1,rfl,by simp,fun _ _ => ⟨1,by simp⟩⟩
  | succ k ih =>
    obtain ⟨a,h0,eq,integral⟩ := ih
    obtain ⟨z,hz⟩ := M.extend k a integral
    let t (j : ℕ) := if j = k+1 then (z:ℚ) else a j
    have before (j : ℕ) (hj : j ≤ k) : t j = a j := ite_eq_right (by omega)
    refine ⟨t,(before _ (by omega)).trans h0,?_,?_⟩
    · intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
      · apply Eq.trans _ (eq i lt)
        exact sum_congr rfl fun j hj =>
          congrArg (M.matrix i j * ·) (before j (by have := mem_range.mp hj; omega))
      · rw [residual,sum_range_succ,show t (i+1) = z from ite_eq_left rfl]
        apply Eq.trans _ hz
        congr 1
        exact sum_congr rfl fun j hj =>
          congrArg (M.matrix i j * ·) (before j (Nat.le_of_lt_succ (mem_range.mp hj)))
    · intro j hj
      rcases Nat.lt_or_eq_of_le hj with lt | rfl
      · rw [before j (Nat.le_of_lt_succ lt)]
        exact integral _ (Nat.le_of_lt_succ lt)
      · exact ⟨z,ite_eq_left rfl⟩

theorem unique {a d : ℕ → ℚ} (one : a 0 = d 0)
    (solveA : ∀ i < n, residual M.matrix a i = 0)
    (solveD : ∀ i < n, residual M.matrix d i = 0)
    (j : ℕ) (hj : j ≤ n) : a j = d j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    cases j with
    | zero => exact one
    | succ j =>
      have e := (solveA j hj).trans (solveD j hj).symm
      rw [residual,residual,sum_range_succ,sum_range_succ (f := fun k => M.matrix j k * d k)] at e
      have old : (∑ k ∈ range (j+1), M.matrix j k * a k) =
          ∑ k ∈ range (j+1), M.matrix j k * d k := by
        apply sum_congr rfl
        intro k hk
        have lt := mem_range.mp hk
        rw [ih k lt (lt.le.trans hj)]
      rw [old] at e
      exact mul_left_cancel₀ (M.diagonal j) (add_left_cancel e)

theorem doubling {a : ℕ → ℚ} (one : a 0 = 1)
    (eq : ∀ i < n, residual M.matrix a i = 0) : Doubling a n := by
  have next (i : ℕ) (hi : i < n) (past : mass a i ≤ |a i|) : 2 * |a i| ≤ |a (i+1)| := by
    by_cases h : i ∈ M.T
    · let t := ∑ j ∈ range i, M.matrix i j * a j
      have small : |t| ≤ 1/8 * |a i| := by
        apply (abs_sum_le_sum_abs _ _).trans
        apply le_trans _ (mul_le_mul_of_nonneg_left past (by norm_num : (0:ℚ) ≤ 1/8))
        rw [mass,mul_sum]
        apply sum_le_sum
        intro j hj
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (M.small i hi j (mem_range.mp hj)) (abs_nonneg _)
      have g := eq i hi
      rw [residual,sum_range_succ,sum_range_succ] at g
      have line : M.matrix i i * a i = -(t + M.matrix i (i+1) * a (i+1)) := by
        unfold t
        linarith only [g]
      have u := abs_add_le t (M.matrix i (i+1) * a (i+1))
      rw [← abs_neg (t + _), ← line,abs_mul,abs_mul] at u
      have l := mul_le_mul_of_nonneg_right (M.leading i hi) (abs_nonneg (a i))
      have d := mul_le_mul_of_nonneg_right (M.step_diagonal h) (abs_nonneg (a (i+1)))
      linarith only [small,u,l,d,abs_nonneg (a i)]
    · have t := eq i hi
      rw [M.join h,sub_eq_zero] at t
      rw [t,abs_mul,abs_of_pos (by norm_num : (0:ℚ) < 2)]
  have history (i : ℕ) (hi : i ≤ n) : mass a i ≤ |a i| := by
    induction i with
    | zero => simp [mass]
    | succ i ih =>
      have prev := ih (by omega)
      have large := next i hi prev
      rw [mass,sum_range_succ]
      unfold mass at prev
      linarith only [prev,large]
  exact ⟨by simp [one],fun i hi => next i hi (history i hi.le)⟩

/-- The large-h cutoff guarantees the last coefficient is nonzero. -/
theorem final_size {a : ℕ → ℚ} (one : a 0 = 1)
    (eq : ∀ i < n, residual M.matrix a i = 0) : (2 : ℚ)^n ≤ |a n| := by
  have h := M.doubling one eq
  suffices aux : ∀ j ≤ n, (2 : ℚ)^j ≤ |a j| from aux n le_rfl
  intro j hj
  induction j with
  | zero => simpa using h.first
  | succ j ih =>
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num)).trans (h.next j hj)

end Indexed.Layout

namespace Indexed

open Theory.ColorOrder Theory.ColorPerturb

variable {G : Type} {r n : ℕ} {χ : Coloring V α ℚ}
  {b : Triangle χ} {C : Controls b}

/-- Different axes and grids may use different alphabets. Each label
is decoded as a mask of the one bits of its color index. Only on good
colors must selected labels give the actual leaf memberships. -/
structure Decoder (C : Controls b) (G : Type) (r : ℕ) where
  Letter : G → Fin r → Type
  part : ∀ g a, Letter g a → Signal b
  mask : ∀ g a, Letter g a → Mask
  label : ∀ g a, α → Letter g a
  selected : ∀ g a, C.Selected (part g a) (label g a)

namespace Decoder

noncomputable def ofTrees (I : G → Fin r → Type)
    (part : ∀ g a, I g a → Signal b) (value : ∀ g a, I g a → Mask)
    (tree : ∀ g a, C.Partition C.full (I g a) (part g a))
    (fallback : ∀ g a, α → I g a) : Decoder C G r where
  Letter := I
  part := part
  mask := value
  label g a := ((tree g a).extend (fallback g a)).choose
  selected g a := ((tree g a).extend (fallback g a)).choose_spec.1

variable (d : Decoder C G r)

def words (g : G) (x : α) (a : Fin r) := d.mask g a (d.label g a x)

/-- A Boolean computation can use the same lookup, signal or mirror
at arbitrarily many gates. Each constructor mentions only ordinary
edges and the records of the local control triangles it uses. -/
inductive Built (d : Decoder C G r) : Signal b → Finset α → Prop
  | full : Built d C.full b.B
  | empty {s : Signal b} : s.Empty → Built d s ∅
  | lookup {s t : Signal b} {split : Split C.full s t}
      (g : G) (a : Fin r) (f : d.Letter g a → Prop) [DecidablePred f] :
      C.Uses split → C.Recorded s.t →
      (∀ u, f u → (d.part g a u).Incl s) → (∀ u, ¬ f u → (d.part g a u).Incl t) →
      Built d s (b.B.filter fun x => f (d.label g a x))
  | copy {s t : Signal b} {E : Finset α} :
      Built d s E → s.Incl t → t.Incl s → C.Recorded s.t → C.Recorded t.t → Built d t E
  | neg {s t : Signal b} {E : Finset α} {split : Split C.full s t} :
      C.Uses split → Built d s E → Built d t (b.B \ E)
  | meet {s i j t : Signal b} {E F : Finset α} {split : Split s i j} :
      C.Uses split → Built d s E → Built d t F → i.Incl t →
      ∀ m : Mirror t, χ.edge j.t.x m.y → C.Recorded t.t → C.Recorded m.t →
        Built d i (E ∩ F)

variable {d : Decoder C G r}

theorem Built.read {s : Signal b} {E : Finset α} (gate : d.Built s E) : C.Reads s E := by
  induction gate with
  | full => exact C.reads_full
  | @empty s empty =>
    have e : s.U = ∅ := disjoint_iff_inter_eq_empty.mp empty
    exact ⟨empty_subset _,fun _ _ => by rw [e]⟩
  | lookup g a f ctrl hs left right =>
    exact (d.selected g a).lookup ctrl hs f left right
  | copy _ l r a h ih => exact ih.copy l r a h
  | neg ctrl _ ih => exact ih.compl ctrl
  | meet ctrl _ _ inc m sep a h l r => exact l.inter ctrl r inc m sep a h

/-- The required incidences of a test. Only banned labels need
mirror vertices, including for a reversal of one sign. -/
def Ban (d : Decoder C G r) (g : G) (S : Finset (Fin r)) (ok : Fin r → Mask → Prop) :=
  ∃ (v : V) (L : Signal b), χ.edge v b.x ∧ χ.edge v L.t.w ∧
    L.Prescribed S.card (1 / 2^S.card) ∧
    ∀ a ∈ S, ∀ u, ¬ ok a (d.mask g a u) → C.Excludes v (d.part g a u)

variable {g : G} {S : Finset (Fin r)} {ok : Fin r → Mask → Prop}

theorem Ban.tested {E : Finset α} (ban : d.Ban g S ok)
    (predicate : ∀ x ∈ b.B, x ∈ E ↔ ∀ a ∈ S, ok a (d.words g x a)) :
    C.Tested S.card E := by
  obtain ⟨v,L,va,vw,level,edges⟩ := ban
  refine ⟨v,L,⟨va,vw,?_⟩,level⟩
  intro x good fail
  have bad := (predicate x good.1).not.mp fail
  push Not at bad
  obtain ⟨a,ha,miss⟩ := bad
  exact ⟨d.part g a (d.label g a x),(d.selected g a x good _).mpr rfl,edges a ha _ miss⟩

/-- All raw test incidences on the discarded masks and the interior
steps. No test is counted in the exceptional set. -/
structure Tests (d : Decoder C G r) (M : Layout G r n) : Prop where
  paired : ∀ g Z, M.Fits g Z → (support Z).Nonempty → ¬ M.Retained g Z →
    ∃ a ∈ support Z, d.Ban g (support Z) (fun i u => w (Z i) u = 1) ∧
      d.Ban g (support Z) (fun i u => flipAt a i * w (Z i) u = 1)
  step : ∀ i ∈ M.T, d.Ban (M.g i) univ fun a u =>
    test (M.Z i a) (M.Z (i+1) a) u = 1

variable {M : Layout G r n}

theorem Tests.pairs (tests : d.Tests M) : PairsTested M C d.words := by
  intro g Z fit nonempty miss
  obtain ⟨a,h,plus,minus⟩ := tests.paired g Z fit nonempty miss
  refine ⟨a,h,plus.tested ?_,minus.tested ?_⟩ <;> intro x hx <;>
    rw [Moments.ordinary,event,mem_filter,and_iff_right hx] <;> simp [signed]

theorem Tests.tested (tests : d.Tests M) {i : ℕ} (hi : i ∈ M.T) :
    C.Tested r (M.events b d.words i) := by
  have h := (tests.step i hi).tested (E := M.events b d.words i) (by
    intro x hx
    simp [Layout.events,ColorPerturb.rectangle,hx])
  simpa using h

end Decoder

end Indexed

namespace Indexed

open Theory.ColorOrder Theory.ColorPerturb

variable {G : Type} {r n m D l R : ℕ} {χ : Coloring V α ℚ} {b : Triangle χ}
  {C : Controls b} {M : Layout G r n} {d : Decoder C G r} {i : ℕ}
  {P : ℕ → Signal b} {σ q : ℚ} {a : ℕ → ℚ}

def Decoder.look (d : Decoder C G r) (M : Layout G r n) (i : ℕ) (f : Fin r → ℚ) :=
  ordinary b (d.words (M.g i)) (M.Z i) f

theorem Decoder.Tests.reading (t : d.Tests M) (hi : i ≤ n) {s : Signal b} {f : Fin r → ℚ}
    (sgn : Signs f) (gate : d.Built s (d.look M i f)) :
    Reading C r s ((∏ j, f j) * M.coordinates b d.words i) :=
  ⟨_,_,_,t.pairs.ordinary_at hi,sgn,gate.read,rfl⟩

theorem Decoder.Tests.normal (t : d.Tests M) (hi : i ≤ n) {s : Signal b}
    (gate : d.Built s (d.look M i (fun _ => 1))) :
    Reading C r s (M.coordinates b d.words i) := by
  simpa using t.reading hi (fun _ => Or.inl rfl) gate

def Join (M : Layout G r n) (d : Decoder C G r) (i : ℕ) :=
  ∃ old new fixed left right : Signal b,
    d.Built old (d.look M i (fun _ => 1)) ∧ d.Built new (d.look M (i+1) (fun _ => 1)) ∧
    fixed.Prescribed r (1 / 2^r) ∧ left.Add new fixed ∧ right.Add old old ∧ left.Copy right

/-- The wiring assumptions are the two sets of test edges, the
between-group additions, the Boolean gates computing the score bits
and the size controls on the averaging chain. No numerical estimate,
formula for a residual or identity for the total slack is an input. -/
structure Wiring (M : Layout G r n) (d : Decoder C G r) (l m D : ℕ) where
  size : 1 ≤ m
  count : n ≤ m
  budget : C.Budget D
  length : l ≤ D
  fit : M.T.card < 2^l
  minimal : ∀ k < l, 2^k ≤ M.T.card
  tests : d.Tests M
  joins : ∀ i < n, i ∉ M.T → Join M d i
  wire : ℕ → Signal b
  acc : ℕ → Signal b
  bits : ∀ j < l, d.Built (wire j) (scoreBits b M.T (M.events b d.words) j)
  start : (acc 0).Empty
  step : ∀ j < l, (acc (j+1)).Average (acc j) (wire j)
  target : Signal b
  built : target.Dyadic M.T.card (l+r)
  copy : (acc l).Copy target

/-- The first signed lookup and the last ordinary lookup, together
with the final chain before the edge is inserted. -/
structure Anchors (M : Layout G r n) (d : Decoder C G r) (P : ℕ → Signal b)
    (R : ℕ) (σ : ℚ) : Prop where
  first : ∃ (h fixed : Signal b) (f : Fin r → ℚ), Signs f ∧ (∏ i, f i) = σ ∧
    d.Built h (d.look M 0 f) ∧ fixed.Prescribed r (1 / 2^r) ∧
    (Nonempty (Split h fixed (P 0)) ∨ Nonempty (Split h (P 0) fixed))
  last : ∃ h : Signal b, d.Built h (d.look M n (fun _ => 1)) ∧
    h.Prescribed (r+2) (5 / 2^(r+2))
  halves : ∀ j < R, (P j).Half (P (j+1))

structure Ends (M : Layout G r n) (d : Decoder C G r) (P : ℕ → Signal b)
    (R : ℕ) (σ : ℚ) : Prop extends Anchors M d P R σ where
  edge : (P R).Empty

theorem Anchors.initial (A : Anchors M d P R σ) (tests : d.Tests M) :
    Initial C r (P 0) (σ * M.coordinates b d.words 0) := by
  obtain ⟨h,fixed,f,sgn,eq,gate,prescribed,split⟩ := A.first
  rw [← eq]
  exact ⟨h,fixed,tests.reading (Nat.zero_le _) sgn gate,prescribed,split⟩

theorem Anchors.terminal (A : Anchors M d P R σ) (tests : d.Tests M) :
    Terminal C r (M.coordinates b d.words n) := by
  obtain ⟨h,gate,prescribed⟩ := A.last
  exact ⟨h,tests.normal le_rfl gate,prescribed⟩

namespace Wiring

variable (W : Wiring M d l m D)

def counter : C.Counter M.T (M.events b d.words) r l :=
  Counter.ofScore W.fit W.wire W.acc (fun _ _ => filter_subset _ _)
    (fun j hj => (W.bits j hj).read) W.start W.step W.built W.copy

variable [DecidableEq G]

include W in
theorem interior (hi : i ∈ M.T) :
    Interior C r (M.events b d.words i) (residual M.matrix (M.coordinates b d.words) i) :=
  ⟨W.tests.tested hi,_,_,_,_,rfl,W.tests.pairs.projection hi,congrArg abs (M.identify _ _ hi)⟩

include W in
theorem boundary (hi : i < n) (join : i ∉ M.T) :
    Boundary C r (residual M.matrix (M.coordinates b d.words) i) := by
  obtain ⟨old,new,fixed,left,right,atOld,atNew,level,lhs,rhs,copy⟩ := W.joins i hi join
  exact ⟨old,new,fixed,left,right,_,_,W.tests.normal hi.le atOld,W.tests.normal hi atNew,
    level,lhs,rhs,copy,congrArg abs (M.join join _)⟩

def program : Program C r l n m D M.matrix (M.coordinates b d.words) where
  axes := M.positive
  size := W.size
  count := W.count
  budget := W.budget
  length := W.length
  T := M.T
  events := M.events b d.words
  rows := M.rows
  minimal := W.minimal
  counter := W.counter
  within _ hi := W.interior hi
  between _ hi join := W.boundary hi join

include W

/-- Absolute residual bound for any number of grids and arbitrary joins, with
coordinates and unscaled rows defined by the layout. -/
theorem residuals :
    (∑ i ∈ range n, |residual M.matrix (M.coordinates b d.words) i|) ≤
      rowFactor r * m * D * χ.δ := by
  simpa only [Coloring.budget,mul_assoc] using W.program.residuals

/-- The finite lower bound for the edge cost. Layout.solve supplies the exact
integer solution a. Layout.final_size implies its last entry is nonzero.
The reference palette may be any rational weighted independent-set family
of unit mass at each vertex. -/
theorem price (A : Ends M d P R σ) (one : a 0 = 1)
    (eq : ∀ i < n, residual M.matrix a i = 0)
    (hs : σ * |a n| = a n) (hq : q = 4 * |a n| * 2^(r+R)) :
    |(2:ℚ)^r * ((P 0).size - 2^R / q)| ≤ priceLoss r m D * χ.δ ∧
      1 / cost r R (priceLoss r m D) ≤ q * χ.δ :=
  W.program.price P one (M.doubling one eq) M.small M.leading eq
    (A.initial W.tests) (A.terminal W.tests) hs hq A.halves A.edge

end Wiring

end Indexed

/-! Before the insertion, setting the palette cost to exactly three
forces all the rows to bind. The same gate certificates then identify
the exact overlap and the divisibility requirement. -/

theorem chain_exact (P : ℕ → Signal b) {R : ℕ} (zero : χ.δ = 0)
    (halves : ∀ j < R, (P j).Half (P (j+1))) :
    (P 0).size = 2^R * (P R).size := by
  have aux (j : ℕ) (hj : j ≤ R) : (P 0).size = 2^j * (P j).size := by
    induction j with
    | zero => simp
    | succ j ih =>
      have e := (halves j hj).error
      rw [zero,mul_zero,abs_nonpos_iff,sub_eq_zero] at e
      rw [ih (by omega),pow_succ,e,mul_assoc,mul_div_cancel₀ _ (by norm_num : (2:K) ≠ 0)]
  exact aux _ le_rfl

omit [Fintype α] [DecidableEq α] in
theorem Coloring.ofMulti_mass (F : V → Finset α) {t : ℕ} (ht : 0 < t)
    (sz : ∀ v, (F v).card = t) (S : Finset α) :
    (Coloring.ofMulti (K := K) F ht sz).mass S = (S.card : K) / t := by
  simp [Coloring.mass,Coloring.ofMulti,nsmul_eq_mul,div_eq_mul_inv]

namespace Indexed

variable {G : Type} [DecidableEq G] {r n m D l R : ℕ}
  {χ : Coloring V α ℚ} {b : Triangle χ}
  {C : Controls b} {M : Layout G r n} {d : Decoder C G r}
  {P : ℕ → Signal b} {σ q : ℚ} {a : ℕ → ℚ}

theorem Layout.nonzero (M : Layout G r n) (one : a 0 = 1)
    (eq : ∀ i < n, residual M.matrix a i = 0) : a n ≠ 0 :=
  abs_pos.mp ((pow_pos (by norm_num : (0:ℚ) < 2) _).trans_le (M.final_size one eq))

/-- The exact solution, sign and positive integer multiplicity can be
chosen before the palette or the graph realization is specified. -/
theorem Layout.parameters (M : Layout G r n) (R : ℕ) :
    ∃ (a : ℕ → ℚ) (σ : ℚ) (q : ℕ),
      a 0 = 1 ∧ (∀ i < n, residual M.matrix a i = 0) ∧
      (∀ j ≤ n, ∃ z : ℤ, a j = z) ∧ (2:ℚ)^n ≤ |a n| ∧
      (σ = 1 ∨ σ = -1) ∧ σ * |a n| = a n ∧
      (q:ℚ) = 4 * |a n| * 2^(r+R) ∧ 0 < q := by
  obtain ⟨a,h0,eq,int⟩ := M.solve
  obtain ⟨z,hz⟩ := int _ le_rfl
  have nz := M.nonzero h0 eq
  have z0 : z ≠ 0 := fun e => nz (by rw [hz,e,Int.cast_zero])
  have signs : ∃ σ : ℚ, (σ = 1 ∨ σ = -1) ∧ σ * |a n| = a n := by
    by_cases h : 0 ≤ a n
    · exact ⟨1,Or.inl rfl,by simp [abs_of_nonneg h]⟩
    · exact ⟨-1,Or.inr rfl,by simp [abs_of_neg (lt_of_not_ge h)]⟩
  obtain ⟨s,sgn,es⟩ := signs
  refine ⟨a,s,4*z.natAbs*2^(r+R),h0,eq,int,M.final_size h0 eq,sgn,es,?_,?_⟩
  · rw [hz,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,← Int.cast_natCast z.natAbs,
      Int.natCast_natAbs,Int.cast_abs]
    norm_num
  · exact Nat.mul_pos (Nat.mul_pos (by omega) (Int.natAbs_pos.mpr z0)) (pow_pos (by omega) _)

namespace Wiring

variable (W : Wiring M d l m D)

include W

theorem rows_exact (zero : χ.δ = 0) (i : ℕ) (hi : i < n) :
    residual M.matrix (M.coordinates b d.words) i = 0 := by
  have rows := W.residuals
  rw [zero,mul_zero] at rows
  exact abs_nonpos_iff.mp ((single_le_sum (fun j _ =>
    abs_nonneg (residual M.matrix (M.coordinates b d.words) j)) (mem_range.mpr hi)).trans rows)

theorem moments_exact (A : Anchors M d P R σ) (zero : χ.δ = 0) (one : a 0 = 1)
    (eq : ∀ i < n, residual M.matrix a i = 0) (j : ℕ) (hj : j ≤ n) :
    M.coordinates b d.words j = a j * ((1/4) / a n) := by
  let c := M.coordinates b d.words
  have last := (A.terminal W.tests).error W.budget M.positive
  rw [Coloring.budget,zero,mul_zero,mul_zero,abs_nonpos_iff,sub_eq_zero] at last
  have scaled (i : ℕ) (hi : i < n) :
      residual M.matrix (fun k => a k * c 0) i = 0 := by
    unfold residual
    simp_rw [← mul_assoc]
    rw [← sum_mul]
    exact mul_eq_zero_of_left (eq i hi) _
  have prop := M.unique (a := c) (d := fun k => a k * c 0)
    (by rw [one,one_mul]) (W.rows_exact zero) scaled
  have anchor : c 0 = (1/4) / a n := by
    apply (eq_div_iff (M.nonzero one eq)).mpr
    rw [mul_comm,← prop n le_rfl]
    exact last
  exact (prop j hj).trans (congrArg (a j * ·) anchor)

theorem overlap (A : Anchors M d P R σ) (zero : χ.δ = 0) (one : a 0 = 1)
    (eq : ∀ i < n, residual M.matrix a i = 0)
    (hs : σ * |a n| = a n) (hq : q = 4 * |a n| * 2^(r+R)) :
    (P R).size = 1 / q := by
  have first := (A.initial W.tests).error W.budget M.positive
  rw [Coloring.budget,zero,mul_zero,mul_zero,abs_nonpos_iff,sub_eq_zero,
    W.moments_exact A zero one eq 0 (Nat.zero_le _),one,one_mul,
    ← anchor_identity (M.nonzero one eq) hs hq,chain_exact P zero A.halves] at first
  have pow (k : ℕ) : (2:ℚ)^k ≠ 0 := (pow_pos (by norm_num) _).ne'
  have u := mul_left_cancel₀ (pow r) first
  apply mul_left_cancel₀ (pow R)
  rwa [← mul_div_assoc,mul_one]

omit W in
theorem multiplicity {F : V → Finset α} {t q : ℕ} (ht : 0 < t)
    (sz : ∀ v, (F v).card = t) (palette : Fintype.card α = 3 * t)
    {b : Triangle (Coloring.ofMulti (K := ℚ) F ht sz)} {C : Controls b}
    {d : Decoder C G r} {P : ℕ → Signal b} (W : Wiring M d l m D)
    (A : Anchors M d P R σ) (one : a 0 = 1)
    (eq : ∀ i < n, residual M.matrix a i = 0)
    (hs : σ * |a n| = a n) (hq : (q : ℚ) = 4 * |a n| * 2^(r+R)) :
    q * (P R).U.card = t ∧ q ∣ t := by
  have tp : (0:ℚ) < t := Nat.cast_pos.mpr ht
  have qp : (0:ℚ) < q := by
    rw [hq]
    exact mul_pos (mul_pos (by norm_num) (abs_pos.mpr (M.nonzero one eq))) (pow_pos (by norm_num) _)
  have zero : (Coloring.ofMulti (K := ℚ) F ht sz).δ = 0 := by
    rw [Coloring.ofMulti_delta,palette,Nat.cast_mul,Nat.cast_ofNat,mul_div_cancel_right₀ _ tp.ne',
      sub_self]
  have u := W.overlap A zero one eq hs hq
  rw [Signal.size,Coloring.ofMulti_mass,div_eq_div_iff tp.ne' qp.ne',one_mul,mul_comm] at u
  have val : q * (P R).U.card = t := by exact_mod_cast u
  exact ⟨val,⟨_,val.symm⟩⟩

end Wiring

end Indexed

end Theory.ColorControls
