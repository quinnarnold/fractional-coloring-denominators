module
public import Theory.ColorGraph
public import Theory.ColorLamp

/-!
# Weighted readings of a dictionary graph

The edge constraints imply the hypotheses of the stability estimates.
The graph may sit inside a larger graph with a weighted palette. We
use the additional edge from B to the empty signal to obtain emptiness
on the entire palette, including exceptional colors.

The records consist of two triangles per name and one per split. The
full parent is a cyclic permutation of the reference triangle. Neither
this parent nor any test vertex requires a record.
-/

@[expose] public section
noncomputable section
namespace Theory.ColorReading

open Finset ColorData ColorControls ColorLamp
open ColorGraph (Vertex A B C X W R Y Z T graph child₁ child₂ parent threshold forbid)

variable {α β V : Type} [Fintype α] [DecidableEq α] {D : Book α}
  {hD : D.Good} {p : ℕ} {χ : Coloring V β ℚ}

/-- A map into the weighted coloring need preserve only the stated
edges. Other vertices and edges need no hypotheses. -/
structure Image (hD : D.Good) (p : ℕ) (χ : Coloring V β ℚ) where
  map : Vertex D p → V
  edge : ∀ {u v}, graph hD p u v → χ.edge (map u) (map v)
  empty : χ.edge (map B) (map (X ⟨∅,(hD.pair _ _ hD.root).2.1⟩))

namespace Image

variable (I : Image hD p χ)

def base : Triangle χ :=
  ⟨I.map A,I.map B,I.map C,I.edge (.inl .ab),I.edge (.inl .bc),I.edge (.inl .ac)⟩

def raw (i : ↥D.names) : Signal I.base :=
  ⟨⟨I.map (X i),I.map (W i),I.map (R i),I.edge (.inl (.xw i)),
    I.edge (.inl (.wr i)),I.edge (.inl (.xr i))⟩,I.edge (.inl (.xa i)),
    I.edge (.inl (.wb i)),I.edge (.inl (.rc i))⟩

/-- Total extension. Unused names receive the empty signal. -/
def signal (U : Finset α) : Signal I.base :=
  if hu : U ∈ D.names then I.raw ⟨U,hu⟩ else I.raw ⟨∅,(hD.pair _ _ hD.root).2.1⟩

theorem signal_eq (U : Finset α) (hu : U ∈ D.names) :
    I.signal U = I.raw ⟨U,hu⟩ := dite_eq_left hu

def mirror (i : ↥D.names) : Mirror (I.raw i) :=
  ⟨I.map (Y i),I.edge (.inl (.cy i)),I.edge (.inl (.ry i))⟩

def fork (s : ↥D.splits) :
    Split (I.raw (parent hD s)) (I.raw (child₁ hD s)) (I.raw (child₂ hD s)) :=
  ⟨I.edge (.inl (.incl _ _ subset_union_left)),
    I.edge (.inl (.incl _ _ subset_union_right)),I.mirror (child₂ hD s),I.map (Z s),
    I.edge (.inl (.disj _ _ (hD.pair _ _ s.property).2.2.2)),
    I.edge (.inl (.yz s)),I.edge (.inl (.xz s)),I.edge (.inl (.zx s))⟩

def full : Signal I.base :=
  ⟨⟨I.map B,I.map C,I.map A,I.base.wd,Disjoint.symm I.base.xd,Disjoint.symm I.base.xw⟩,
    Disjoint.symm I.base.xw,Disjoint.symm I.base.wd,I.base.xd⟩

abbrev Records (D : Book α) := ↥D.names ⊕ ↥D.names ⊕ ↥D.splits

def record : Records D → Triangle χ
  | .inl i => (I.raw i).t
  | .inr (.inl i) => (I.mirror i).t
  | .inr (.inr s) => (I.fork s).t

def controls : Controls I.base where
  full := I.full
  designated := I.base.wd
  count := Fintype.card (Records D)
  triangles i := I.record ((Fintype.equivFin _).symm i)

theorem count : I.controls.count = 2 * D.names.card + D.splits.card := by
  simp [controls,Records,Fintype.card_sum,two_mul,add_assoc]

theorem recorded (i : Records D) : I.controls.Recorded (I.record i) := by
  refine ⟨Fintype.equivFin _ i,?_⟩
  change I.record ((Fintype.equivFin _).symm (Fintype.equivFin _ i)) = I.record i
  rw [Equiv.symm_apply_apply]

theorem hasRaw (i : ↥D.names) : I.controls.Recorded (I.raw i).t :=
  I.recorded (.inl i)

theorem hasMirror (i : ↥D.names) : I.controls.Recorded (I.mirror i).t :=
  I.recorded (.inr (.inl i))

theorem uses (s : ↥D.splits) : I.controls.Uses (I.fork s) :=
  ⟨I.hasRaw _,I.hasRaw _,I.hasMirror _,I.recorded (.inr (.inr s))⟩

def top (hD : D.Good) : ↥D.splits := ⟨(univ,∅),hD.root⟩

/-- The same split triangle admits the reference B as parent because
the root has the additional ZB edge. -/
def rootFork :
    Split I.controls.full (I.raw (child₁ hD (top hD))) (I.raw (child₂ hD (top hD))) :=
  let g := I.fork (top hD)
  ⟨(I.raw _).xa,(I.raw _).xa,g.m,g.z,g.xy,g.yz,g.xz,
    I.edge (.inl (.zb (top hD) (union_empty _)))⟩

theorem zero : (I.signal ∅).Empty := by
  rw [I.signal_eq ∅ (hD.pair _ _ hD.root).2.1]
  exact Disjoint.symm I.empty

theorem one : (I.signal univ).One := by
  refine Or.inr ⟨I.controls.full,I.signal ∅,I.controls.designated,I.zero,Or.inr ?_⟩
  rw [I.signal_eq univ (hD.pair _ _ hD.root).1,I.signal_eq ∅ (hD.pair _ _ hD.root).2.1]
  exact ⟨I.rootFork⟩

theorem copy (U : Finset α) (hu : U ∈ D.names) (V : Finset α) (hv : V ∈ D.names)
    (eq : U.card = V.card) : (I.signal U).Copy (I.signal V) := by
  rw [I.signal_eq U hu,I.signal_eq V hv]
  exact ⟨I.edge (.inl (.size _ _ eq.le)),I.edge (.inl (.size _ _ eq.ge))⟩

theorem split (U V : Finset α) (hs : (U,V) ∈ D.splits) :
    Nonempty (Split (I.signal (U ∪ V)) (I.signal U) (I.signal V)) := by
  obtain ⟨hu,hv,huv,_⟩ := hD.pair U V hs
  rw [I.signal_eq _ huv,I.signal_eq _ hu,I.signal_eq _ hv]
  exact ⟨I.fork ⟨(U,V),hs⟩⟩

variable [Fintype β] [DecidableEq β]

theorem test (L : Finset α) (F : Finset (Finset α)) (ht : (L,F) ∈ D.tests) :
    I.controls.Test (I.map (T ⟨(L,F),ht⟩)) (I.signal L)
      (allowed I.base.B (fun U => (I.signal U).U) F) := by
  let j : ↥D.tests := ⟨(L,F),ht⟩
  rw [I.signal_eq L (hD.test _ _ ht).1]
  refine ⟨I.edge (.inr (.atest j)),I.edge (.inr (.wt j)),?_⟩
  intro x good bad
  have belongs : x ∈ F.biUnion (fun U => (I.signal U).U) := by
    by_contra missing
    exact bad (mem_sdiff.mpr ⟨good.1,missing⟩)
  obtain ⟨U,hu,hx⟩ := mem_biUnion.mp belongs
  refine ⟨I.signal U,hx,?_⟩
  rw [I.signal_eq U ((hD.test _ _ ht).2.1 hu)]
  exact ⟨I.hasRaw _,I.mirror _,I.hasMirror _,I.edge (.inr (.yt j U hu))⟩

variable {x : β}

/-- For the reference parent, membership in B itself excludes the
hole. All other holes already belong to the ordinary root records. -/
theorem full_at (good : I.controls.Good x) : x ∈ (I.signal univ).U := by
  have ok : x ∉ I.rootFork.holes := by
    simp only [Split.holes,mem_union,not_or]
    refine ⟨⟨⟨?_,(I.hasRaw _).covers good⟩,(I.hasMirror _).covers good⟩,
      (I.uses (top hD)).2.2.2.covers good⟩
    intro bad
    exact (mem_sdiff.mp bad).2 (mem_union_left _ good.1)
  have h := (I.rootFork.exact_at good.1 ok).1.mp good.full
  rw [I.signal_eq univ (hD.pair _ _ hD.root).1]
  apply h.resolve_right
  intro hx
  exact disjoint_left.mp I.empty good.1 (mem_inter.mp hx).1

theorem incl_at (good : I.controls.Good x) (U : Finset α) (hu : U ∈ D.names)
    (V : Finset α) (hv : V ∈ D.names) (sub : U ⊆ V) :
    x ∈ (I.signal U).U → x ∈ (I.signal V).U := by
  rw [I.signal_eq U hu,I.signal_eq V hv]
  have e : (I.raw ⟨U,hu⟩).Incl (I.raw ⟨V,hv⟩) := I.edge (.inl (.incl _ _ sub))
  exact e.at ((I.hasRaw _).covers good)

theorem disj_at (good : I.controls.Good x) (U : Finset α) (hu : U ∈ D.names)
    (V : Finset α) (hv : V ∈ D.names) (d : Disjoint U V) :
    x ∈ (I.signal U).U → x ∉ (I.signal V).U := by
  rw [I.signal_eq U hu,I.signal_eq V hv]
  intro hx hy
  let i : ↥D.names := ⟨U,hu⟩
  let j : ↥D.names := ⟨V,hv⟩
  exact disjoint_left.mp (I.edge (.inl (.disj i j d))) (mem_inter.mp hx).1
    (((I.mirror j).agree good.1 ((I.hasRaw j).covers good) ((I.hasMirror j).covers good)).mpr hy)

theorem split_at (good : I.controls.Good x) (U V : Finset α) (hs : (U,V) ∈ D.splits) :
    x ∈ (I.signal (U ∪ V)).U ↔ x ∈ (I.signal U).U ∨ x ∈ (I.signal V).U := by
  obtain ⟨hu,hv,huv,_⟩ := hD.pair U V hs
  rw [I.signal_eq _ huv,I.signal_eq _ hu,I.signal_eq _ hv]
  exact ((I.uses ⟨(U,V),hs⟩).exact_at good).1

theorem logical (good : I.controls.Good x) : Logical D {0} (flag I.signal x) := by
  have mem (U : Finset α) (k : ℕ) :
      k ∈ flag I.signal x U ↔ k = 0 ∧ x ∈ (I.signal U).U := by
    by_cases h : x ∈ (I.signal U).U <;> simp [flag,h]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · have empty : x ∉ (I.signal ∅).U := fun h =>
      disjoint_left.mp I.zero (mem_inter.mp h).1 good.1
    exact ite_eq_right empty
  · exact ite_eq_left (I.full_at good)
  · intro U _ k hk
    exact mem_singleton.mpr ((mem U k).mp hk).1
  · intro U hu V hv sub k hk
    obtain ⟨eq,hx⟩ := (mem U k).mp hk
    exact (mem V k).mpr ⟨eq,I.incl_at good U hu V hv sub hx⟩
  · intro U hu V hv d
    apply disjoint_left.mpr
    intro k hk hk'
    exact I.disj_at good U hu V hv d ((mem U k).mp hk).2 ((mem V k).mp hk').2
  · intro U V hs
    ext k
    rw [mem_union,mem,mem,mem,I.split_at good U V hs,and_or_left]

/-- All count, incidence and logical conditions come from the image
of the original graph together with its single extra edge. -/
def lamp : Lamp hD I.base where
  C := I.controls
  s := I.signal
  budget := I.count.le
  empty := I.zero
  one := I.one
  copy := I.copy
  split := I.split
  test L F ht := ⟨_,I.test L F ht⟩
  good _ := I.logical

theorem raw_eq (i : ↥D.names) : I.raw i = I.lamp.s i.val :=
  (I.signal_eq i.val i.property).symm

theorem named (U : Finset α) (hu : U ∈ D.names) :
    (I.lamp.s U).t.x = I.map (X ⟨U,hu⟩) := by
  rw [← I.raw_eq ⟨U,hu⟩]
  rfl

theorem readout (U : Finset α) (hu : U ∈ D.names) :
    (I.lamp.s U).U = χ.atV (I.map B) ∩ χ.atV (I.map (X ⟨U,hu⟩)) := by
  rw [Signal.U,Triangle.A,I.named U hu,inter_comm]
  rfl

end Image

end Theory.ColorReading
end
