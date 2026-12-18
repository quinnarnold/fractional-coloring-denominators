module
public import Theory.ColorLogic
public import Theory.ColorInverse
import Mathlib.Tactic.Linarith

/-!
# Axis partitions and lookups

A partition is recorded once, with one disjoint union per part. Its
images in every reading determine an actual index for each color.
An arbitrary predicate on one axis takes one more name. Inclusions
and disjointness with the parts determine its image.
-/

@[expose] public section
namespace Theory.ColorAxis

open Finset Theory.ColorData Theory.ColorInverse Theory.ColorFamilies
  Theory.ColorOrder Theory.ColorPerturb

variable {α : Type} [DecidableEq α] [Fintype α] {r : ℕ}

/-- All the axis labels in a decoded palette, in the mask coordinates
used by the Walsh equations. -/
structure Labels (g : Frame r) (u : α → Tuple r) (D : Book α)
    (B : Finset ℕ) (f : Finset α → Finset ℕ) (v : ℕ → Tuple r) : Prop where
  cells : ∀ y ∈ B, v y ∈ g.points
  part : ∀ (i : Fin r) (z : Mask), z ⊆ range g.height →
    (univ.filter fun x => u x i = z) ∈ D.names ∧
    f (univ.filter fun x => u x i = z) = B.filter fun y => v y i = z

structure Match (g : Frame r) (u : α → Tuple r) (D : Book α)
    (B : Finset ℕ) (f : Finset α → Finset ℕ) (v : ℕ → Tuple r) : Prop
    extends Labels g u D B f v where
  marginal : ∀ (i : Fin r) (z : Mask), z ⊆ range g.height →
    2^g.height * (B.filter fun y => v y i = z).card = B.card

theorem lookup (g : Frame r) (u : α → Tuple r) (i : Fin r)
    (p : Mask → Prop) [DecidablePred p] :
    LogicCert 4 (fun D B f => ∀ v, Labels g u D B f v →
      f (univ.filter fun x => p (u x i)) = B.filter fun y => p (v y i)) := by
  apply (LogicCert.name (univ.filter fun x => p (u x i))).imp
  intro D B f e h v hv
  ext y
  by_cases hy : y ∈ B
  · obtain ⟨a,b⟩ := hv.part i (v y i) ((g.on_cube.mp (hv.cells y hy)) i)
    have mem : y ∈ f (univ.filter fun x => u x i = v y i) := by
      rw [b]; exact mem_filter.mpr ⟨hy,rfl⟩
    rw [mem_filter,and_iff_right hy]
    constructor
    · intro hi
      by_contra hno
      refine disjoint_left.mp (e.disj _ a _ h ?_) mem hi
      exact disjoint_left.mpr fun _ hm hj =>
        hno ((mem_filter.mp hm).2 ▸ (mem_filter.mp hj).2)
    · intro hp
      refine e.incl _ a _ h ?_ mem
      exact fun x hx => mem_filter.mpr ⟨mem_univ _,by rw [(mem_filter.mp hx).2]; exact hp⟩
  · exact iff_of_false (fun k => hy (e.sub _ h k)) (fun k => hy (mem_filter.mp k).1)

section Fibers

variable {ι : Type} [DecidableEq ι]

def fiber (u : α → ι) (z : ι) := univ.filter fun x => u x = z
def slice (u : α → ι) (I : Finset ι) := univ.filter fun x => u x ∈ I

theorem cover (u : α → ι) (I : Finset ι) :
    LogicCert (I.card*13) (fun D _ f =>
      (∀ z ∈ I, fiber u z ∈ D.names) ∧
      (∀ x ∈ f (slice u I), ∃ z ∈ I, x ∈ f (fiber u z)) ∧
      (f (slice u I)).card = ∑ z ∈ I, (f (fiber u z)).card) := by
  induction I using Finset.induction_on with
  | empty =>
    rw [card_empty,zero_mul]
    exact LogicCert.free fun _ _ _ h => by simp [slice,h.zero]
  | @insert z I h ih =>
    have d : Disjoint (slice u I) (fiber u z) := by
      apply disjoint_left.mpr
      intro x hs hx
      exact h ((mem_filter.mp hx).2 ▸ (mem_filter.mp hs).2)
    have e : slice u (insert z I) = slice u I ∪ fiber u z := by
      ext x
      simp [slice,fiber,or_comm]
    rw [card_insert_of_notMem h,Nat.add_mul,Nat.one_mul]
    apply (ih.and (LogicCert.split d)).imp
    intro D B f _ hh
    obtain ⟨⟨a,b,c⟩,_,j,_,dj,un⟩ := hh
    rw [e,← un,card_union_of_disjoint dj,c,sum_insert h,Nat.add_comm]
    refine ⟨?_,?_,rfl⟩
    · intro k hk
      rcases mem_insert.mp hk with rfl|hk
      · exact j
      · exact a k hk
    · intro x hx
      rcases mem_union.mp hx with hs|hz
      · obtain ⟨k,hk,hh⟩ := b _ hs
        exact ⟨k,mem_insert_of_mem hk,hh⟩
      · exact ⟨z,mem_insert_self z I,hz⟩

end Fibers

/-- Explicit labels on a new palette, including the prescribed
cardinality of every marginal. -/
theorem decoded {ι : Type} [DecidableEq ι] [Nonempty ι] (u : α → ι) (I : Finset ι)
    (inside : ∀ x, u x ∈ I)
    (sizes : ∀ z ∈ I, I.card * (fiber u z).card = (univ : Finset α).card) :
    LogicCert (I.card*13) (fun D B f => ∃ v : ℕ → ι,
      (∀ x ∈ B, v x ∈ I) ∧
      ∀ z ∈ I, fiber u z ∈ D.names ∧ f (fiber u z) = B.filter (fun y => v y = z) ∧
        (Reads D B f → I.card * (f (fiber u z)).card = B.card)) := by
  apply (cover u I).imp
  intro D B f h aux
  obtain ⟨a,b,c⟩ := aux
  have eq : slice u I = univ := by ext; simp [slice,inside]
  rw [eq,h.full] at b c
  have choose' (y : ℕ) : ∃ z, y ∈ B → z ∈ I ∧ y ∈ f (fiber u z) := by
    by_cases hy : y ∈ B
    · obtain ⟨z,hz,hh⟩ := b y hy
      exact ⟨z,fun _ => ⟨hz,hh⟩⟩
    · exact ⟨Classical.arbitrary ι,fun k => (hy k).elim⟩
  choose v hv using choose'
  refine ⟨v,fun y hy => (hv y hy).1,?_⟩
  intro z hz
  refine ⟨a z hz,?_,?_⟩
  · ext y
    rw [mem_filter]
    constructor
    · intro hy
      have yb := h.sub _ (a z hz) hy
      obtain ⟨k,hyv⟩ := hv y yb
      refine ⟨yb,?_⟩
      by_contra ne
      have d : Disjoint (fiber u (v y)) (fiber u z) := by
        exact disjoint_left.mpr fun _ l r' =>
          ne ((mem_filter.mp l).2.symm.trans (mem_filter.mp r').2)
      exact disjoint_left.mp (h.disj _ (a _ k) _ (a _ hz) d) hyv hy
    · rintro ⟨yb,rfl⟩
      exact (hv y yb).2
  intro exactRead
  have ip : 0 < I.card := card_pos.mpr ⟨z,hz⟩
  have equal (w : ι) (hw : w ∈ I) : (f (fiber u w)).card = (f (fiber u z)).card :=
    exactRead.eq_size (a w hw) (a z hz) (Nat.eq_of_mul_eq_mul_left ip ((sizes w hw).trans (sizes z hz).symm))
  rw [c,Finset.sum_congr rfl equal,Finset.sum_const,nsmul_eq_mul,Nat.cast_id]

theorem frame (g : Frame r) (u : α → Tuple r) (inside : ∀ x, u x ∈ g.points)
    (sizes : ∀ (i : Fin r) (z : Mask), z ⊆ range g.height →
      2^g.height * (fiber (fun x => u x i) z).card = (univ : Finset α).card) :
    LogicCert (r*(2^g.height*13)) (fun D B f => ∃ v, Labels g u D B f v ∧ (Reads D B f → Match g u D B f v)) := by
  let I := (range g.height).powerset
  have ic : I.card = 2^g.height := by simp [I]
  have allAxes (i : Fin r) (_ : i ∈ (univ : Finset (Fin r))) :=
    decoded (fun x => u x i) I
      (fun x => mem_powerset.mpr ((g.on_cube.mp (inside x)) i))
      (fun z hz => by rw [ic]; exact sizes i z (mem_powerset.mp hz))
  have h := LogicCert.all univ allAxes
  rw [card_univ,Fintype.card_fin,ic] at h
  apply h.imp
  intro D B f _ e
  choose w hw using fun i => e i (mem_univ i)
  have label : Labels g u D B f (fun y i => w i y) := by
    refine ⟨?_,?_⟩
    · intro y hy
      exact g.on_cube.mpr fun i => mem_powerset.mp ((hw i).1 y hy)
    · intro i z hz
      have a := (hw i).2 z (mem_powerset.mpr hz)
      exact ⟨a.1,a.2.1⟩
  refine ⟨_,label,fun hread => ⟨label,?_⟩⟩
  · intro i z hz
    obtain ⟨_,eq,card⟩ := (hw i).2 z (mem_powerset.mpr hz)
    rw [eq] at card
    exact card hread

def Choice (g : Frame r) (u : α → Tuple r) (D : Book α) (B : Finset ℕ)
    (f : Finset α → Finset ℕ) (v : ℕ → Tuple r) : Prop :=
  Labels g u D B f v ∧ (Reads D B f → Match g u D B f v)

theorem choices {gs : List (Frame r)} {U : Frame r → α → Tuple r}
    {hr : 0 < r} {A : ℤ} {k : ℕ} (t : Table hr gs A k univ U)
    {H : ℕ} (ht : ∀ g ∈ gs, g.height ≤ H) :
    LogicCert (gs.length*(r*(2^H*13))) (fun D B f =>
      ∃ V : Frame r → ℕ → Tuple r, ∀ g ∈ gs, Choice g (U g) D B f (V g)) := by
  classical
  have each (g : Frame r) (h : g ∈ gs.toFinset) :
      LogicCert (r*(2^H*13)) (fun D B f => ∃ v, Choice g (U g) D B f v) := by
    have hg := List.mem_toFinset.mp h
    apply (frame g (U g) (fun x => t.cells g hg x (mem_univ x)) (t.marginal g hg)).mono
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (ht g hg)))
  have all := LogicCert.all gs.toFinset each
  apply (all.mono (Nat.mul_le_mul_right _ (List.toFinset_card_le _))).imp
  intro D B f _ e
  have get (g : Frame r) : ∃ v, g ∈ gs → Choice g (U g) D B f v := by
    by_cases hg : g ∈ gs
    · obtain ⟨v,hv⟩ := e g (List.mem_toFinset.mpr hg)
      exact ⟨v,fun _ => hv⟩
    · exact ⟨fun _ => origin _,fun h => (hg h).elim⟩
  exact Classical.axiomOfChoice get

theorem grids {gs : List (Frame r)} {U : Frame r → α → Tuple r}
    {hr : 0 < r} {A : ℤ} {k : ℕ} (t : Table hr gs A k univ U)
    {H : ℕ} (ht : ∀ g ∈ gs, g.height ≤ H) :
    Cert (gs.length*(r*(2^H*13))) (fun D B f =>
      ∃ V : Frame r → ℕ → Tuple r, ∀ g ∈ gs, Match g (U g) D B f (V g)) := by
  apply (choices t ht).cert.imp
  rintro _ _ _ h ⟨V,hV⟩
  exact ⟨V,fun g hg => (hV g hg).2 h⟩

end Theory.ColorAxis
end
