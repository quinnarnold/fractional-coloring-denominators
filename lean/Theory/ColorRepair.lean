module
public import Theory.GraphThreshold
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

@[expose] public section

/-!
# Repair of one shared color

We use the graph relation, multicoloring and optimality definitions of
Theory.GraphEdge. The new coloring is built in two copies of the original
palette, then renumbered. Two colors in the second copy are deleted by
Stahl's map. Its disjointness property must work across subset sizes.

* `repair` constructs a (6q−2 : 2q−1) coloring from a (3q : q)
  coloring with one common color, at every q ≥ 1.
* `Cycle.overlap` is the cycle inequality for arbitrary terminals.
  `Triangles.upper` gives the reverse overlap bound at ratio three.
* `Example.sharp` proves the matching finite example with 5q+2 vertices
  for q ≥ 2. `Example.chromatic` gives the two ordinary chromatic numbers.
  `UnitExample` checks the deleted-edge example for q = 1.

All comparisons of ratios are cross-multiplied. No equivalence between
multicoloring and the real fractional covering program is required.
The attachment to large grids and its limiting cost are outside this file.
-/

namespace Theory.ColorRepair

open Finset Theory.GraphEdge

variable {W : Type} {G : W → W → Prop} {n t q : ℕ} {u v : W} {F : W → Finset ℕ}

/-- Trim each set to exactly t colors and rename a finite palette by
consecutive natural numbers. All disjointness constraints are preserved. -/
theorem realize {C : Type} [DecidableEq C] {A : Finset C} {f : W → Finset C}
    (cover : ∀ i, f i ⊆ A) (count : ∀ i, t ≤ (f i).card)
    (proper : ∀ i j, G i j → Disjoint (f i) (f j)) :
    ∃ g, Colouring G A.card t g := by
  choose s sub size using fun i => exists_subset_card_eq (count i)
  have incl (i) : s i ⊆ A := (sub i).trans (cover i)
  let e := Fintype.equivFinOfCardEq (Fintype.card_coe A)
  let label (x : C) := if hx : x ∈ A then (e ⟨x,hx⟩).val else 0
  have inject : Set.InjOn label (↑A : Set C) := by
    intro x hx y hy eq
    change x ∈ A at hx
    change y ∈ A at hy
    simp only [label,dite_eq_left hx,dite_eq_left hy] at eq
    exact congrArg Subtype.val (e.injective (Fin.ext eq))
  refine ⟨fun i => (s i).image label, ?_, ?_, ?_⟩
  · intro i z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    rw [mem_range]
    simp only [label,dite_eq_left (incl i hx)]
    exact (e ⟨x,incl i hx⟩).isLt
  · intro i
    exact (card_image_of_injOn (inject.mono (incl i))).trans (size i)
  · intro i j h
    apply disjoint_left.mpr
    intro z hz hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,eq⟩ := mem_image.mp hw
    have he : y = x := inject (incl j hy) (incl i hx) eq
    subst y
    exact disjoint_left.mp (proper i j h) (sub i hx) (sub j hy)

private theorem pair_disjoint {A B S T : Finset ℕ} (ab : Disjoint A B)
    (st : Disjoint S T) : Disjoint (A.disjSum S) (B.disjSum T) := by
  apply disjoint_left.mpr
  rintro (x|x) h g
  · exact disjoint_left.mp ab (inl_mem_disjSum.mp h) (inl_mem_disjSum.mp g)
  · exact disjoint_left.mp st (inr_mem_disjSum.mp h) (inr_mem_disjSum.mp g)

section Selector

variable {D M X Y : Finset ℕ} {a : ℕ}

/-- D is the set of colors outside the two endpoint sets. M is a
two-element subset of D. Keep colors outside D. When X has fewer
colors than D, its part inside D loses one if nonempty and the
result avoids M. -/
def second (D M X : Finset ℕ) : Finset ℕ :=
  if Disjoint X M then
    if h : (X ∩ D).Nonempty then X.erase ((X ∩ D).min' h) else X
  else if M ⊆ X then
    if h : (D \ X).Nonempty then insert ((D \ X).min' h) (X \ M) else X \ M
  else X \ M

theorem second_of_disjoint (h : Disjoint X D) (hd : M ⊆ D) : second D M X = X := by
  have hc : ¬(X ∩ D).Nonempty := by
    rw [disjoint_iff_inter_eq_empty.mp h]
    simp
  simp [second, h.mono_right hd, hc]

theorem second_subset : second D M X ⊆ (X ∪ D) \ M := by
  intro a ha
  unfold second at ha
  split at ha
  · rename_i h
    have hx : a ∈ X := by
      split at ha
      · exact (mem_erase.mp ha).2
      · exact ha
    exact mem_sdiff.mpr ⟨mem_union_left _ hx,disjoint_left.mp h hx⟩
  · split at ha
    · rename_i sub
      split at ha
      · rename_i hn
        rcases mem_insert.mp ha with rfl|ha
        · have m := mem_sdiff.mp ((D \ X).min'_mem hn)
          exact mem_sdiff.mpr ⟨mem_union_right _ m.1,fun h => m.2 (sub h)⟩
        exact sdiff_subset_sdiff (subset_union_left) (Subset.refl _) ha
      exact sdiff_subset_sdiff (subset_union_left) (Subset.refl _) ha
    exact sdiff_subset_sdiff (subset_union_left) (Subset.refl _) ha

theorem second_card (hp : M.card = 2) (hx : X.card < D.card) :
    X.card ≤ (second D M X).card + 1 := by
  have hn : (D \ X).Nonempty := sdiff_nonempty.mpr fun h => (not_le.mpr hx) (card_le_card h)
  have cs := card_sdiff_add_card_inter X M
  unfold second
  split
  · split
    · rename_i h
      have h₀ := (mem_inter.mp ((X ∩ D).min'_mem h)).1
      exact le_of_eq (card_erase_add_one h₀).symm
    · omega
  split
  · rename_i h
    have ho : (D \ X).min' hn ∉ X \ M :=
      fun h' => (mem_sdiff.mp ((D \ X).min'_mem hn)).2 (mem_sdiff.mp h').1
    rw [card_insert_of_notMem ho]
    have le := card_le_card (inter_subset_right (s₁ := X) (s₂ := M))
    omega
  · rename_i h
    have lt : (X ∩ M).card < M.card := by
      by_contra! nlt
      have e := eq_of_subset_of_card_le inter_subset_right nlt
      exact h (e ▸ (inter_subset_left : X ∩ M ⊆ X))
    omega

private theorem added (ha : a ∈ second D M X) (hx : a ∉ X) :
    M ⊆ X ∧ a ∈ D ∧ ∀ b ∈ D \ X, a ≤ b := by
  unfold second at ha
  split at ha
  · split at ha
    · exact (hx (mem_erase.mp ha).2).elim
    · exact (hx ha).elim
  split at ha
  · rename_i sub
    split at ha
    · rename_i h
      rcases mem_insert.mp ha with rfl|ha
      · exact ⟨sub,(mem_sdiff.mp ((D \ X).min'_mem h)).1,fun b hb => min'_le _ b hb⟩
      exact (hx (mem_sdiff.mp ha).1).elim
    exact (hx (mem_sdiff.mp ha).1).elim
  exact (hx (mem_sdiff.mp ha).1).elim

/-- Extra colors chosen outside X can only collide with the minimum
that is removed from the other set. -/
private theorem deleted (h : Disjoint X Y) (ha : a ∈ second D M X) (hx : a ∉ X) :
    a ∉ second D M Y := by
  obtain ⟨hp,hd,least⟩ := added ha hx
  have hh : Disjoint Y M := h.symm.mono_right hp
  rw [second,ite_eq_left hh]
  by_cases hy : a ∈ Y
  · have hm : a ∈ Y ∩ D := mem_inter.mpr ⟨hy,hd⟩
    have hn : (Y ∩ D).Nonempty := ⟨a,hm⟩
    have eq : a = (Y ∩ D).min' hn := by
      apply le_antisymm _ (min'_le _ _ hm)
      apply least
      obtain ⟨mY,mD⟩ := mem_inter.mp ((Y ∩ D).min'_mem hn)
      exact mem_sdiff.mpr ⟨mD,disjoint_left.mp h.symm mY⟩
    rw [dite_eq_left hn]
    exact fun he => (mem_erase.mp he).1 eq
  split
  · exact fun he => hy (mem_erase.mp he).2
  exact hy

theorem second_disjoint (D M : Finset ℕ) (h : Disjoint X Y) :
    Disjoint (second D M X) (second D M Y) := by
  apply disjoint_left.mpr
  intro a hx hy
  by_cases ha : a ∈ X
  · exact deleted h.symm hy (disjoint_left.mp h ha) hx
  exact deleted h hx ha hy

end Selector

private theorem opposite {A B : Finset ℕ} {c : ℕ} (h : A ∩ B = {c}) :
    Disjoint (A.erase c) B ∧ Disjoint A (B.erase c) := by
  have d : ∀ a ∈ A, a ∈ B → a = c := fun a ha hb =>
    mem_singleton.mp (h ▸ mem_inter.mpr ⟨ha,hb⟩)
  exact ⟨disjoint_left.mpr fun {a} ha hb =>
    (mem_erase.mp ha).1 (d a (mem_erase.mp ha).2 hb),
    disjoint_left.mpr fun {a} ha hb =>
    (mem_erase.mp hb).1 (d a ha (mem_erase.mp hb).2)⟩

/-- One shared color at multiplicity q. No optimality or minimality
assumption is required. The proof also works for q = 1. -/
theorem repair (h : Colouring G (3*q) q F) (ne : u ≠ v) (hq : 0 < q)
    (one : (F u ∩ F v).card = 1) :
    ∃ g, Colouring (AddEdge G u v) (6*q-2) (2*q-1) g := by
  classical
  obtain ⟨sub,size,edge⟩ := h
  let A := range (3*q)
  let D := A \ (F u ∪ F v)
  have dA : D ⊆ A := sdiff_subset
  have dc : D.card = q+1 := by
    have hc := card_union_add_card_inter (F u) (F v)
    rw [one,size,size] at hc
    rw [show D = A \ (F u ∪ F v) from rfl,
      card_sdiff_of_subset (union_subset (sub u) (sub v)),card_range]
    omega
  obtain ⟨M,pd,pc⟩ := exists_subset_card_eq (show 2 ≤ D.card by omega)
  obtain ⟨c,ec⟩ := card_eq_one.mp one
  have cm : c ∈ F u ∩ F v := ec.symm ▸ mem_singleton_self c
  obtain ⟨cu,cv⟩ := mem_inter.mp cm
  have old : Disjoint (F u ∪ F v) D := disjoint_sdiff
  have uD := second_of_disjoint (old.mono_left subset_union_left) pd
  have vD := second_of_disjoint (old.mono_left subset_union_right) pd
  -- Delete opposite copies of c at the endpoints. The remaining
  -- vertices can trim any surplus after disjointness is established.
  let L (i : W) := if i = v then (F i).erase c else F i
  let R (i : W) := if i = u then (second D M (F i)).erase c else second D M (F i)
  let g (i : W) := (L i).disjSum (R i)
  let B := A.disjSum (A \ M)
  have bc : B.card = 6*q-2 := by
    rw [show B = A.disjSum (A \ M) from rfl,card_disjSum,
      card_sdiff_of_subset (pd.trans dA),card_range,pc]
    omega
  have ll (i) : L i ⊆ F i := by
    unfold L
    split
    · exact erase_subset _ _
    exact Subset.refl _
  have rr (i) : R i ⊆ second D M (F i) := by
    unfold R
    split
    · exact erase_subset _ _
    exact Subset.refl _
  have cover (i) : g i ⊆ B := by
    refine disjSum_mono ((ll i).trans (sub i)) ((rr i).trans ?_)
    exact second_subset.trans (sdiff_subset_sdiff (union_subset (sub i) dA) (Subset.refl _))
  have count (i) : 2*q-1 ≤ (g i).card := by
    rw [show g i = (L i).disjSum (R i) from rfl,card_disjSum]
    by_cases hi : i = u
    · subst i
      simp [L,R,ne,uD,card_erase_of_mem cu,size]
      omega
    by_cases hi' : i = v
    · subst i
      simp [L,R,ne.symm,vD,card_erase_of_mem cv,size]
      omega
    have bound := second_card pc (X:=F i) (show (F i).card < D.card by rw [size,dc]; omega)
    rw [size] at bound
    simp only [L,R,ite_eq_right hi,ite_eq_right hi',size]
    omega
  have fresh : Disjoint (g u) (g v) := by
    have ds := opposite ec
    simp only [g,L,R,ite_eq_right ne,ite_eq_right ne.symm,uD,vD]
    exact pair_disjoint ds.2 ds.1
  rw [← bc]
  apply realize cover count
  intro i j e
  rcases e with adj | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact pair_disjoint ((edge _ _ adj).mono (ll i) (ll j))
      ((second_disjoint D M (edge _ _ adj)).mono (rr i) (rr j))
  · exact fresh
  exact fresh.symm

theorem optimal_bound {a b : ℕ} (h : Colouring G (3*q) q F) (ne : u ≠ v) (hq : 0 < q)
    (one : (F u ∩ F v).card = 1) (opt : Optimal (AddEdge G u v) a b) :
    a*(2*q-1) ≤ b*(6*q-2) := by
  obtain ⟨_,hg⟩ := repair h ne hq one
  exact opt.2.1 (by omega) hg

/-! ## The terminal inequality on an odd cycle -/

abbrev Idx (q : ℕ) := Fin (2*q-1)

/-- Each cycle vertex has one incident key. Keys may repeat and only
the edge restrictions used by the bound are assumed. A permutation
of the vertices taking each to a neighbor suffices. -/
structure Cycle (q n t : ℕ) (B U V : Finset ℕ) where
  pos : 0 < q
  row : Idx q → Finset ℕ
  key : Idx q → Finset ℕ
  next : Idx q ≃ Idx q
  star : Idx q
  bSize : B.card = t
  vSize : V.card = t
  bIn : B ⊆ range n
  vIn : V ⊆ range n
  rowIn : ∀ i, row i ⊆ range n
  keyIn : ∀ i, key i ⊆ range n
  rowSize : ∀ i, (row i).card = t
  keySize : ∀ i, (key i).card = t
  around : ∀ i, Disjoint (row i) (row (next i))
  attach : ∀ i, Disjoint (row i) (key i)
  vKey : ∀ i, Disjoint V (key i)
  bKey : ∀ i, i ≠ star → Disjoint B (key i)
  uKey : Disjoint U (key star)

namespace Cycle

private def bit (X : Finset ℕ) (a : ℕ) : ℕ := if a ∈ X then 1 else 0

private theorem bit_edge {X Y : Finset ℕ} (d : Disjoint X Y) (a : ℕ) :
    bit X a + bit Y a ≤ 1 := by
  by_cases h : a ∈ X
  · simp [bit,h,disjoint_left.mp d h]
  simp [bit,h]
  split <;> omega

private theorem bit_sum {X : Finset ℕ} (h : X ⊆ range n) :
    ∑ a ∈ range n, bit X a = X.card := by
  simp [bit,inter_eq_right.mpr h]

variable {B U V : Finset ℕ} (C : Cycle q n t B U V)
include C

private theorem independence (a : ℕ) : ∑ i, bit (C.row i) a ≤ q-1 := by
  have h := sum_le_sum (s:=univ) fun i _ => bit_edge (C.around i) a
  have perm := C.next.sum_comp (fun i => bit (C.row i) a)
  rw [sum_add_distrib,perm] at h
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,mul_one] at h
  omega

private theorem point (a : ℕ) :
    (∑ i, bit (C.row i) a) + (∑ i, bit (C.key i) a) +
      (q-1)*bit B a + q*bit V a + bit (B ∩ U) a ≤
      (2*q-1) + q*bit (B ∩ V) a := by
  have hq := C.pos
  have cyc := C.independence a
  by_cases hb : a ∈ B
  · have keys : (∑ i, bit (C.key i) a) = bit (C.key C.star) a := by
      apply sum_eq_single C.star
      · intro j _ ne
        simp [bit,disjoint_left.mp (C.bKey j ne) hb]
      · simp
    have star := bit_edge C.uKey a
    rw [keys]
    simp only [bit,mem_inter,hb,true_and,ite_true,mul_one] at star cyc ⊢
    omega
  by_cases hv : a ∈ V
  · have keys : ∑ i, bit (C.key i) a = 0 := sum_eq_zero fun i _ => by
      simp [bit,disjoint_left.mp (C.vKey i) hv]
    rw [keys]
    simp only [bit,mem_inter,hb,hv,false_and,ite_true,ite_false,mul_one,mul_zero] at cyc ⊢
    omega
  have blocks := sum_le_sum (s:=univ) fun i _ => bit_edge (C.attach i) a
  rw [sum_add_distrib] at blocks
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,mul_one] at blocks
  simp only [bit,mem_inter,hb,hv,false_and,ite_false,mul_zero,add_zero] at blocks ⊢
  exact blocks

/-- In normalized notation x ≤ q y + (2q−1)δ. This version is
cross-multiplied so it covers every ambient palette n. -/
theorem overlap :
    (2*q-1)*(3*t) + (B ∩ U).card ≤ (2*q-1)*n + q*(B ∩ V).card := by
  have total := sum_le_sum (s:=range n) fun a _ => C.point a
  have counted (R : Idx q → Finset ℕ) (inside : ∀ i, R i ⊆ range n)
      (size : ∀ i, (R i).card = t) :
      (∑ a ∈ range n, ∑ i, bit (R i) a) = (2*q-1)*t := by
    rw [sum_comm]
    have hs (i) : ∑ a ∈ range n, bit (R i) a = t := (bit_sum (inside i)).trans (size i)
    simp only [hs,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  have bu : B ∩ U ⊆ range n := inter_subset_left.trans C.bIn
  have bv : B ∩ V ⊆ range n := inter_subset_left.trans C.bIn
  simp only [sum_add_distrib,← mul_sum,counted C.row C.rowIn C.rowSize,
    counted C.key C.keyIn C.keySize,bit_sum C.bIn,bit_sum C.vIn,bit_sum bu,bit_sum bv,
    C.bSize,C.vSize,sum_const,card_range,nsmul_eq_mul,Nat.cast_id] at total
  have e : (q-1)*t + q*t = (2*q-1)*t := by
    rw [← Nat.add_mul,show q-1+q = 2*q-1 by omega]
  rw [Nat.add_assoc _ ((q-1)*t) (q*t),e,Nat.mul_comm n] at total
  nlinarith

/-- If the terminal is B itself, any coloring using 3t colors has
at least t/q colors common to B and V. -/
theorem old (hn : n = 3*t) (hu : U = B) : t ≤ q*(B ∩ V).card := by
  have h := C.overlap
  rw [hn,hu,inter_self,C.bSize] at h
  omega

/-- If B and V conflict, every coloring pays the full lower bound. -/
theorem new (hu : U = B) (edge : Disjoint B V) :
    (6*q-2)*t ≤ (2*q-1)*n := by
  have h := C.overlap
  rw [hu,inter_self,C.bSize,disjoint_iff_inter_eq_empty.mp edge,card_empty,
    mul_zero,add_zero] at h
  have pos := C.pos
  rw [show 6*q-2 = (2*q-1)*3 + 1 by omega,Nat.add_mul,one_mul,Nat.mul_assoc]
  exact h

end Cycle

/-! ## The triangles forcing equality -/

abbrev Label (q : ℕ) := Fin (q+1)

/-- The q+1 pairs of triangles can be considered separately from
the cycle. Only the indicated edges and cardinalities are needed. -/
structure Triangles (q n t : ℕ) (B V : Finset ℕ) where
  key : Label q → Finset ℕ
  left : Label q → Finset ℕ
  right : Label q → Finset ℕ
  keyIn : ∀ d, key d ⊆ range n
  leftIn : ∀ d, left d ⊆ range n
  rightIn : ∀ d, right d ⊆ range n
  keySize : ∀ d, (key d).card = t
  leftSize : ∀ d, (left d).card = t
  rightSize : ∀ d, (right d).card = t
  bKey : ∀ d, Disjoint B (key d)
  vKey : ∀ d, Disjoint V (key d)
  bRight : ∀ d, Disjoint B (right d)
  vLeft : ∀ d, Disjoint V (left d)
  keyLeft : ∀ d, Disjoint (key d) (left d)
  keyRight : ∀ d, Disjoint (key d) (right d)
  cross : ∀ d e, d ≠ e → Disjoint (left d) (right e)

namespace Triangles

private theorem fill {A K X : Finset ℕ} (a : A ⊆ range (3*t))
    (k : K ⊆ range (3*t)) (x : X ⊆ range (3*t))
    (sa : A.card = t) (sk : K.card = t) (sx : X.card = t)
    (ak : Disjoint A K) (ax : Disjoint A X) (kx : Disjoint K X) :
    range (3*t) \ (A ∪ K) ⊆ X := by
  have h : A ∪ (K ∪ X) = range (3*t) := by
    apply eq_of_subset_of_card_le (union_subset a (union_subset k x))
    rw [card_range,card_union_of_disjoint (disjoint_union_right.mpr ⟨ak,ax⟩),
      card_union_of_disjoint kx,sa,sk,sx]
    omega
  intro z hz
  obtain ⟨inR,out⟩ := mem_sdiff.mp hz
  rw [← h,mem_union,mem_union] at inR
  rw [mem_union] at out
  tauto

variable {B V : Finset ℕ} (T : Triangles q (3*t) t B V)
include T

/-- Each key leaves y unused colors outside both terminals.
The left-right edges force the q+1 unused sets to be disjoint. -/
theorem upper (b : B ⊆ range (3*t)) (v : V ⊆ range (3*t))
    (sb : B.card = t) (sv : V.card = t) : q*(B ∩ V).card ≤ t := by
  let A := range (3*t) \ (B ∪ V)
  have ca : A.card = t + (B ∩ V).card := by
    have h := card_union_add_card_inter B V
    rw [sb,sv] at h
    rw [show A = range (3*t) \ (B ∪ V) from rfl,
      card_sdiff_of_subset (union_subset b v),card_range]
    omega
  have sub (d) : T.key d ⊆ A := by
    intro z hz
    exact mem_sdiff.mpr ⟨T.keyIn d hz,
      disjoint_right.mp (disjoint_union_left.mpr ⟨T.bKey d,T.vKey d⟩) hz⟩
  let H (d) := A \ T.key d
  have hc (d) : (H d).card = (B ∩ V).card := by
    rw [show H d = A \ T.key d from rfl,card_sdiff_of_subset (sub d),T.keySize,ca]
    omega
  have left (d) : H d ⊆ T.left d := by
    apply Subset.trans _ (fill v (T.keyIn d) (T.leftIn d) sv (T.keySize d)
      (T.leftSize d) (T.vKey d) (T.vLeft d) (T.keyLeft d))
    intro z hz
    simp only [H,A,mem_sdiff,mem_union] at hz ⊢
    tauto
  have right (d) : H d ⊆ T.right d := by
    apply Subset.trans _ (fill b (T.keyIn d) (T.rightIn d) sb (T.keySize d)
      (T.rightSize d) (T.bKey d) (T.bRight d) (T.keyRight d))
    intro z hz
    simp only [H,A,mem_sdiff,mem_union] at hz ⊢
    tauto
  have sep : (↑(univ : Finset (Label q)) : Set (Label q)).PairwiseDisjoint H :=
    fun d _ e _ ne => (T.cross d e ne).mono (left d) (right e)
  have cov : univ.biUnion H ⊆ A := by
    intro z hz
    obtain ⟨d,_,hm⟩ := mem_biUnion.mp hz
    exact (mem_sdiff.mp hm).1
  have total := card_le_card cov
  rw [card_biUnion sep,ca] at total
  simp only [hc,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,
    Nat.add_mul,one_mul] at total
  omega

theorem exact_overlap (C : Cycle q (3*t) t B B V) :
    t = q*(B ∩ V).card :=
  le_antisymm (C.old rfl rfl) (T.upper C.bIn C.vIn C.bSize C.vSize)

theorem period (C : Cycle q (3*t) t B B V) : q ∣ t := ⟨_,T.exact_overlap C⟩

end Triangles

/-! ## Exact examples -/

/-- Repeating each color m times preserves all edges. -/
theorem repeat_coloring (h : Colouring G n t F) (m : ℕ) :
    ∃ g, Colouring G (n*m) (t*m) g := by
  let A := range n ×ˢ range m
  let f (i) := F i ×ˢ range m
  have c : A.card = n*m := by simp [A]
  rw [← c]
  apply realize (f:=f)
  · intro i z hz
    exact mem_product.mpr ⟨h.1 i (mem_product.mp hz).1,(mem_product.mp hz).2⟩
  · intro i
    simp [f,h.2.1 i]
  · intro i j e
    exact disjoint_left.mpr fun _ hi hj => disjoint_left.mp (h.2.2 i j e)
      (mem_product.mp hi).1 (mem_product.mp hj).1

namespace Example

/-- Two terminals, q+1 triples and 2q−3 additional cycle vertices. -/
abbrev Vertex (q : ℕ) := Bool ⊕ ((Fin 3 × Label q) ⊕ Fin (2*q-3))

theorem order (hq : 2 ≤ q) : Fintype.card (Vertex q) = 5*q+2 := by
  simp [Vertex,Label]
  omega

def B : Vertex q := .inl false
def V : Vertex q := .inl true
def K (d : Label q) : Vertex q := .inr (.inl (0,d))
def L (d : Label q) : Vertex q := .inr (.inl (1,d))
def R (d : Label q) : Vertex q := .inr (.inl (2,d))

/-- Position 0 is special. Then alternate between 1 and 2. -/
def marker (i : ℕ) := if i = 0 then 0 else if i%2 = 1 then 1 else 2

def tag (hq : 2 ≤ q) (i : Idx q) : Label q :=
  ⟨marker i.val, by unfold marker; split_ifs <;> omega⟩

def around (q : ℕ) : Idx q ≃ Idx q := finRotate (2*q-1)

private theorem rotate_aux {m : ℕ} (i : Fin m) :
    (finRotate m i).val = i.val + 1 ∨
      (i.val+1=m ∧ (finRotate m i).val = 0) := by
  cases m with
  | zero => exact i.elim0
  | succ n =>
    rw [coe_finRotate]
    split
    · rename_i e
      simp [e]
    · exact Or.inl rfl

private theorem rotate (i : Idx q) :
    (around q i).val = i.val + 1 ∨
      (i.val+1=2*q-1 ∧ (around q i).val = 0) := rotate_aux i

theorem marker_edge (hq : 2 ≤ q) (i : Idx q) :
    marker i.val ≠ marker (around q i).val := by
  have h := rotate i
  unfold marker
  split_ifs <;> omega

/-- The first two cycle vertices use members of the triples. -/
def row (hq : 2 ≤ q) (i : Idx q) : Vertex q :=
  if i.val = 0 then L (tag hq i)
  else if i.val = 1 then R (tag hq i)
  else .inr (.inr ⟨i.val-2,by omega⟩)

/-- All directed generators of the undirected edge relation. -/
inductive Link (hq : 2 ≤ q) : Vertex q → Vertex q → Prop where
  | bk (d) : Link hq B (K d)
  | vk (d) : Link hq V (K d)
  | br (d) : Link hq B (R d)
  | vl (d) : Link hq V (L d)
  | kl (d) : Link hq (K d) (L d)
  | kr (d) : Link hq (K d) (R d)
  | lr (d e) (ne : d ≠ e) : Link hq (L d) (R e)
  | cycle (i) : Link hq (row hq i) (row hq (around q i))
  | key (i) : Link hq (row hq i) (K (tag hq i))

def graph (hq : 2 ≤ q) (x y : Vertex q) := Link hq x y ∨ Link hq y x

theorem symmetric (hq : 2 ≤ q) {x y} (h : graph hq x y) : graph hq y x := h.symm

variable {hq : 2 ≤ q} {f : Vertex q → Finset ℕ}

def cycle_of_coloring (h : Colouring (graph hq) n t f) : Cycle q n t (f B) (f B) (f V) where
  pos := by omega
  row i := f (row hq i)
  key i := f (K (tag hq i))
  next := around q
  star := ⟨0,by omega⟩
  bSize := h.2.1 _
  vSize := h.2.1 _
  bIn := h.1 _
  vIn := h.1 _
  rowIn _ := h.1 _
  keyIn _ := h.1 _
  rowSize _ := h.2.1 _
  keySize _ := h.2.1 _
  around i := h.2.2 _ _ (.inl (.cycle i))
  attach i := h.2.2 _ _ (.inl (.key i))
  vKey _ := h.2.2 _ _ (.inl (.vk _))
  bKey _ _ := h.2.2 _ _ (.inl (.bk _))
  uKey := h.2.2 _ _ (.inl (.bk _))

def triangles_of_coloring (h : Colouring (graph hq) n t f) : Triangles q n t (f B) (f V) where
  key d := f (K d)
  left d := f (L d)
  right d := f (R d)
  keyIn _ := h.1 _
  leftIn _ := h.1 _
  rightIn _ := h.1 _
  keySize _ := h.2.1 _
  leftSize _ := h.2.1 _
  rightSize _ := h.2.1 _
  bKey _ := h.2.2 _ _ (.inl (.bk _))
  vKey _ := h.2.2 _ _ (.inl (.vk _))
  bRight _ := h.2.2 _ _ (.inl (.br _))
  vLeft _ := h.2.2 _ _ (.inl (.vl _))
  keyLeft _ := h.2.2 _ _ (.inl (.kl _))
  keyRight _ := h.2.2 _ _ (.inl (.kr _))
  cross _ _ ne := h.2.2 _ _ (.inl (.lr _ _ ne))

theorem forced (h : Colouring (graph hq) (3*t) t f) :
    t = q*(f B ∩ f V).card :=
  (triangles_of_coloring h).exact_overlap (cycle_of_coloring h)

theorem old_lower (h : Colouring (graph hq) n t f) : 3*t ≤ n := by
  let d : Label q := ⟨0,by omega⟩
  have sub : f B ∪ (f (K d) ∪ f (R d)) ⊆ range n :=
    union_subset (h.1 B) (union_subset (h.1 _) (h.1 _))
  have count := card_le_card sub
  have dis : Disjoint (f B) (f (K d) ∪ f (R d)) := disjoint_union_right.mpr
    ⟨h.2.2 _ _ (.inl (.bk _)),h.2.2 _ _ (.inl (.br _))⟩
  rw [card_union_of_disjoint dis,card_union_of_disjoint (h.2.2 _ _ (.inl (.kr d))),
    h.2.1,h.2.1,h.2.1,card_range] at count
  omega

theorem new_lower (h : Colouring (AddEdge (graph hq) B V) n t f) :
    (6*q-2)*t ≤ (2*q-1)*n := by
  have old : Colouring (graph hq) n t f :=
    ⟨h.1,h.2.1,fun i j e => h.2.2 i j (.inl e)⟩
  exact (cycle_of_coloring old).new rfl (h.2.2 _ _ (.inr (.inl ⟨rfl,rfl⟩)))

/-! ### Arcs in the endpoint union

On a circle of length s = 2q−1 we advance by q−1 positions per
step. Two steps move one position backwards. Using separate formulas
for the two parities gives the intervals without modular division.
-/

def arc (q i : ℕ) : Finset ℕ :=
  if i%2 = 0 then range (q-1-i/2) ∪ Ico (2*q-1-i/2) (2*q-1)
  else Ico (q-1-i/2) (2*q-2-i/2)

theorem arc_card (hq : 2 ≤ q) {i : ℕ} (hi : i < 2*q-1) :
    (arc q i).card = q-1 := by
  unfold arc
  split
  · have d : Disjoint (range (q-1-i/2)) (Ico (2*q-1-i/2) (2*q-1)) := by
      simp only [disjoint_left,mem_range,mem_Ico]
      omega
    rw [card_union_of_disjoint d,card_range,Nat.card_Ico]
    omega
  rw [Nat.card_Ico]
  omega

theorem arc_in (q i : ℕ) : arc q i ⊆ range (2*q-1) := by
  intro x hx
  unfold arc at hx
  split at hx <;> simp only [mem_union,mem_range,mem_Ico] at * <;> omega

theorem arc_edge (hq : 2 ≤ q) (i : Idx q) :
    Disjoint (arc q i.val) (arc q (around q i).val) := by
  have hs := rotate i
  unfold arc
  split_ifs <;> simp only [disjoint_left,mem_union,mem_range,mem_Ico] <;> omega

def extra (q d : ℕ) := 2*q-1+d
def shared (q : ℕ) := 2*q-2
def outside (q : ℕ) := Ico (2*q-1) (3*q)

theorem extra_in (hq : 2 ≤ q) (d : Label q) :
    extra q d.val ∈ outside q := by
  simp only [outside,extra,mem_Ico]
  omega

theorem arc_extra (q i d : ℕ) : extra q d ∉ arc q i := by
  intro h
  have a := mem_range.mp (arc_in q i h)
  unfold extra at a
  omega

theorem zero_one (hq : 2 ≤ q) : Disjoint (arc q 0) (arc q 1) := by
  simp [disjoint_left,arc]
  omega

theorem arc_shared (hq : 2 ≤ q) {i : ℕ} (hi : i = 0 ∨ i = 1) :
    shared q ∉ arc q i := by
  rcases hi with rfl|rfl <;> simp [shared,arc]
  omega

def paint (q : ℕ) : Vertex q → Finset ℕ
  | .inl false => insert (shared q) (arc q 0)
  | .inl true => insert (shared q) (arc q 1)
  | .inr (.inl (j,d)) =>
      if j = 0 then (outside q).erase (extra q d.val)
      else if j = 1 then insert (extra q d.val) (arc q 0)
      else insert (extra q d.val) (arc q 1)
  | .inr (.inr i) => insert (extra q (marker (i.val+2))) (arc q (i.val+2))

theorem paint_row (hq : 2 ≤ q) (i : Idx q) :
    paint q (row hq i) = insert (extra q (marker i.val)) (arc q i.val) := by
  unfold row
  split
  · rename_i h
    simp [L,paint,tag,h]
  split
  · rename_i h
    simp [R,paint,tag,h]
  simp only [paint]
  rw [Nat.sub_add_cancel (show 2 ≤ i.val by omega)]

private theorem forms (hq : 2 ≤ q) (x : Vertex q) :
    x = B ∨ x = V ∨ (∃ d, x = K d) ∨ (∃ d, x = L d) ∨
      (∃ d, x = R d) ∨ ∃ i, x = row hq i := by
  rcases x with (b|⟨j,d⟩|a)
  · cases b
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · right; right
    rcases j with ⟨j,hj⟩
    match j with
    | 0 => exact .inl ⟨d,rfl⟩
    | 1 => exact .inr (.inl ⟨d,rfl⟩)
    | 2 => exact .inr (.inr (.inl ⟨d,rfl⟩))
    | j+3 => omega
  · refine .inr (.inr (.inr (.inr (.inr ⟨⟨a.val+2,by omega⟩,?_⟩))))
    simp [row]

private theorem width_arc {a i : ℕ} (hq : 2 ≤ q) (hi : i < 2*q-1)
    (ha : a ∈ range (3*q)) (out : a ∉ arc q i) :
    insert a (arc q i) ⊆ range (3*q) ∧ (insert a (arc q i)).card = q := by
  refine ⟨insert_subset ha ((arc_in q i).trans (range_mono (by omega))),?_⟩
  rw [card_insert_of_notMem out,arc_card hq hi]
  omega

theorem paint_size (hq : 2 ≤ q) (x : Vertex q) :
    paint q x ⊆ range (3*q) ∧ (paint q x).card = q := by
  have sub : outside q ⊆ range (3*q) := fun _ h => mem_range.mpr (mem_Ico.mp h).2
  have hc : shared q ∈ range (3*q) := mem_range.mpr (by unfold shared; omega)
  have hd (d) := sub (extra_in hq d)
  rcases forms hq x with rfl|rfl|⟨d,rfl⟩|⟨d,rfl⟩|⟨d,rfl⟩|⟨i,rfl⟩
  · exact width_arc hq (by omega : 0 < 2*q-1) hc (arc_shared hq (.inl rfl))
  · exact width_arc hq (by omega : 1 < 2*q-1) hc (arc_shared hq (.inr rfl))
  · change (outside q).erase (extra q d.val) ⊆ range (3*q) ∧
      ((outside q).erase (extra q d.val)).card = q
    refine ⟨(erase_subset _ _).trans sub,?_⟩
    rw [card_erase_of_mem (extra_in hq d),outside,Nat.card_Ico]
    omega
  · exact width_arc hq (by omega : 0 < 2*q-1) (hd d) (arc_extra _ _ _)
  · exact width_arc hq (by omega : 1 < 2*q-1) (hd d) (arc_extra _ _ _)
  · rw [paint_row]
    exact width_arc hq i.isLt (hd (tag hq i)) (arc_extra _ _ _)

private theorem reach {i a : ℕ} (ha : a ∈ arc q i) : a < 2*q-1 :=
  mem_range.mp (arc_in q i ha)

private theorem terminal_key (hq : 2 ≤ q) (i d : ℕ) :
    Disjoint (insert (shared q) (arc q i)) ((outside q).erase (extra q d)) := by
  apply disjoint_left.mpr
  intro a ha hk
  have le := (mem_Ico.mp (mem_erase.mp hk).2).1
  rcases mem_insert.mp ha with rfl|hm
  · unfold shared at le
    omega
  exact (Nat.not_lt.mpr le) (reach hm)

private theorem vertex_key (q i d : ℕ) :
    Disjoint (insert (extra q d) (arc q i)) ((outside q).erase (extra q d)) := by
  apply disjoint_left.mpr
  intro a ha hk
  rcases mem_insert.mp ha with rfl|hm
  · exact (mem_erase.mp hk).1 rfl
  exact Nat.not_lt.mpr (mem_Ico.mp (mem_erase.mp hk).2).1 (reach hm)

private theorem vertex_terminal {i j : ℕ} (hq : 2 ≤ q) (h : Disjoint (arc q i) (arc q j))
    (hj : j = 0 ∨ j = 1) (d : ℕ) :
    Disjoint (insert (shared q) (arc q i)) (insert (extra q d) (arc q j)) := by
  apply disjoint_left.mpr
  intro a ha hb
  rcases mem_insert.mp ha with rfl|ha
  · rcases mem_insert.mp hb with h'|h'
    · unfold shared extra at h'
      omega
    exact arc_shared hq hj h'
  rcases mem_insert.mp hb with rfl|hb
  · exact arc_extra _ _ _ ha
  exact disjoint_left.mp h ha hb

private theorem vertex_pair {i j d e : ℕ} (h : Disjoint (arc q i) (arc q j))
    (ne : d ≠ e) :
    Disjoint (insert (extra q d) (arc q i)) (insert (extra q e) (arc q j)) := by
  apply disjoint_left.mpr
  intro a ha hb
  rcases mem_insert.mp ha with rfl|ha
  · rcases mem_insert.mp hb with eq|inR
    · exact ne (Nat.add_left_cancel eq)
    exact arc_extra _ _ _ inR
  rcases mem_insert.mp hb with rfl|hb
  · exact arc_extra _ _ _ ha
  exact disjoint_left.mp h ha hb

theorem paint_edge {x y : Vertex q} (e : Link hq x y) :
    Disjoint (paint q x) (paint q y) := by
  cases e with
  | bk d => exact terminal_key hq 0 d.val
  | vk d => exact terminal_key hq 1 d.val
  | br d => exact vertex_terminal hq (zero_one hq) (.inr rfl) d.val
  | vl d => exact vertex_terminal hq (zero_one hq).symm (.inl rfl) d.val
  | kl d => exact (vertex_key q 0 d.val).symm
  | kr d => exact (vertex_key q 1 d.val).symm
  | lr d e ne => exact vertex_pair (zero_one hq) (show d.val ≠ e.val from fun h => ne (Fin.ext h))
  | cycle i =>
    rw [paint_row,paint_row]
    exact vertex_pair (arc_edge hq i) (marker_edge hq i)
  | key i =>
    rw [paint_row]
    exact vertex_key q i.val (marker i.val)

/-- The whole graph has a concrete (3q : q) assignment. -/
theorem coloring (hq : 2 ≤ q) : Colouring (graph hq) (3*q) q (paint q) := by
  refine ⟨fun i => (paint_size hq i).1,fun i => (paint_size hq i).2,?_⟩
  rintro i j (e|e)
  · exact paint_edge e
  exact (paint_edge e).symm

theorem shared_one (hq : 2 ≤ q) : (paint q B ∩ paint q V).card = 1 := by
  have e := forced (coloring hq)
  apply Nat.eq_of_mul_eq_mul_left (show 0 < q by omega)
  rw [mul_one]
  exact e.symm

theorem nonedge (hq : 2 ≤ q) : ¬ graph hq B V := by
  intro e
  have h := shared_one hq
  rw [disjoint_iff_inter_eq_empty.mp ((coloring hq).2.2 _ _ e),card_empty] at h
  contradiction

theorem exact_period (hq : 2 ≤ q) (t : ℕ) :
    (∃ f, Colouring (graph hq) (3*t) t f) ↔ q ∣ t := by
  constructor
  · rintro ⟨f,h⟩
    exact ⟨_,forced h⟩
  rintro ⟨m,rfl⟩
  simpa only [Nat.mul_assoc] using repeat_coloring (coloring hq) m

theorem old_optimum (hq : 2 ≤ q) : Optimal (graph hq) 3 1 := by
  refine ⟨by decide, ?_, 3*q,q,paint q,by omega,coloring hq,by simp⟩
  intro n t f _ h
  simpa only [one_mul] using old_lower h

theorem new_optimum (hq : 2 ≤ q) :
    Optimal (AddEdge (graph hq) B V) (6*q-2) (2*q-1) := by
  obtain ⟨g,hg⟩ := repair (coloring hq) (by simp [B,V] : (B : Vertex q) ≠ V)
    (by omega) (shared_one hq)
  exact ⟨by omega,fun _ h => new_lower h,6*q-2,2*q-1,g,by omega,hg,mul_comm _ _⟩

/-! ### Connectivity and ordinary chromatic number -/

theorem loopless (hq : 2 ≤ q) (x : Vertex q) : ¬ graph hq x x := by
  intro e
  have ne : (paint q x).Nonempty := card_pos.mp (by rw [(coloring hq).2.1]; omega)
  obtain ⟨a,ha⟩ := ne
  exact disjoint_left.mp ((coloring hq).2.2 _ _ e) ha ha

private theorem hub (hq : 2 ≤ q) (x : Vertex q) :
    Relation.ReflTransGen (graph hq) B x ∧ Relation.ReflTransGen (graph hq) x B := by
  have via (d : Label q) (a : Vertex q) (e : graph hq a (K d)) :
      Relation.ReflTransGen (graph hq) B a ∧ Relation.ReflTransGen (graph hq) a B :=
    ⟨.tail (.single (.inl (.bk d))) (symmetric hq e),.tail (.single e) (.inr (.bk d))⟩
  rcases forms hq x with rfl|rfl|⟨d,rfl⟩|⟨d,rfl⟩|⟨d,rfl⟩|⟨i,rfl⟩
  · exact ⟨.refl,.refl⟩
  · exact via ⟨0,by omega⟩ V (.inl (.vk _))
  · exact ⟨.single (.inl (.bk d)),.single (.inr (.bk d))⟩
  · exact via d _ (.inr (.kl d))
  · exact via d _ (.inr (.kr d))
  exact via _ _ (.inl (.key i))

theorem connected (hq : 2 ≤ q) (x y : Vertex q) : Relation.ReflTransGen (graph hq) x y :=
  (hub hq x).2.trans (hub hq y).1

def plain (q : ℕ) : Vertex q → ℕ
  | .inl false => 0
  | .inl true => 1
  | .inr (.inl (j,_)) => if j = 0 then 3 else if j = 1 then 0 else 1
  | .inr (.inr i) => marker (i.val+2)

theorem plain_row (hq : 2 ≤ q) (i : Idx q) : plain q (row hq i) = marker i.val := by
  unfold row
  split
  · rename_i h
    simp [L,plain,h,marker]
  split
  · rename_i h
    simp [R,plain,h,marker]
  simp only [plain]
  rw [Nat.sub_add_cancel (show 2 ≤ i.val by omega)]

theorem plain_color (hq : 2 ≤ q) (x : Vertex q) : plain q x < 4 := by
  rcases forms hq x with rfl|rfl|⟨d,rfl⟩|⟨d,rfl⟩|⟨d,rfl⟩|⟨i,rfl⟩
  · exact show 0 < 4 by decide
  · exact show 1 < 4 by decide
  · exact show 3 < 4 by decide
  · exact show 0 < 4 by decide
  · exact show 1 < 4 by decide
  rw [plain_row]
  unfold marker
  split_ifs <;> omega

theorem plain_edge {x y : Vertex q} (e : Link hq x y) : plain q x ≠ plain q y := by
  cases e with
  | cycle i => rw [plain_row,plain_row]; exact marker_edge hq i
  | key i =>
    rw [plain_row]
    change marker i.val ≠ 3
    unfold marker
    split_ifs <;> omega
  | _ => simp [B,V,L,R,K,plain]

theorem four (hq : 2 ≤ q) :
    Colouring (AddEdge (graph hq) B V) 4 1 (fun x => {plain q x}) := by
  refine ⟨?_,fun _ => card_singleton _,?_⟩
  · intro i
    exact singleton_subset_iff.mpr (mem_range.mpr (plain_color hq i))
  intro i j e
  have neq : plain q i ≠ plain q j := by
    rcases e with (e|e)|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact plain_edge e
    · exact (plain_edge e).symm
    · exact show (0:ℕ) ≠ 1 by decide
    exact show (1:ℕ) ≠ 0 by decide
  simpa using neq

theorem four_forced (h : Colouring (graph hq) n 1 f) : 4 ≤ n := by
  have hl := old_lower h
  by_contra! hu
  have he : n = 3*1 := by omega
  rw [he] at h
  have div := (exact_period hq 1).mp ⟨f,h⟩
  exact (show q ≠ 1 by omega) (Nat.dvd_one.mp div)

theorem chromatic (hq : 2 ≤ q) :
    (∃ f, Colouring (graph hq) 4 1 f) ∧
    (∃ f, Colouring (AddEdge (graph hq) B V) 4 1 f) ∧
    (∀ {n f}, Colouring (graph hq) n 1 f → 4 ≤ n) ∧
    ∀ {n f}, Colouring (AddEdge (graph hq) B V) n 1 f → 4 ≤ n := by
  have lift {n f} (h : Colouring (AddEdge (graph hq) B V) n 1 f) :
      Colouring (graph hq) n 1 f := ⟨h.1,h.2.1,fun i j e => h.2.2 i j (.inl e)⟩
  exact ⟨⟨_,lift (four hq)⟩,⟨_,four hq⟩,fun h => four_forced h,
    fun h => four_forced (lift h)⟩

/-- The explicit example attains the recoloring bound. Both optima
are characterized by integer inequalities for all multicolorings and
include actual witnesses. Every optimal ratio-three assignment has
the same normalized overlap. -/
theorem sharp (hq : 2 ≤ q) :
    Fintype.card (Vertex q) = 5*q+2 ∧
    (∀ i j, graph hq i j → graph hq j i) ∧ (∀ i, ¬graph hq i i) ∧
    (∀ i j, Relation.ReflTransGen (graph hq) i j) ∧
    (B : Vertex q) ≠ V ∧ ¬ graph hq B V ∧
    Colouring (graph hq) (3*q) q (paint q) ∧
    (paint q B ∩ paint q V).card = 1 ∧
    (∀ t, (∃ f, Colouring (graph hq) (3*t) t f) ↔ q ∣ t) ∧
    (∀ t f, Colouring (graph hq) (3*t) t f → t = q*(f B ∩ f V).card) ∧
    Optimal (graph hq) 3 1 ∧ Optimal (AddEdge (graph hq) B V) (6*q-2) (2*q-1) :=
  ⟨order hq,fun _ _ => symmetric hq,loopless hq,connected hq,by simp [B,V],
    nonedge hq,coloring hq,shared_one hq,exact_period hq,fun _ _ h => forced h,
    old_optimum hq,new_optimum hq⟩

end Example

/-! The one-color case has a smaller extremizer. -/

namespace UnitExample

def graph (x y : Fin 4) := x ≠ y ∧ (2 ≤ x.val ∨ 2 ≤ y.val)

def paint (i : Fin 4) : Finset ℕ := {i.val-1}

theorem coloring : Colouring graph 3 1 paint := by
  refine ⟨fun i => singleton_subset_iff.mpr (mem_range.mpr ?_),fun _ => card_singleton _,?_⟩
  · omega
  · intro i j h
    simp [paint]
    unfold graph at h
    omega

theorem one : (paint 0 ∩ paint 1).card = 1 := by decide

private theorem clique {R : Fin 4 → Fin 4 → Prop}
    {f : Fin 4 → Finset ℕ} (h : Colouring R n t f) (S : Finset (Fin 4))
    (edges : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → R i j) : S.card * t ≤ n := by
  have pair : (↑S : Set (Fin 4)).PairwiseDisjoint f :=
    fun i hi j hj ne => h.2.2 i j (edges i hi j hj ne)
  have sub : S.biUnion f ⊆ range n := by
    intro a ha
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp ha
    exact h.1 i hi
  have hc := card_le_card sub
  rw [card_biUnion pair,card_range] at hc
  simpa only [h.2.1,sum_const,nsmul_eq_mul,Nat.cast_id] using hc

theorem old_optimum : Optimal graph 3 1 := by
  refine ⟨by decide,?_,3,1,paint,by decide,coloring,by decide⟩
  intro n t f _ h
  have c := clique h {0,2,3} (by unfold graph; decide)
  rw [show ({0,2,3} : Finset (Fin 4)).card = 3 by decide] at c
  exact c.trans_eq (one_mul n).symm

theorem new_optimum : Optimal (AddEdge graph 0 1) 4 1 := by
  obtain ⟨g,hg⟩ := repair (q:=1) coloring (by decide : (0 : Fin 4) ≠ 1) (by decide) one
  refine ⟨by decide,?_,4,1,g,by decide,hg,by decide⟩
  intro n t f _ h
  have c := clique h univ (by
    intro i _ j _ ne
    unfold AddEdge graph
    omega)
  rw [card_univ,Fintype.card_fin] at c
  exact c.trans_eq (one_mul n).symm

end UnitExample

end Theory.ColorRepair
