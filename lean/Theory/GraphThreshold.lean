module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

@[expose] public section
/-! Triangle signals. These lemmas concern vertex palettes
at ratio three, with a common reference triangle. -/
namespace Theory.GraphSignals
open Finset

variable {α : Type} [DecidableEq α]

def Tri (t : ℕ) (X W D : Finset α) : Prop :=
  X.card = t ∧ W.card = t ∧ D.card = t ∧
  Disjoint X W ∧ Disjoint W D ∧ Disjoint X D

def Signal (t : ℕ) (A B C X W D : Finset α) : Prop :=
  Tri t X W D ∧ Disjoint X A ∧ Disjoint W B ∧ Disjoint D C

variable {t : ℕ} {A B C X W D : Finset α} [Fintype α]

theorem Tri.cover (ht : Fintype.card α = 3*t) (h : Tri t X W D) :
    ∀ z, z ∈ X ∨ z ∈ W ∨ z ∈ D := by
  obtain ⟨hx,hw,hd,hxw,hwd,hxd⟩ := h
  have eq : X ∪ (W ∪ D) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ, ht, card_union_of_disjoint (disjoint_union_right.mpr ⟨hxw,hxd⟩),
      card_union_of_disjoint hwd, hx, hw, hd]
    omega
  intro z
  have hz : z ∈ X ∪ (W ∪ D) := eq.symm ▸ mem_univ z
  simpa only [mem_union] using hz

theorem Tri.third (ht : Fintype.card α = 3*t) (hx : X.card = t) (hw : W.card = t)
    (d : Disjoint X W) : Tri t X W (univ \ (X ∪ W)) := by
  refine ⟨hx,hw,?_,d,?_,?_⟩
  · rw [card_sdiff_of_subset (subset_univ _), card_univ,
        card_union_of_disjoint d,hx,hw,ht]
    omega
  · exact disjoint_sdiff.mono_left (subset_union_right)
  · exact disjoint_sdiff.mono_left (subset_union_left)

theorem Tri.forced (ht : Fintype.card α = 3*t) (h : Tri t X W D) :
    D = univ \ (X ∪ W) := by
  have h1 := h.cover ht
  obtain ⟨_,_,_,_,h2,h3⟩ := h
  ext z
  simp only [mem_sdiff, mem_univ, true_and, mem_union, disjoint_left] at *
  grind

/-! Every signal has the indicated form. -/
theorem signal_parts (ht : Fintype.card α = 3*t) (hp : Tri t A B C)
    (hs : Signal t A B C X W D) :
    X = (X ∩ B) ∪ (C \ (W ∩ C)) ∧
    W = (W ∩ C) ∪ (A \ (D ∩ A)) ∧
    D = (D ∩ A) ∪ (B \ (X ∩ B)) := by
  have h1 := hp.cover ht
  have h2 := hs.1.cover ht
  unfold Signal Tri at hs
  unfold Tri at hp
  refine ⟨?_,?_,?_⟩ <;> ext z <;>
    simp only [mem_union,mem_inter,mem_sdiff,disjoint_left] at * <;> grind

omit [Fintype α] in
private theorem part_card {X U C K : Finset α} (h : X = U ∪ (C \ K))
    (d : Disjoint U C) (s : K ⊆ C) (hx : X.card = C.card) :
    U.card = K.card := by
  have h1 := card_le_card s
  rw [h,card_union_of_disjoint (d.mono_right sdiff_subset),card_sdiff_of_subset s] at hx
  omega

theorem signal_size (ht : Fintype.card α = 3*t) (hp : Tri t A B C)
    (hs : Signal t A B C X W D) : (X ∩ B).card = (W ∩ C).card := by
  apply part_card (signal_parts ht hp hs).1
  · exact hp.2.2.2.2.1.mono_left inter_subset_right
  · exact inter_subset_right
  · exact hs.1.1.trans hp.2.2.1.symm

theorem mirror (ht : Fintype.card α = 3*t) (hp : Tri t A B C)
    (hs : Signal t A B C X W D) (Y : Finset α) (h : Tri t C D Y) :
    Y = (X ∩ B) ∪ (A \ (D ∩ A)) := by
  have h1 := hp.cover ht
  have h2 := hs.1.cover ht
  have h3 := h.cover ht
  unfold Signal Tri at hs
  unfold Tri at hp h
  ext z
  simp only [mem_union,mem_inter,mem_sdiff,disjoint_left] at *
  grind

/-! A common initial segment construction. -/
omit [Fintype α] in
noncomputable def pref (C : Finset α) (k : ℕ) := (C.toList.take k).toFinset

omit [Fintype α] in
theorem pref_sub (C : Finset α) (k : ℕ) : pref C k ⊆ C := by
  intro x hx
  simpa only [Finset.mem_toList] using List.mem_of_mem_take (List.mem_toFinset.mp hx)

omit [Fintype α] in
theorem pref_card (C : Finset α) {k : ℕ} (h : k ≤ C.card) : (pref C k).card = k := by
  have hn := C.nodup_toList.sublist (List.take_sublist k C.toList)
  rw [pref, List.toFinset_card_of_nodup hn, List.length_take, Finset.length_toList,
    Nat.min_eq_left h]

omit [Fintype α] in
theorem pref_mono (C : Finset α) {k m : ℕ} (h : k ≤ m) : pref C k ⊆ pref C m := by
  intro x hx
  exact List.mem_toFinset.mpr (List.take_subset_take_left C.toList h (List.mem_toFinset.mp hx))


variable {U V K E : Finset α}

omit [Fintype α] in
private theorem mix_card {t : ℕ} (hC : C.card = t) (hu : U.card = K.card)
    (d : Disjoint U C) (s : K ⊆ C) : (U ∪ (C \ K)).card = t := by
  have h := card_le_card s
  rw [card_union_of_disjoint (d.mono_right sdiff_subset),card_sdiff_of_subset s]
  omega

omit [Fintype α] in
/-- Simultaneous converse, taking initial segments with respect to
the same fixed lists of A and C for every represented subset U. -/
theorem canonical (hp : Tri t A B C) (hu : U ⊆ B) :
    ∃ X W D, Signal t A B C X W D ∧ X ∩ B = U ∧ W ∩ C = pref C U.card := by
  obtain ⟨ha,hb,hc,dab,dbc,dac⟩ := hp
  let K := pref C U.card
  let E := pref A U.card
  have hk : K ⊆ C := pref_sub _ _
  have he : E ⊆ A := pref_sub _ _
  have h := card_le_card hu
  have kc : K.card = U.card := pref_card C (by omega)
  have ec : E.card = U.card := pref_card A (by omega)
  refine ⟨U ∪ (C \ K), K ∪ (A \ E), E ∪ (B \ U),
    ⟨⟨mix_card hc kc.symm (dbc.mono_left hu) hk,
       mix_card ha (kc.trans ec.symm) (dac.symm.mono_left hk) he,
       mix_card hb ec (dab.mono_left he) hu, ?_,?_,?_⟩,?_,?_,?_⟩,?_,?_⟩
  all_goals
    simp only [subset_iff,disjoint_left,Finset.ext_iff,
      mem_inter,mem_sdiff,mem_union] at *
    grind

variable {x w d O P Q Y : Finset α}

/-- The two comparison edges test inclusion on different parts of the palette. -/
theorem comparisons (ht : Fintype.card α = 3*t) (hp : Tri t A B C)
    (hi : Signal t A B C X W D) (hj : Signal t A B C x w d) :
    (Disjoint X d ↔ X ∩ B ⊆ x ∩ B) ∧ (Disjoint W x ↔ W ∩ C ⊆ w ∩ C) := by
  have h1 := hp.cover ht
  have h2 := hi.1.cover ht
  have h3 := hj.1.cover ht
  unfold Signal Tri at hi hj
  unfold Tri at hp
  simp only [subset_iff,disjoint_left,mem_inter] at *
  grind

theorem compare_size (ht : Fintype.card α = 3*t) (hp : Tri t A B C)
    (hi : Signal t A B C X W D) (hj : Signal t A B C x w d)
    (edge : Disjoint W x) : (X ∩ B).card ≤ (x ∩ B).card := by
  rw [signal_size ht hp hi, signal_size ht hp hj]
  exact card_le_card ((comparisons ht hp hi hj).2.mp edge)

theorem disjoint_test (ht : Fintype.card α = 3*t) (hp : Tri t A B C)
    (hi : Signal t A B C X W D) (hj : Signal t A B C x w d) (hy : Tri t C d Y) :
    Disjoint X Y ↔ Disjoint (X ∩ B) (x ∩ B) := by
  have h1 := hp.cover ht
  have h2 := hi.1.cover ht
  have h3 := hj.1.cover ht
  have h4 := hy.cover ht
  unfold Signal Tri at hi hj
  unfold Tri at hp hy
  simp only [disjoint_left,mem_inter] at *
  grind

/-- The extra triangle and three edges are equivalent to the exact disjoint
union and a nested pair of auxiliary subsets of C. -/
theorem union_test (ht : Fintype.card α = 3*t) (hp : Tri t A B C)
    (hi : Signal t A B C X W D) (hj : Signal t A B C x w d)
    (hk : Signal t A B C O P Q) (hy : Tri t C d Y) :
    (Disjoint X Q ∧ Disjoint x Q ∧ ∃ Z, Tri t X Y Z ∧ Disjoint Z O) ↔
    (Disjoint (X ∩ B) (x ∩ B) ∧ (X ∩ B) ∪ (x ∩ B) = O ∩ B ∧ W ∩ C ⊆ P ∩ C) := by
  rw [(comparisons ht hp hi hk).1,(comparisons ht hp hj hk).1]
  have h1 := hp.cover ht
  have h2 := hi.1.cover ht
  have h3 := hj.1.cover ht
  have h4 := hk.1.cover ht
  have h5 := hy.cover ht
  have dj := disjoint_test ht hp hi hj hy
  constructor
  · rintro ⟨dx,dy,Z,hz,dz⟩
    have h6 := hz.cover ht
    have dh := dj.mp hz.2.2.2.1
    refine ⟨dh,?_,?_⟩
    all_goals
      unfold Signal Tri at hi hj hk
      unfold Tri at hp hy hz
      simp only [subset_iff,disjoint_left,Finset.ext_iff,mem_inter,mem_union] at *
      grind
  · rintro ⟨dh,eq,le⟩
    have hz := Tri.third ht hi.1.1 hy.2.2.1 (dj.mpr dh)
    refine ⟨?_,?_,_,hz,?_⟩
    all_goals
      unfold Signal Tri at hi hj hk
      unfold Tri at hp hy
      simp only [subset_iff,disjoint_left,Finset.ext_iff,mem_inter,
        mem_union,mem_sdiff,mem_univ] at *
      grind

end Theory.GraphSignals

/-! Boolean characters and integer counting equations. -/
namespace Theory.GraphWalsh
open Finset

abbrev Bits (h : ℕ) := Fin h → Bool

variable {h : ℕ}

def atom (a b : Bool) : ℤ := if a && b then -1 else 1

def H (i j : Bits h) : ℤ := ∏ k, atom (i k) (j k)

def change (k : Fin h) (i : Bits h) : Bits h := fun l => if l = k then !i l else i l

theorem change_twice (k : Fin h) : Function.Involutive (change k) := by
  intro i
  ext l
  by_cases h : l = k <;> simp [change,h]

theorem change_sign (i j z : Bits h) (k : Fin h) (hk : i k ≠ j k) :
    H i (change k z) * H (change k z) j = -(H i z * H z j) := by
  let f (u : Bits h) (l : Fin h) := atom (i l) (u l) * atom (u l) (j l)
  have he : (∏ l ∈ univ.erase k, f (change k z) l) = ∏ l ∈ univ.erase k, f z l := by
    apply prod_congr rfl
    intro l hl
    simp [f,change,(mem_erase.mp hl).1]
  have ha : f (change k z) k = -(f z k) := by
    simp only [f,change,ite_eq_left]
    cases hi : i k <;> cases hj : j k <;> cases hz : z k <;>
      simp [hi,hj,atom] at *
  unfold H
  rw [← prod_mul_distrib,← prod_mul_distrib]
  change (∏ l, f (change k z) l) = -(∏ l, f z l)
  rw [← prod_erase_mul univ (f (change k z)) (mem_univ k),
      ← prod_erase_mul univ (f z) (mem_univ k),he,ha,mul_neg]

theorem diagonal (i z : Bits h) : H i z * H z i = 1 := by
  unfold H
  rw [← prod_mul_distrib]
  apply prod_eq_one
  intro k _
  cases i k <;> cases z k <;> decide

theorem orthogonal (i j : Bits h) :
    (∑ z, H i z * H z j) = if i = j then (2:ℤ)^h else 0 := by
  by_cases he : i = j
  · subst j
    simp [diagonal,Bits]
  · rw [ite_eq_right he]
    obtain ⟨k,hk⟩ : ∃ k, i k ≠ j k := by
      by_contra! H
      exact he (funext H)
    have hs := Fintype.sum_bijective (change k) (change_twice k).bijective
       (fun z => -(H i z * H z j)) (fun z => H i z * H z j)
       (fun z => (change_sign i j z k hk).symm)
    rw [sum_neg_distrib] at hs
    omega

def trans (x : Bits h → ℤ) (i : Bits h) := ∑ j, H i j * x j

theorem twice (x : Bits h → ℤ) (i : Bits h) :
    trans (trans x) i = 2^h*x i := by
  unfold trans
  simp only [mul_sum,← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul,orthogonal,ite_mul,zero_mul]
  exact Fintype.sum_ite_eq i (fun j => 2^h*x j)

theorem zeroth (x : Bits h → ℤ) : trans x (fun _ => false) = ∑ j, x j := by
  simp [trans,H,atom]

/-- Combining y = Hx with the shifted second transform fixes the parent
count as d^d times the last category size. -/
theorem forced {d : ℕ} (hd : d = 2^h) (seq : ℕ → Bits h)
    (hz : seq 0 = fun _ => false) (x y : Bits h → ℤ)
    (eq : y = trans x)
    (shift : ∀ i, i+1 < d → trans y (seq (i+1)) = x (seq i)) :
    ∑ j, y j = (d:ℤ)^d*x (seq (d-1)) := by
  have two : (d:ℤ) = 2^h := by rw [hd]; simp
  have nd : 0 < d := hd ▸ Nat.pow_pos (by decide)
  have step (i : ℕ) (hi : i+1 < d) : x (seq i) = (d:ℤ)*x (seq (i+1)) := by
    rw [← shift i hi,eq,twice,two]
  have recu (i : ℕ) (hi : i < d) : x (seq 0) = (d:ℤ)^i*x (seq i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [ih (by omega), step i hi, pow_succ, mul_assoc]
  calc
    ∑ j, y j = trans y (seq 0) := by rw [hz,zeroth]
    _ = (d:ℤ) * x (seq 0) := by rw [eq, twice,two]
    _ = (d:ℤ)^d*x (seq (d-1)) := by
      rw [recu (d-1) (by omega),← mul_assoc,← pow_succ',Nat.sub_add_cancel nd]


theorem signs (i j : Bits h) : H i j = 1 ∨ H i j = -1 := by
  have hs : H i j = H j i := by
    unfold H
    apply prod_congr rfl
    intro k _
    cases i k <;> cases j k <;> decide
  have he := diagonal i j
  rw [← hs] at he
  have hf : (H i j-1)*(H i j+1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hf with h1 | h2 <;> omega

def origin (h : ℕ) : Bits h := fun _ => false

variable {d : ℕ}

theorem enumeration (hd : d = 2^h) :
    ∃ e : Bits h ≃ Fin d, (e (origin h)).val = 0 := by
  have hp : 0 < d := hd ▸ Nat.pow_pos (by decide)
  let e := Fintype.equivFinOfCardEq (α := Bits h) (n := d) (by simp [Bits,hd])
  refine ⟨e.trans (Equiv.swap (e (origin h)) ⟨0,hp⟩),?_⟩
  simp

def powers (e : Bits h ≃ Fin d) (j : Bits h) : ℤ :=
  (d:ℤ)^(d-1-(e j).val)

/-- The first power dominates the sum of all other powers. -/
theorem positive (hd : d = 2^h) (ld : 2 ≤ d)
    (e : Bits h ≃ Fin d) (hz : (e (origin h)).val = 0) (i : Bits h) :
    0 < trans (powers e) i := by
  let a : ℤ := (d:ℤ)^(d-2)
  have hp : 0 < a := pow_pos (by omega) _
  have hz' : H i (origin h) * powers e (origin h) = a*(d:ℤ) := by
    have hh : H i (origin h) = 1 := by simp [H,origin,atom]
    rw [hh,one_mul,powers,hz,Nat.sub_zero,show d-1 = d-2+1 by omega,
        pow_succ]
  let s := univ.erase (origin h)
  have cs : s.card = d-1 := by simp [s, Bits,hd]
  have bound : (∑ _j ∈ s, -a) ≤ ∑ j ∈ s, H i j * powers e j := by
    apply sum_le_sum
    intro j hj
    have ne := (mem_erase.mp hj).1
    have hn : (e j).val ≠ 0 := by
      intro eq
      exact ne (e.injective (Fin.ext (eq.trans hz.symm)))
    have hp' : 0 < powers e j := pow_pos (by omega) _
    have ub : powers e j ≤ a := pow_le_pow_right₀ (by omega) (by omega)
    rcases signs i j with h1 | h1 <;> rw [h1] <;> simp <;> omega
  have nt : 1 ≤ d := by omega
  rw [sum_const,cs,nsmul_eq_mul,Int.natCast_sub nt,Int.natCast_one] at bound
  unfold trans
  rw [← add_sum_erase univ _ (mem_univ (origin h)),hz']
  change 0 < a * (d:ℤ) + ∑ j ∈ s, H i j * powers e j
  nlinarith

/-- All integer counts are strictly positive at the proposed denominator.
Every choice of the indexing equivalence sending the zero word to first
place gives a witness. -/
theorem attain (hd : d = 2^h) (ld : 2 ≤ d)
    (e : Bits h ≃ Fin d) (hz : (e (origin h)).val = 0) :
    ∃ (seq : ℕ → Bits h) (x y : Bits h → ℤ),
      (∀ i, i < d → (e (seq i)).val = i) ∧ seq 0 = origin h ∧
      (∀ i, 0 < x i) ∧ (∀ i, 0 < y i) ∧ y = trans x ∧
      (∀ i, i+1 < d → trans y (seq (i+1)) = x (seq i)) ∧
      x (seq (d-1)) = 1 ∧ ∑ j, y j = (d:ℤ)^d := by
  let seq (i : ℕ) := e.symm ⟨i%d,Nat.mod_lt _ (by omega)⟩
  let x := powers e
  let y := trans x
  have ord (i : ℕ) (hi : i < d) : (e (seq i)).val = i := by
    simp [seq,Nat.mod_eq_of_lt hi]
  have zero : seq 0 = origin h := e.injective (Fin.ext ((ord 0 (by omega)).trans hz.symm))
  have shift (i : ℕ) (hi : i+1 < d) : trans y (seq (i+1)) = x (seq i) := by
    have he : (2:ℤ)^h = d := by rw [hd]; simp
    change trans (trans (powers e)) (seq (i+1)) = powers e (seq i)
    rw [twice,he,powers,powers,ord (i+1) hi, ord i (by omega),
      show d-1-i = (d-1-(i+1))+1 by omega,pow_succ']
  have one : x (seq (d-1)) = 1 := by
    simp [x,powers,ord (d-1) (by omega)]
  refine ⟨seq,x,y,ord,zero,?_,positive hd ld e hz,rfl,shift,one,?_⟩
  · intro i
    exact pow_pos (by omega) _
  · rw [forced hd seq zero x y rfl shift,one,mul_one]

end Theory.GraphWalsh

/-! Edge insertion. We use the characterization of the fractional
chromatic number as the attained minimum multicoloring ratio. -/
namespace Theory.GraphEdge
open Finset

variable {V : Type}

def Colouring (R : V → V → Prop) (k t : ℕ) (F : V → Finset ℕ) : Prop :=
  (∀ w, F w ⊆ range k) ∧ (∀ w, (F w).card = t) ∧
  ∀ i j, R i j → Disjoint (F i) (F j)

def AddEdge (R : V → V → Prop) (u v i j : V) : Prop :=
  R i j ∨ i = u ∧ j = v ∨ i = v ∧ j = u

def Optimal (R : V → V → Prop) (a b : ℕ) : Prop :=
  0 < b ∧
  (∀ {k t F}, 0 < t → Colouring R k t F → a*t ≤ b*k) ∧
  ∃ k t F, 0 < t ∧ Colouring R k t F ∧ a*t = b*k

variable {R : V → V → Prop} {u v : V} {k t M a b : ℕ}
variable {F : V → Finset ℕ}

theorem relax (h : Colouring (AddEdge R u v) k t F) (le : k ≤ 3*t) :
    Colouring R (3*t) t F := by
  exact ⟨fun i => (h.1 i).trans (range_mono le), h.2.1,
    fun i j e => h.2.2 i j (.inl e)⟩

/-- Repair an inserted edge by replacing one common color at one endpoint. -/
theorem recolour (h : Colouring R k t F) (ne : u ≠ v) (ht : 0 < t)
    (hov : (F u ∩ F v).card = 1) :
    ∃ G, Colouring (AddEdge R u v) (k+1) t G := by
  classical
  obtain ⟨z,hz⟩ := card_eq_one.mp hov
  have hz' : z ∈ F u ∩ F v := hz.symm ▸ mem_singleton_self z
  have out : ∀ i, k ∉ F i := by
    intro i hi
    have hl := mem_range.mp (h.1 i hi)
    omega
  let S := insert k ((F u).erase z)
  let G (i : V) := if i = u then S else F i
  have d : ∀ i, Disjoint (F u) (F i) → Disjoint S (F i) := by
    intro i hd
    have ho := out i
    simp only [S,disjoint_left,mem_insert,mem_erase] at *
    grind
  have fresh : Disjoint S (F v) := by
    have ho := out v
    rw [disjoint_left]
    intro x hx hv
    rcases mem_insert.mp hx with rfl | h'
    · exact ho hv
    · have hi := mem_erase.mp h'
      have ht' := mem_inter.mpr ⟨hi.2,hv⟩
      rw [hz,mem_singleton] at ht'
      exact hi.1 ht'
  have loop : ¬ R u u := by
    intro hu
    have hd := h.2.2 _ _ hu
    exact disjoint_left.mp hd (mem_inter.mp hz').1 (mem_inter.mp hz').1
  refine ⟨G,?_,?_,?_⟩
  · intro i
    simp only [G]
    split
    · exact insert_subset (mem_range.mpr (Nat.lt_succ_self k))
        ((erase_subset _ _).trans ((h.1 _).trans (range_mono (by omega))))
    · exact (h.1 i).trans (range_mono (by omega))
  · intro i
    simp only [G]
    split
    · have hk : k ∉ (F u).erase z := fun hk => out u ((erase_subset _ _) hk)
      rw [show S = _ from rfl,card_insert_of_notMem hk,card_erase_of_mem
        (mem_inter.mp hz').1,h.2.1]
      omega
    · exact h.2.1 i
  · intro i j e
    rcases e with e | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have hd := h.2.2 _ _ e
      simp only [G]
      split <;> split
      · subst i j
        contradiction
      · subst i
        exact d _ hd
      · subst j
        exact (d _ hd.symm).symm
      · exact hd
    · simpa [G,ne.symm] using fresh
    · simpa [G,ne.symm] using fresh.symm

/-- Every fraction representing the perturbed optimum has denominator at
least M, in particular its lowest-terms fraction. -/
theorem large_denominator (hm : 0 < M) (ne : u ≠ v)
    (h : Colouring R (3*M) M F)
    (forced : ∀ {t G}, 0 < t → Colouring R (3*t) t G → (G u ∩ G v).card*M = t)
    (opt : Optimal (AddEdge R u v) a b) :
    3*b < a ∧ a*M ≤ b*(3*M+1) ∧ M ≤ b := by
  obtain ⟨hb,lower,k,t,g,ht,hg,eq⟩ := opt
  have hl : 3*b < a := by
    by_contra! h'
    have le : k ≤ 3*t := by
      apply Nat.le_of_mul_le_mul_left _ hb
      nlinarith
    have ho := forced ht (relax hg le)
    have hd := hg.2.2 u v (.inr (.inl ⟨rfl,rfl⟩))
    rw [disjoint_iff_inter_eq_empty.mp hd,card_empty,zero_mul] at ho
    omega
  have hs : (F u ∩ F v).card = 1 := by
    apply Nat.eq_of_mul_eq_mul_right hm
    rw [forced hm h,one_mul]
  obtain ⟨g',hg'⟩ := recolour h ne hm hs
  have hu := lower hm hg'
  refine ⟨hl,hu,?_⟩
  nlinarith

end Theory.GraphEdge
