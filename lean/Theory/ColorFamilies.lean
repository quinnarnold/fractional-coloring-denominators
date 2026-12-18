module
public import Theory.ColorPerturb
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Data.List.Sort
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace Theory.ColorFamilies

open Finset Theory.ColorOrder

/-!
# Families of raw masks for the coloring construction

The first `2*p` positions of a word are `p` pairs of bits, followed by a
tail of length `s`. For each word, the first `L` unequal pairs, in their
own coordinate order, are the markers. Orders on different axes may thus
assign the same marker rank to different absolute positions.

* `prefixEquiv` gives the free orientations, and `flatEquiv` identifies
  raw words with all subsets of the full interval of bit positions.
  `word_card`, `family_card`, `retained_card` and `key_card` are exact.
* `fits_iff` classifies the retained tuples into nonempty groups.
  `raw_group` lifts the reflected lists and disjoint test products to
  full masks. `raw_triangular` locates the other terms of an actual
  Fourier product in discarded masks or earlier groups.
* `Plan` sorts and concatenates the groups. `Plan.support` certifies the
  precedence of every other retained term in the resulting list.
  `Plan.prefix_bounds` inducts through the equations, including group
  joins. `hardened_grid` combines all finite estimates.
* `joined_grids` proves the integer, nonvanishing and weight conclusions
  for arbitrary lists of sufficiently wide grids. The threshold
  from `eventual_parameters` is chosen for ease of proof.
* `Plan.pass_count` applies the product count to actual test signs.
  `Plan.moments` connects tight rectangles, vanishing omitted moments
  and exact join equations to the normalized coefficient solution.

The graph, gate implementation, proof that every rectangle is tight,
inverse transform coloring, order padding and denominator are outside
this module. The use of classical choice in constructing finite lists
does not give a formal computational complexity claim.
-/

variable {p L s r : ℕ}

/-- All unequal pairs, including those after the last selected marker. -/
def locs (x : Pairs p) : Finset (Fin p) := {i | (x i).1 ≠ (x i).2}

abbrev Prefix (p L : ℕ) := {x : Pairs p // L ≤ eligible x}

def select (A : Finset (Fin p)) (h : L ≤ A.card) (j : Fin L) : Fin p :=
  A.orderEmbOfFin rfl (Fin.castLE h j)

/-- Start at rank zero and use the first `L` positions in the sorted set. -/
def slot (x : Prefix p L) : Fin L → Fin p := select (locs x.val) x.property

theorem slot_mono (x : Prefix p L) : StrictMono (slot x) :=
  ((locs x.val).orderEmbOfFin rfl).strictMono.comp (Fin.strictMono_castLE x.property)

theorem slot_mem (x : Prefix p L) (j : Fin L) : slot x j ∈ locs x.val :=
  Finset.orderEmbOfFin_mem _ _ _

theorem slot_congr {x y : Prefix p L} (h : locs x.val = locs y.val) : slot x = slot y := by
  have hc {A B : Finset (Fin p)} (ha : L ≤ A.card) (hb : L ≤ B.card)
      (he : A = B) : select A ha = select B hb := by subst B; rfl
  exact hc x.property y.property h

/-- Set the orientation by choosing the first bit when false,
the second bit when true. -/
def pair (b : Bool) : Bool × Bool := (!b,b)

def bits (x : Prefix p L) (j : Fin L) := (x.val (slot x j)).2

theorem slot_pair (x : Prefix p L) (j : Fin L) : x.val (slot x j) = pair (bits x j) := by
  have h := (mem_filter.mp (slot_mem x j)).2
  unfold bits
  cases he : x.val (slot x j) with
  | mk a b => cases a <;> cases b <;> simp_all [pair]

/-- Change only the selected pairs. -/
def rewritePairs (x : Prefix p L) (b : Point L Bool) : Pairs p :=
  Function.extend (slot x) (fun j => pair (b j)) x.val

@[simp] theorem rewrite_hit (x : Prefix p L) (b : Point L Bool) (j : Fin L) :
    rewritePairs x b (slot x j) = pair (b j) :=
  (slot_mono x).injective.extend_apply _ _ _

theorem rewrite_miss (x : Prefix p L) (b : Point L Bool) (i : Fin p)
    (h : ¬ ∃ j, slot x j = i) : rewritePairs x b i = x.val i :=
  Function.extend_apply' _ _ i h

theorem locs_rewrite (x : Prefix p L) (b : Point L Bool) :
    locs (rewritePairs x b) = locs x.val := by
  ext i
  by_cases h : ∃ j, slot x j = i
  · obtain ⟨j,rfl⟩ := h
    have ht := slot_mem x j
    rw [iff_true_intro ht]
    cases e : b j <;> simp [locs,e,pair]
  · simp [locs,rewrite_miss x b i h]

def restore (x : Prefix p L) (b : Point L Bool) : Prefix p L :=
  ⟨rewritePairs x b,by
    change L ≤ (locs _).card
    rw [locs_rewrite]
    exact x.property⟩

@[simp] theorem slot_restore (x : Prefix p L) (b : Point L Bool) :
    slot (restore x b) = slot x := slot_congr (locs_rewrite x b)

@[simp] theorem bits_restore (x : Prefix p L) (b : Point L Bool) :
    bits (restore x b) = b := by
  funext j
  unfold bits
  rw [slot_restore]
  change (rewritePairs x b _).2 = _
  rw [rewrite_hit]
  rfl

@[simp] theorem restore_self (x : Prefix p L) : restore x (bits x) = x := by
  apply Subtype.ext
  funext i
  by_cases h : ∃ j, slot x j = i
  · obtain ⟨j,rfl⟩ := h
    exact (rewrite_hit _ _ _).trans (slot_pair x j).symm
  · exact rewrite_miss x _ i h

@[simp] theorem restore_twice (x : Prefix p L) (b c : Point L Bool) :
    restore (restore x b) c = restore x c := by
  apply Subtype.ext
  funext i
  change rewritePairs (restore x b) c i = rewritePairs x c i
  by_cases h : ∃ j, slot x j = i
  · obtain ⟨j,rfl⟩ := h
    simpa using rewrite_hit (restore x b) c j
  · rw [rewrite_miss _ _ i (by rw [slot_restore]; exact h),rewrite_miss x c i h]
    exact rewrite_miss x b i h

abbrev Signature (p L : ℕ) := {x : Prefix p L // bits x = fun _ => false}

def normalize (x : Prefix p L) : Signature p L :=
  ⟨restore x (fun _ => false),bits_restore _ _⟩

@[simp] theorem normalize_restore (x : Prefix p L) (b : Point L Bool) :
    normalize (restore x b) = normalize x := Subtype.ext (restore_twice _ _ _)

@[simp] theorem normalize_signature (x : Signature p L) : normalize x.val = x := by
  apply Subtype.ext
  change restore x.val (fun _ => false) = x.val
  exact (congrArg (restore x.val) x.property.symm).trans (restore_self x.val)

/-- The exact free choice of the orientation of *each* marker,
even in words with more than `L` unequal pairs. -/
def prefixEquiv (p L : ℕ) : Prefix p L ≃ Signature p L × Point L Bool where
  toFun x := (normalize x,bits x)
  invFun z := restore z.1.val z.2
  left_inv x := (restore_twice _ _ _).trans (restore_self x)
  right_inv := by rintro ⟨x,b⟩; simp

/-! Counts on one axis. -/

abbrev Tail (s : ℕ) := ↥((range s).powerset)
abbrev Raw (p s : ℕ) := Pairs p × Tail s
abbrev Word (p s L : ℕ) := Prefix p L × Tail s
abbrev Family (p s L : ℕ) := Signature p L × Fin (s+1)

theorem tail_subset (x : Tail s) : x.val ⊆ range s := mem_powerset.mp x.property

def family (x : Word p s L) : Family p s L :=
  (normalize x.1, ⟨x.2.val.card, by
    have := card_le_card (tail_subset x.2)
    rw [card_range] at this
    omega⟩)

theorem tail_card (s : ℕ) : Nat.card (Tail s) = 2^s := by
  rw [Nat.card_eq_finsetCard,card_powerset,card_range]

theorem bit_card (n : ℕ) : Nat.card (Point n Bool) = 2^n := by
  simp [Point,Nat.card_eq_fintype_card]

theorem pair_card (p : ℕ) : Nat.card (Pairs p) = 4^p := by
  simp [Pairs,Point,Nat.card_eq_fintype_card]

theorem raw_card (p s : ℕ) : Nat.card (Raw p s) = 2^(2*p+s) := by
  rw [Nat.card_prod,pair_card,tail_card,pow_add,pow_mul]
  rfl

def pairOf (A : Finset (Fin p)) (b : Point p Bool) (i : Fin p) : Bool × Bool :=
  (if i ∈ A then !(b i) else b i, b i)

theorem pairOf_locs (A : Finset (Fin p)) (b : Point p Bool) :
    locs (pairOf A b) = A := by
  ext i
  simp [locs,pairOf]

/-- The set of unequal pairs and the second bit of each pair
determine the entire prefix. -/
def eligibleEquiv (p L : ℕ) :
    Prefix p L ≃ {A : Finset (Fin p) // L ≤ A.card} × Point p Bool where
  toFun x := (⟨locs x.val,x.property⟩, fun i => (x.val i).2)
  invFun z := ⟨pairOf z.1.val z.2,by
    change L ≤ (locs _).card
    rw [pairOf_locs]
    exact z.1.property⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    change pairOf (locs x.val) (fun k => (x.val k).2) i = x.val i
    cases e : x.val i with
    | mk a b => cases a <;> cases b <;> simp [pairOf,locs,e]
  right_inv z := Prod.ext (Subtype.ext <| pairOf_locs _ _) rfl

theorem eligible_sets (p L : ℕ) :
    Nat.card {A : Finset (Fin p) // L ≤ A.card} =
      ∑ j ∈ Icc L p, Nat.choose p j := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  have e : {A ∈ (univ : Finset (Finset (Fin p))) | L ≤ A.card} =
      {A ∈ (univ : Finset (Finset (Fin p))) | A.card ∈ Icc L p} := by
    ext A
    have ha := card_le_univ A
    rw [Fintype.card_fin] at ha
    simp [ha]
  rw [e,← sum_card_fiberwise_eq_card_filter]
  apply sum_congr rfl
  intro j _
  simpa only [powersetCard_eq_filter,powerset_univ,card_univ,Fintype.card_fin] using
    card_powersetCard j (univ : Finset (Fin p))

/-- Eligible raw masks per axis, before testing for a unanimous rank. -/
theorem word_card (p s L : ℕ) :
    Nat.card (Word p s L) = 2^(p+s) * ∑ j ∈ Icc L p, Nat.choose p j := by
  rw [Nat.card_prod,Nat.card_congr (eligibleEquiv p L),Nat.card_prod,bit_card,tail_card,
    eligible_sets,pow_add]
  ac_rfl

theorem word_split (p s L : ℕ) :
    Nat.card (Word p s L) = Nat.card (Signature p L) * 2^(L+s) := by
  rw [Nat.card_prod,Nat.card_congr (prefixEquiv p L),Nat.card_prod,bit_card,tail_card,
    pow_add,Nat.mul_assoc]

/-- Exact count of families, which fix the other bits of the inspected
prefix and the weight of the tail. -/
theorem family_card (p s L : ℕ) :
    Nat.card (Family p s L) = (s+1) * (Nat.card (Word p s L) / 2^(L+s)) := by
  rw [word_split,Nat.mul_div_cancel _ (Nat.pow_pos (by decide)),Nat.card_prod,
    Nat.card_fin,Nat.mul_comm]

/-! A tuple with all words eligible has completely free marker orientations. -/

def table (x : Point r (Word p s L)) (j : Fin L) : Point r Bool :=
  fun i => bits (x i).1 j

abbrev Missing (p s L r : ℕ) :=
  {x : Point r (Word p s L) // ∀ j, ¬ Same (table x j)}

abbrev Retained (p s L r : ℕ) :=
  {x : Point r (Word p s L) // ∃ j, Same (table x j)}

def missingEquiv (p s L r : ℕ) :
    Missing p s L r ≃ Point r (Signature p L × Tail s) × Miss r L where
  toFun x := (fun i => (normalize (x.val i).1,(x.val i).2), ⟨table x.val,x.property⟩)
  invFun z := ⟨fun i => (restore (z.1 i).1.val (fun j => z.2.val j i),(z.1 i).2),
    by
      intro j hj
      apply z.2.property j
      obtain ⟨b,hb⟩ := hj
      exact ⟨b, fun i => by simpa [table] using hb i⟩⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    exact Prod.ext ((restore_twice _ _ _).trans (restore_self _)) rfl
  right_inv z := by
    apply Prod.ext
    · simp
    · apply Subtype.ext
      funext j i
      simp [table]

theorem missing_card (hr : 0 < r) (p s L : ℕ) :
    Nat.card (Missing p s L r) =
      (Nat.card (Word p s L) / 2^L)^r * (2^r-2)^L := by
  have e : Nat.card (Word p s L) =
      Nat.card (Signature p L × Tail s) * 2^L := by
    rw [word_split,Nat.card_prod,tail_card,pow_add]
    ac_rfl
  rw [e,Nat.mul_div_cancel _ (Nat.pow_pos (by decide)),
    Nat.card_congr (missingEquiv p s L r),Nat.card_prod,misses hr]
  simp [Point]

private theorem complement_count {α : Type} [Finite α] (P : α → Prop) :
    Nat.card {x // P x} + Nat.card {x // ¬P x} = Nat.card α := by
  classical
  let _ := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
    Fintype.card_subtype,Fintype.card_subtype,card_filter_add_card_filter_not,card_univ]

theorem tuple_split (p s L r : ℕ) :
    Nat.card (Retained p s L r) + Nat.card (Missing p s L r) =
      Nat.card (Word p s L)^r := by
  have h := complement_count (fun x : Point r (Word p s L) => ∃ j, Same (table x j))
  simpa only [Retained,Missing,Point,not_exists,Nat.card_fun,Nat.card_fin] using h

theorem retained_card (hr : 0 < r) (p s L : ℕ) :
    Nat.card (Retained p s L r) = Nat.card (Word p s L)^r -
      (Nat.card (Word p s L) / 2^L)^r * (2^r-2)^L := by
  rw [← missing_card hr,← tuple_split,Nat.add_sub_cancel]

/-- Every raw word is either eligible or has a deficient inspected
prefix and an arbitrary tail. -/
theorem axis_split (p s L : ℕ) :
    Nat.card (Word p s L) + (tooFew p L).card * 2^s = Nat.card (Raw p s) := by
  have e : Nat.card (Prefix p L) + (tooFew p L).card = Nat.card (Pairs p) := by
    have h := complement_count (fun z : Pairs p => L ≤ eligible z)
    simp only [not_le] at h
    unfold tooFew
    rw [← h, Nat.card_eq_fintype_card (α := {x : Pairs p // eligible x < L}),
      Fintype.card_subtype]
  rw [Nat.card_prod,Nat.card_prod,tail_card,← Nat.add_mul,e]

private theorem many_axes {a b c t : ℕ} (he : b+c = a) (hc : c*t ≤ a) (r : ℕ) :
    (a^r-b^r)*t ≤ r*a^r := by
  have ble : b ≤ a := by omega
  induction r with
  | zero => simp
  | succ r ih =>
    have br : b^r ≤ a^r := Nat.pow_le_pow_left ble _
    have e : a^(r+1)-b^(r+1) = (a^r-b^r)*a + b^r*c := by
      rw [pow_succ,pow_succ,Nat.sub_mul]
      have ub := Nat.mul_le_mul_right a br
      have eq : b^r*b + b^r*c = b^r*a := by rw [← Nat.mul_add,he]
      omega
    rw [e,Nat.add_mul,Nat.mul_right_comm _ a,Nat.mul_assoc (b^r)]
    calc
      _ ≤ r*a^r*a + a^r*a :=
        Nat.add_le_add (Nat.mul_le_mul_right _ ih) (Nat.mul_le_mul br hc)
      _ = _ := by rw [Nat.succ_mul,pow_succ,Nat.mul_assoc]

/-- Aggregate the two discard estimates over the entire raw grid,
with no assumption of a common marker location across different axes. -/
theorem all_discards (hr : 0 < r) {K : ℕ}
    (d₁ : (tooFew (8*L) L).card * K ≤ 4^(8*L))
    (d₂ : Nat.card (Miss r L) * K ≤ (2^r)^L) (s : ℕ) :
    let M := (2^(2*(8*L)+s))^r
    (M - Nat.card (Retained (8*L) s L r)) * K ≤ (r+1)*M := by
  let A := Nat.card (Raw (8*L) s)
  let E := Nat.card (Word (8*L) s L)
  let W := Nat.card (Signature (8*L) L) * 2^s
  have ew : E = W * 2^L := by
    unfold E W
    rw [word_split,pow_add]
    ac_rfl
  have e := axis_split (8*L) s L
  have h₁ : (A^r - E^r) * K ≤ r * A^r := by
    apply many_axes e
    rw [Nat.mul_right_comm,Nat.card_prod,pair_card,tail_card]
    exact Nat.mul_le_mul_right _ d₁
  have h₂ : Nat.card (Missing (8*L) s L r) * K ≤ E^r := by
    rw [missing_card hr,← misses hr]
    change (E / 2^L)^r * Nat.card (Miss r L) * K ≤ E^r
    rw [ew,Nat.mul_div_cancel _ (Nat.pow_pos (by decide)),Nat.mul_assoc,mul_pow W (2^L),
      ← pow_mul 2 L r,Nat.mul_comm L r,pow_mul 2 r L]
    exact Nat.mul_le_mul_left _ d₂
  have le : E ≤ A := Nat.le.intro e
  have le' := Nat.pow_le_pow_left le r
  have e' := tuple_split (8*L) s L r
  change _ = E^r at e'
  have eq : A^r - Nat.card (Retained (8*L) s L r) =
      (A^r - E^r) + Nat.card (Missing (8*L) s L r) := by omega
  dsimp only
  rw [← raw_card]
  change (A^r - _) * _ ≤ _ * A^r
  rw [eq,Nat.add_mul,Nat.succ_mul r]
  exact Nat.add_le_add h₁ (h₂.trans le')

/-! Partition the retained tuples into groups, with no prescribed
tie breaking between groups of the same weight and rank. -/

/-- The family on each axis, the first agreement rank, and all earlier
mixed vectors, in increasing order of rank. -/
abbrev Key (p s L r : ℕ) := Point r (Family p s L) × (Σ k : Fin L, Miss r k.val)

def rank (g : Key p s L r) : Fin L := g.2.1

def prior (k : Fin L) (j : Fin k.val) : Fin L := ⟨j.val,j.isLt.trans k.isLt⟩

theorem prior_lt (k : Fin L) (j : Fin k.val) : prior k j < k := j.isLt

def Fits (g : Key p s L r) (x : Point r (Word p s L)) : Prop :=
  (∀ i, family (x i) = g.1 i) ∧
  (∀ j : Fin (rank g).val, table x (prior (rank g) j) = g.2.2.val j) ∧
  Same (table x (rank g))

variable {g g' : Key p s L r} {x y : Point r (Word p s L)}

theorem Fits.before (h : Fits g x) {j : Fin L} (hj : j < rank g) :
    ¬ Same (table x j) := by
  let a : Fin (rank g).val := ⟨j.val,hj⟩
  have e : table x j = g.2.2.val a := h.2.1 a
  rw [e]
  exact g.2.2.property a

theorem Fits.unique (h : Fits g x) (h' : Fits g' x) : g = g' := by
  have he : rank g = rank g' := le_antisymm
    (le_of_not_gt fun hlt => h.before hlt h'.2.2)
    (le_of_not_gt fun hlt => h'.before hlt h.2.2)
  apply Prod.ext (funext fun i => (h.1 i).symm.trans (h'.1 i))
  rcases g with ⟨f,k,u⟩
  rcases g' with ⟨f',k',u'⟩
  change k = k' at he
  subst k'
  have e : u = u' := Subtype.ext (funext fun j => (h.2.1 j).symm.trans (h'.2.1 j))
  subst u'
  rfl

theorem fits_iff (x : Point r (Word p s L)) :
    (∃! g, Fits g x) ↔ ∃ j, Same (table x j) := by
  classical
  constructor
  · rintro ⟨g,h,_⟩
    exact ⟨_,h.2.2⟩
  rintro ⟨j,hj⟩
  let A := univ.filter (fun z => Same (table x z))
  have hn : A.Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  let k := A.min' hn
  have hk : Same (table x k) := (mem_filter.mp (A.min'_mem hn)).2
  have hp : ∀ a : Fin k.val, ¬ Same (table x (prior k a)) := by
    intro a ha
    exact (not_le_of_gt (prior_lt k a)) (A.min'_le _ (mem_filter.mpr ⟨mem_univ _,ha⟩))
  let u : Miss r k.val := ⟨_,hp⟩
  let t : Key p s L r := (fun i => family (x i),⟨k,u⟩)
  have ht : Fits t x := ⟨fun _ => rfl,fun _ => rfl,hk⟩
  exact ⟨t,ht,fun _ h => h.unique ht⟩

theorem key_card (hr : 0 < r) (p s L : ℕ) :
    Nat.card (Key p s L r) = Nat.card (Family p s L)^r *
      ∑ j ∈ range L, (2^r-2)^j := by
  rw [Nat.card_prod,Nat.card_sigma]
  change Nat.card (Fin r → _) * _ = _
  rw [Nat.card_fun,Nat.card_fin]
  simp_rw [misses hr]
  rw [Fin.sum_univ_eq_sum_range (fun j => (2^r-2)^j)]

theorem signature_le (p L : ℕ) : Nat.card (Signature p L) ≤ 4^p := by
  rw [← pair_card]
  exact Nat.card_le_card_of_injective (fun x => x.val.val)
    (fun _ _ h => Subtype.ext (Subtype.ext h))

theorem key_le (hr : 0 < r) (p s L : ℕ) :
    Nat.card (Key p s L r) ≤ (4^p*(s+1))^r * (L * (2^L)^r) := by
  rw [key_card hr,Nat.card_prod,Nat.card_fin]
  apply Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (signature_le p L)) _)
  calc
    _ ≤ ∑ _j ∈ range L, (2^r)^L := by
      apply sum_le_sum
      intro j hj
      exact le_trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
        (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) (mem_range.mp hj).le)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_id,← pow_mul,
        Nat.mul_comm r L,pow_mul 2 L r]

/-- A polynomial bound for any choice with `2^L ≤ 2*h^c`, e.g.
when `L` rounds `c log₂ h` upwards. -/
theorem key_poly (hr : 0 < r) {h c : ℕ} (width : 2*(8*L)+s = h)
    (hl : 2^L ≤ 2*h^c) :
    Nat.card (Key (8*L) s L r) ≤
      ((2*h^c)^16*(h+1))^r * (h*(2*h^c)^r) := by
  apply le_trans (key_le hr _ _ _)
  have z : 4^(8*L) = (2^L)^16 := by
    rw [show 4 = 2^2 from rfl,← pow_mul,← pow_mul]
    congr 1
    omega
  rw [z]
  exact Nat.mul_le_mul
    (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.pow_le_pow_left hl _) (by omega)) _)
    (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hl _))

/-! Put back all inspected positions, including fixed ones, and flatten
to actual subsets of the first `2*p+s` bit positions. -/

/-- A bit position in one of the inspected pairs. -/
def pos (ib : Fin p × Bool) : ℕ := 2*ib.1.val + ib.2.toNat

theorem pos_lt (ib : Fin p × Bool) : pos ib < 2*p := by
  have := Bool.toNat_le ib.2
  unfold pos
  omega

theorem pos_injective : Function.Injective (pos (p := p)) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ e
  have ha := Bool.toNat_le a
  have hb := Bool.toNat_le b
  change 2*i.val + a.toNat = 2*j.val + b.toNat at e
  refine Prod.ext (Fin.ext (by dsimp; omega)) ?_
  have h : a.toNat = b.toNat := by omega
  cases a <;> cases b <;> simp_all

def atPair (x : Bool × Bool) (b : Bool) : Bool := if b then x.2 else x.1

def headMask (x : Pairs p) : Mask :=
  (univ.filter (fun ib : Fin p × Bool => atPair (x ib.1) ib.2)).image pos

theorem head_mem {x : Pairs p} {i : Fin p} {b : Bool} :
    pos (i,b) ∈ headMask x ↔ atPair (x i) b := by
  simp [headMask,pos_injective.eq_iff]

theorem head_lt {x : Pairs p} {n : ℕ} (hn : n ∈ headMask x) : n < 2*p := by
  obtain ⟨ib,_,rfl⟩ := mem_image.mp hn
  exact pos_lt ib

theorem head_card (x : Pairs p) :
    (headMask x).card = ∑ i, ((x i).1.toNat + (x i).2.toNat) := by
  rw [headMask,card_image_of_injective _ pos_injective,card_filter,
    Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  cases h : x i with
  | mk a b => cases a <;> cases b <;> simp [atPair,h]

theorem restored_head_card (x : Prefix p L) (b : Point L Bool) :
    (headMask (restore x b).val).card = (headMask x.val).card := by
  rw [head_card,head_card]
  apply sum_congr rfl
  intro i _
  change (rewritePairs x b i).1.toNat + (rewritePairs x b i).2.toNat = _
  by_cases h : ∃ j, slot x j = i
  · obtain ⟨j,rfl⟩ := h
    rw [rewrite_hit,slot_pair]
    cases b j <;> cases bits x j <;> rfl
  · rw [rewrite_miss x b i h]

def tailMask (p : ℕ) (u : Tail s) : Mask := u.val.image (2*p+·)

theorem tail_mem {u : Tail s} {j : ℕ} :
    2*p+j ∈ tailMask p u ↔ j ∈ u.val := by simp [tailMask]

theorem tail_bounds {u : Tail s} {n : ℕ} (hn : n ∈ tailMask p u) :
    2*p ≤ n ∧ n < 2*p+s := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
  have := mem_range.mp (tail_subset u hj)
  omega

def flat (x : Raw p s) : Mask := headMask x.1 ∪ tailMask p x.2

theorem flat_subset (x : Raw p s) : flat x ⊆ range (2*p+s) := by
  intro n hn
  rw [mem_range]
  rcases mem_union.mp hn with h | h
  · exact (head_lt h).trans_le (Nat.le_add_right _ _)
  · exact (tail_bounds h).2

theorem flat_card (x : Raw p s) : (flat x).card = (headMask x.1).card + x.2.val.card := by
  have hd : Disjoint (headMask x.1) (tailMask p x.2) :=
    disjoint_left.mpr (fun _ h k => (not_le_of_gt (head_lt h)) (tail_bounds k).1)
  rw [flat,card_union_of_disjoint hd,tailMask,
    card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)]

theorem flat_head (x : Raw p s) (i : Fin p) (b : Bool) :
    pos (i,b) ∈ flat x ↔ atPair (x.1 i) b := by
  have hn : pos (i,b) ∉ tailMask p x.2 :=
    fun h => (not_le_of_gt (pos_lt _)) (tail_bounds h).1
  rw [flat,mem_union,head_mem,or_iff_left hn]

theorem flat_tail (x : Raw p s) (j : ℕ) :
    2*p+j ∈ flat x ↔ j ∈ x.2.val := by
  have hn : 2*p+j ∉ headMask x.1 := fun h => (not_le_of_gt (head_lt h)) (Nat.le_add_right _ _)
  rw [flat,mem_union,tail_mem,or_iff_right hn]

theorem flat_inj : Function.Injective (flat (p := p) (s := s)) := by
  intro x y e
  have h (i : Fin p) (b : Bool) : atPair (x.1 i) b = atPair (y.1 i) b := by
    apply Bool.eq_iff_iff.mpr
    rw [← flat_head x,← flat_head y,e]
  apply Prod.ext
  · exact funext fun i => Prod.ext (h i false) (h i true)
  · apply Subtype.ext
    ext j
    rw [← flat_tail x,← flat_tail y,e]

/-- The representation covers exactly all `2*p+s`-bit masks. -/
def flatEquiv (p s : ℕ) : Raw p s ≃ Tail (2*p+s) :=
  Equiv.ofBijective (fun x => ⟨flat x,mem_powerset.mpr (flat_subset x)⟩)
    ((Nat.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => flat_inj (congrArg Subtype.val h),
       (raw_card p s).trans (tail_card _).symm⟩)

def mask (x : Word p s L) : Mask := flat (x.1.val,x.2)

def masksOf (z : Point r (Word p s L)) : Point r Mask := fun i => mask (z i)

theorem mask_inj : Function.Injective (mask (p := p) (s := s) (L := L)) := by
  intro x y e
  have h := flat_inj (a₁ := (x.1.val,x.2)) (a₂ := (y.1.val,y.2)) e
  exact Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Prod.mk.inj h).2

theorem masks_inj : Function.Injective (masksOf (r := r) (p := p) (s := s) (L := L)) :=
  fun _ _ h => funext fun i => mask_inj (congrFun h i)

theorem mask_family_card (x : Word p s L) :
    (mask x).card = (headMask (family x).1.val.val).card + (family x).2.val := by
  change (flat (x.1.val,x.2)).card = (headMask (restore x.1 _).val).card + x.2.val.card
  rw [flat_card,restored_head_card]

theorem markers_selected (x : Word p s L) : L ≤ (mask x).card := by
  let f (j : Fin L) := pos (slot x.1 j,bits x.1 j)
  have h : Function.Injective f := fun _ _ e =>
    (slot_mono x.1).injective (Prod.mk.inj (pos_injective e)).1
  have sub : univ.image f ⊆ mask x := by
    intro n hn
    obtain ⟨j,_,rfl⟩ := mem_image.mp hn
    unfold f mask
    rw [flat_head]
    change atPair (x.1.val (slot x.1 j)) (bits x.1 j) = true
    rw [slot_pair]
    cases bits x.1 j <;> rfl
  simpa only [card_image_of_injective _ h,card_univ,Fintype.card_fin] using card_le_card sub

/-- Each group is a set of *actual* tuples of masks. -/
def Listed (g : Key p s L r) (Z : Point r Mask) : Prop :=
  ∃ x, Fits g x ∧ masksOf x = Z

/-- Tuples outside all groups are the discarded tuples. -/
def Discarded (p s L : ℕ) (Z : Point r Mask) : Prop :=
  ¬ ∃ g : Key p s L r, Listed g Z

def mass (g : Key p s L r) : ℕ :=
  ∑ i, ((headMask (g.1 i).1.val.val).card + (g.1 i).2.val)

/-- The strict precedences used in the paper. Families of equal weight
and distinct keys with the same family and rank may be tie broken. -/
def Earlier (g' g : Key p s L r) : Prop :=
  mass g' < mass g ∨ (g'.1 = g.1 ∧ rank g < rank g')

theorem mass_eq {g' g : Key p s L r} (he : g'.1 = g.1) : mass g' = mass g := by
  unfold mass
  rw [he]

theorem Earlier.irrefl (g : Key p s L r) : ¬ Earlier g g := by simp [Earlier]

theorem Earlier.trans {g₁ g₂ g₃ : Key p s L r} (u : Earlier g₁ g₂)
    (v : Earlier g₂ g₃) : Earlier g₁ g₃ := by
  rcases u with u|⟨u,a⟩ <;> rcases v with v|⟨v,b⟩
  · exact .inl (u.trans v)
  · exact .inl (u.trans_eq (mass_eq v))
  · exact .inl ((mass_eq u).trans_lt v)
  · exact .inr ⟨u.trans v,b.trans a⟩

theorem Fits.weight (hx : Fits g x) : weightOf (masksOf x) = mass g := by
  apply sum_congr rfl
  intro i _
  rw [masksOf,mask_family_card,hx.1]

theorem Listed.bounds {Z : Point r Mask} (h : Listed g Z) (i : Fin r) :
    Z i ⊆ range (2*p+s) ∧ L ≤ (Z i).card := by
  obtain ⟨x,_,rfl⟩ := h
  exact ⟨flat_subset _,markers_selected (x i)⟩

theorem Listed.weight {Z : Point r Mask} (h : Listed g Z) : weightOf Z = mass g := by
  obtain ⟨x,hx,rfl⟩ := h
  exact hx.weight

theorem Listed.unique {Z : Point r Mask} (u : Listed g Z) (v : Listed g' Z) : g = g' := by
  obtain ⟨x,hx,rfl⟩ := u
  obtain ⟨y,hy,h⟩ := v
  have := masks_inj h
  subst y
  exact hx.unique hy

/-- The retained count has no multiplicity from indexing the masks
by pairs and tails or from indexing the groups. -/
theorem listed_card (p s L r : ℕ) :
    Nat.card {Z : Point r Mask // ∃ g : Key p s L r, Listed g Z} =
      Nat.card (Retained p s L r) := by
  let A := {Z : Point r Mask // ∃ g : Key p s L r, Listed g Z}
  let f (x : Retained p s L r) : A :=
    ⟨masksOf x.val,by
      obtain ⟨g,h,_⟩ := (fits_iff x.val).mpr x.property
      exact ⟨g,x.val,h,rfl⟩⟩
  have h : Function.Bijective f := by
    constructor
    · exact fun _ _ he => Subtype.ext (masks_inj (congrArg Subtype.val he))
    · rintro ⟨_,g,x,hx,rfl⟩
      exact ⟨⟨x,_,hx.2.2⟩,rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective _ h)).symm

theorem table_corner (a : Point r Bool) (x y : Point r (Word p s L))
    (j : Fin L) (i : Fin r) :
    table (corner a x y) j i = if a i then table x j i else table y j i := by
  cases h : a i <;> simp [table,corner,h]

theorem Fits.corner_earlier (hx : Fits g x) (hy : Fits g y)
    (flip : ∀ i, table x (rank g) i ≠ table y (rank g) i)
    (a : Point r Bool) (le : ∃ i, a i = true) (ri : ∃ i, a i = false)
    (hz : Fits g' (corner a x y)) :
    g'.1 = g.1 ∧ rank g < rank g' := by
  constructor
  · funext i
    rw [← hz.1 i]
    cases ha : a i <;> simp [corner,ha,hx.1,hy.1]
  obtain ⟨b,hb⟩ := hz.2.2
  rcases lt_trichotomy (rank g') (rank g) with lt | eq | gt
  · exfalso
    apply hx.before lt
    refine ⟨b,fun i => ?_⟩
    let j : Fin (rank g).val := ⟨(rank g').val,lt⟩
    have he : table x (rank g') = table y (rank g') :=
      (hx.2.1 j).trans (hy.2.1 j).symm
    have h := hb i
    rwa [table_corner,← he,ite_self] at h
  · exfalso
    obtain ⟨i,hi⟩ := le
    obtain ⟨j,hj⟩ := ri
    obtain ⟨c,hc⟩ := hy.2.2
    have l := hb i
    have z := hb j
    rw [eq,table_corner,ite_eq_left hi] at l
    rw [eq,table_corner,ite_eq_right (by simp [hj])] at z
    exact flip i (l.trans (z.symm.trans ((hc j).trans (hc i).symm)))
  · exact gt

/-- The full Walsh support, excluding the two distinguished terms,
uses only earlier groups or discarded masks. Every deleted bit gives
strictly lower total weight. Every surviving mixed corner uses the
same families and loses agreement through the active rank. -/
theorem raw_triangular (hx : Fits g x) (hy : Fits g y)
    (flip : ∀ i, table x (rank g) i ≠ table y (rank g) i)
    {Z : Point r Mask} (hz : Z ∈ ColorPerturb.grid (masksOf x) (masksOf y))
    (old : Z ≠ masksOf x) (new : Z ≠ masksOf y) :
    Discarded p s L Z ∨ ∃ g' : Key p s L r, Listed g' Z ∧ Earlier g' g := by
  classical
  by_cases out : ∃ g' : Key p s L r, Listed g' Z
  · obtain ⟨g',hg⟩ := out
    refine .inr ⟨g',hg,?_⟩
    let a (i : Fin r) : Bool := decide (Z i ⊆ masksOf x i)
    let z := corner a x y
    have sub (i : Fin r) : Z i ⊆ masksOf z i := by
      have h := ColorPerturb.term_subset (Fintype.mem_piFinset.mp hz i)
      by_cases he : Z i ⊆ mask (x i)
      · have ha : a i = true := decide_eq_true he
        simpa [masksOf,z,corner,ha] using he
      · have ha : a i = false := decide_eq_false he
        simpa [masksOf,z,corner,ha] using h.resolve_left he
    by_cases he : Z = masksOf z
    · have le : ∃ i, a i = true := by
        by_contra! ha
        apply new
        rw [he]
        funext i
        simp [masksOf,z,corner,ha]
      have ri : ∃ i, a i = false := by
        by_contra! ha
        apply old
        rw [he]
        funext i
        have t : a i = true := by cases h : a i <;> simp_all
        simp [masksOf,z,corner,t]
      obtain ⟨u,hu,hu'⟩ := hg
      have euz : u = z := masks_inj (hu'.trans he)
      subst u
      exact .inr (hx.corner_earlier hy flip a le ri hu)
    · have hm : weightOf (masksOf z) = mass g := by
        apply sum_congr rfl
        intro i _
        rw [masksOf,mask_family_card]
        have hf : family (z i) = g.1 i := by
          cases ha : a i <;> simp [z,corner,ha,hx.1,hy.1]
        rw [hf]
      left
      rw [← hg.weight,← hm]
      apply sum_lt_sum (fun i _ => card_le_card (sub i))
      obtain ⟨i,hi⟩ : ∃ i, Z i ≠ masksOf z i := by
        by_contra! he'
        exact he (funext he')
      exact ⟨i,mem_univ _,card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub i,hi⟩)⟩
  · exact .inl out

/-! The local axis order lists a free orientation suffix together with a
tail of fixed weight. Combine the reflected Boolean traversal with the
reflected fixed-weight traversal of `ColorOrder.gray_exists`. -/

abbrev Payload (s m : ℕ) := Point m Bool × Tail s

variable {m : ℕ}

def Near (u v : Payload s m) : Prop :=
  (u.1 = v.1 ∧ (u.2 = v.2 ∨ Swap u.2.val v.2.val)) ∨
  (u.2 = v.2 ∧ ∃ j, ∀ i, i ≠ j → u.1 i = v.1 i)

theorem Near.refl (u : Payload s m) : Near u u := .inl ⟨rfl,.inl rfl⟩

theorem Near.symm {u v : Payload s m} (h : Near u v) : Near v u := by
  rcases h with ⟨e,f⟩|⟨e,j,h⟩
  · exact .inl ⟨e.symm,f.imp Eq.symm Swap.symm⟩
  · exact .inr ⟨e.symm,j,fun _ h' => (h _ h').symm⟩

structure AxisOrder (k : ℕ) (l : List (Payload s m)) : Prop where
  nonempty : l ≠ []
  nodup : l.Nodup
  mem : ∀ x, x ∈ l ↔ x.2.val.card = k
  moves : ∀ {u v}, Step l u v → Near u v

theorem axis_order {k : ℕ} (hk : k ≤ s) (m : ℕ) :
    ∃ l : List (Payload s m), AxisOrder k l := by
  obtain ⟨a,ha⟩ := gray_exists hk
  let prop (u : Mask) := u ∈ (range s).powerset
  have ain : ∀ u ∈ a, prop u := fun _ hu => mem_powerset.mpr ((ha.mem _).mp hu).1
  let t := a.attachWith prop ain
  have tn : t ≠ [] := fun h => ha.nonempty (List.attachWith_eq_nil_iff.mp h)
  have ts {u v : Tail s} (e : Step t u v) : Swap u.val v.val := by
    apply ha.moves
    have hh : Step (t.map Subtype.val) u.val v.val := Step.map.mpr ⟨u,v,e,rfl,rfl⟩
    rwa [List.attachWith_map_subtype_val] at hh
  obtain ⟨l,_,_,_,hl,_,_⟩ := tiled_traversal (fun _ : Fin m => [false,true])
    (fun _ => by simp) (fun _ => by simp)
  have hm (b : Point m Bool) : b ∈ l :=
    (hl.mem _).mpr (fun i => by cases b i <;> simp)
  refine ⟨snake l t,?_,nodup_snake hl.nodup (List.nodup_attachWith.mpr ha.nodup),?_,?_⟩
  · obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil _ tn
    exact List.ne_nil_of_mem (mem_snake.mpr ⟨hm (fun _ => false),hu⟩)
  · rintro ⟨b,u⟩
    rw [mem_snake,and_iff_right (hm _),List.mem_attachWith,ha.mem,and_iff_right (tail_subset u)]
  · rintro ⟨b,u⟩ ⟨c,v⟩ e
    rw [step_snake hl.nodup tn] at e
    rcases e with ⟨_,rfl,he⟩|⟨he,rfl,_⟩
    · refine .inl ⟨rfl,.inr ?_⟩
      split at he
      · exact (ts he).symm
      · exact ts he
    · obtain ⟨j,_,hj⟩ := hl.moves he
      exact .inr ⟨rfl,j,hj⟩

/-- Number of free marker ranks strictly after the agreeing rank. -/
def remSize (k : Fin L) := L - (k.val+1)

def later (k : Fin L) (j : Fin (remSize k)) : Fin L :=
  ⟨k.val + 1 + j.val,by have hj := j.isLt; unfold remSize at hj; omega⟩

theorem later_lt (k : Fin L) (j : Fin (remSize k)) : k < later k j := by
  change k.val < k.val + 1 + j.val
  omega

abbrev Field (s : ℕ) (k : Fin L) := Bool × Payload s (remSize k)

/-- Fill the prefix from the key, insert the shared bit, then read the
suffix from this axis's free choices. -/
def expand (g : Key p s L r) (i : Fin r) (v : Field s (rank g)) (j : Fin L) : Bool :=
  if h : j < rank g then g.2.2.val ⟨j.val,h⟩ i
  else if h' : rank g < j then
    v.2.1 ⟨j.val - ((rank g).val+1),by unfold remSize; omega⟩
  else v.1

@[simp] theorem expand_prior (g : Key p s L r) (i : Fin r) (v : Field s (rank g))
    (j : Fin (rank g).val) :
    expand g i v (prior (rank g) j) = g.2.2.val j i := by
  rw [expand,dite_eq_left (prior_lt _ _)]
  rfl

@[simp] theorem expand_rank (g : Key p s L r) (i : Fin r) (v : Field s (rank g)) :
    expand g i v (rank g) = v.1 := by simp [expand]

@[simp] theorem expand_later (g : Key p s L r) (i : Fin r) (v : Field s (rank g))
    (j : Fin (remSize (rank g))) :
    expand g i v (later (rank g) j) = v.2.1 j := by
  rw [expand,dite_eq_right (not_lt_of_gt (later_lt _ _)),dite_eq_left (later_lt _ _)]
  exact congrArg v.2.1 (Fin.ext (by simp [later]))

def entry (g : Key p s L r) (i : Fin r) (v : Field s (rank g)) : Word p s L :=
  (restore (g.1 i).1.val (expand g i v),v.2.2)

theorem entry_inj (g : Key p s L r) (i : Fin r) : Function.Injective (entry g i) := by
  intro u v e
  have he : expand g i u = expand g i v := by
    simpa [entry] using congrArg (fun w => bits w.1) e
  exact Prod.ext (by simpa using congrFun he (rank g))
    (Prod.ext (funext fun j => by simpa using congrFun he (later (rank g) j))
      (congrArg (fun w : Word p s L => w.2) e))

def entries (g : Key p s L r) (u : Point r (Field s (rank g))) : Point r (Word p s L) :=
  fun i => entry g i (u i)

theorem entries_fits (g : Key p s L r) (b : Bool)
    (u : Point r (Payload s (remSize (rank g))))
    (h : ∀ i, (u i).2.val.card = (g.1 i).2.val) :
    Fits g (entries g (mark b u)) := by
  refine ⟨fun i => Prod.ext ?_ (Fin.ext (h i)),?_,⟨b,?_⟩⟩
  · simp [family,entries,entry]
  · intro j
    funext i
    simp [table,entries,entry]
  · intro i
    simp [table,entries,entry,mark]

theorem Fits.build (h : Fits g x) :
    ∃ (b : Bool) (u : Point r (Payload s (remSize (rank g)))),
      (∀ i, (u i).2.val.card = (g.1 i).2.val) ∧ entries g (mark b u) = x := by
  obtain ⟨b,hb⟩ := h.2.2
  let u (i : Fin r) : Payload s (remSize (rank g)) :=
    (fun j => table x (later (rank g) j) i,(x i).2)
  refine ⟨b,u,fun i => congrArg (fun f => f.2.val) (h.1 i),?_⟩
  funext i
  have he : expand g i (mark b u i) = bits (x i).1 := by
    funext j
    rcases lt_trichotomy j (rank g) with lt|eq|gt
    · let a : Fin (rank g).val := ⟨j.val,lt⟩
      have t := congrFun (h.2.1 a) i
      exact (expand_prior g i _ a).trans t.symm
    · rw [eq,expand_rank]
      exact (hb i).symm
    · let a : Fin (remSize (rank g)) :=
        ⟨j.val-((rank g).val+1),by unfold remSize; omega⟩
      have hj : j = later (rank g) a := Fin.ext (by dsimp [later,a]; omega)
      rw [hj,expand_later]
      rfl
  refine Prod.ext ?_ rfl
  change restore (g.1 i).1.val (expand g i (mark b u i)) = _
  rw [he,← h.1 i]
  exact (restore_twice _ _ _).trans (restore_self _)

theorem key_nonempty (g : Key p s L r) : ∃ Z, Listed g Z := by
  let u (i : Fin r) : Payload s (remSize (rank g)) :=
    (fun _ => false, ⟨range (g.1 i).2.val,
      mem_powerset.mpr (range_mono (Nat.lt_succ_iff.mp (g.1 i).2.isLt))⟩)
  exact ⟨_,_,entries_fits g false u (fun i => card_range _),rfl⟩

/-! Bound the number of private bits in the restored masks. -/

theorem changed_head (x : Prefix p L) (b c : Point L Bool) (J : Finset (Fin L))
    (h : ∀ j, j ∉ J → b j = c j) :
    (headMask (restore x b).val \ headMask (restore x c).val).card ≤ J.card := by
  let f (j : Fin L) := pos (slot x j,b j)
  suffices sub : headMask (rewritePairs x b) \ headMask (rewritePairs x c) ⊆ J.image f from
    (card_le_card sub).trans card_image_le
  intro n hn
  obtain ⟨hb,hc⟩ := mem_sdiff.mp hn
  obtain ⟨⟨i,u⟩,hu,rfl⟩ := mem_image.mp hb
  have ht := (mem_filter.mp hu).2
  change atPair (rewritePairs x b i) u = true at ht
  rw [head_mem] at hc
  clear hu
  rename' ht => hu
  by_cases hm : ∃ j, slot x j = i
  · obtain ⟨j,rfl⟩ := hm
    rw [rewrite_hit] at hu hc
    have he : b j = u := by cases e : b j <;> cases u <;> simp_all [pair,atPair]
    refine mem_image.mpr ⟨j,?_,by simp [f,he]⟩
    by_contra no
    exact hc (by rw [← h j no]; exact hu)
  · rw [rewrite_miss x b _ hm] at hu
    rw [rewrite_miss x c _ hm] at hc
    exact (hc hu).elim

theorem private_at (x : Prefix p L) (b c : Point L Bool) (u v : Tail s)
    (j : Fin L) (h : b j ≠ c j) :
    (mask (restore x b,u) \ mask (restore x c,v)).Nonempty := by
  refine ⟨pos (slot x j,b j),mem_sdiff.mpr ?_⟩
  unfold mask
  rw [flat_head,flat_head]
  change atPair (rewritePairs x b (slot x j)) (b j) = true ∧
    ¬ atPair (rewritePairs x c (slot x j)) (b j) = true
  rw [rewrite_hit,rewrite_hit]
  cases he : b j <;> cases hf : c j <;> simp_all [pair,atPair]

theorem changed_mask (x : Prefix p L) (b c : Point L Bool) (u v : Tail s)
    (J : Finset (Fin L)) (h : ∀ j, j ∉ J → b j = c j) :
    (mask (restore x b,u) \ mask (restore x c,v)).card ≤ J.card + (u.val \ v.val).card := by
  let P := headMask (restore x b).val
  let Q := headMask (restore x c).val
  have hs : mask (restore x b,u) \ mask (restore x c,v) ⊆
      (P \ Q) ∪ (tailMask p u \ tailMask p v) := by
    intro i hi
    change i ∈ (P ∪ tailMask p u) \ (Q ∪ tailMask p v) at hi
    simp only [mem_sdiff,mem_union] at hi ⊢
    grind
  apply (card_le_card hs).trans
  apply (card_union_le _ _).trans
  apply Nat.add_le_add (changed_head x b c J h)
  rw [tailMask,tailMask,← image_sdiff _ _ (fun _ _ h => Nat.add_left_cancel h)]
  exact card_image_le

theorem rank_cases (k j : Fin L) :
    (∃ a, j = prior k a) ∨ j = k ∨ (∃ a, j = later k a) := by
  rcases lt_trichotomy j k with h|h|h
  · exact .inl ⟨⟨j.val,h⟩,rfl⟩
  · exact .inr (.inl h)
  · refine .inr (.inr ⟨⟨j.val-(k.val+1),by unfold remSize; omega⟩,?_⟩)
    exact Fin.ext (by dsimp [later]; omega)

theorem entry_change (g : Key p s L r) (i : Fin r) {u v : Field s (rank g)}
    (h : Near u.2 v.2) :
    (mask (entry g i u) \ mask (entry g i v)).card ≤ 2 := by
  rcases h with ⟨he,ht⟩|⟨ht,j,hj⟩
  · have hc : (u.2.2.val \ v.2.2.val).card ≤ 1 := by
      rcases ht with ht|ht
      · simp [ht]
      · exact ht.one.le
    have hh : ∀ a, a ∉ ({rank g} : Finset _) → expand g i u a = expand g i v a := by
      intro a ha
      rcases rank_cases (rank g) a with ⟨b,rfl⟩|rfl|⟨b,rfl⟩
      · simp
      · simp at ha
      · simp [he]
    apply (changed_mask _ _ _ _ _ _ hh).trans
    rw [card_singleton]
    exact Nat.add_le_add_left hc 1
  · let J := ({rank g,later (rank g) j} : Finset (Fin L))
    have hh : ∀ a, a ∉ J → expand g i u a = expand g i v a := by
      intro a ha
      rcases rank_cases (rank g) a with ⟨b,rfl⟩|rfl|⟨b,rfl⟩
      · simp
      · simp [J] at ha
      · have hbj : b ≠ j := by rintro rfl; simp [J] at ha
        simp [hj b hbj]
    apply (changed_mask _ _ _ _ _ _ hh).trans
    simp only [ht,Finset.sdiff_self,card_empty,Nat.add_zero]
    exact card_le_two

theorem entry_private (g : Key p s L r) (i : Fin r) {u v : Field s (rank g)}
    (flip : u.1 ≠ v.1) (h : Near u.2 v.2) :
    let d := (mask (entry g i u) \ mask (entry g i v)).card
    d = 1 ∨ d = 2 := by
  have hf : expand g i u (rank g) ≠ expand g i v (rank g) := by simpa
  have hp : 0 < (mask (entry g i u) \ mask (entry g i v)).card :=
    card_pos.mpr (private_at _ _ _ _ _ _ hf)
  have hl := entry_change g i h
  dsimp only
  omega

/-! Transport a partition of directed steps along independent axis
embeddings. Empty products are made uniformly empty, so even their
per-axis tables can be bounded. -/

section Transport

variable {A B I : Type} {l : List (Point r A)} {R : I → Box r A}

def mapPoint (e : Fin r → A → B) (x : Point r A) : Point r B := fun i => e i (x i)

theorem mapPoint_inj {e : Fin r → A → B} (hi : ∀ i, Function.Injective (e i)) :
    Function.Injective (mapPoint e) := fun _ _ h => funext fun i => hi i (congrFun h i)

def mapTile (e : Fin r → A → B) (c : Box r A) : Box r B :=
  fun i a b => ∃ u v, c i u v ∧ e i u = a ∧ e i v = b

theorem holds_tile {e : Fin r → A → B} {c : Box r A} {u v : Point r B} :
    Holds (mapTile e c) u v ↔
      ∃ x y, Holds c x y ∧ mapPoint e x = u ∧ mapPoint e y = v := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := Classical.axiomOfChoice (fun i => h i)
    obtain ⟨y,hy⟩ := Classical.axiomOfChoice hx
    exact ⟨x,y,fun i => (hy i).1,funext fun i => (hy i).2.1,funext fun i => (hy i).2.2⟩
  · rintro ⟨x,y,h,rfl,rfl⟩
    exact fun i => ⟨x i,y i,h i,rfl,rfl⟩

theorem mapTiles {e : Fin r → A → B} (hi : ∀ i, Function.Injective (e i)) (t : Tiles l R) :
    Tiles (l.map (mapPoint e)) (fun k => mapTile e (R k)) := by
  constructor
  · intro u v
    rw [Step.map]
    constructor
    · rintro ⟨x,y,h,rfl,rfl⟩
      obtain ⟨k,hk⟩ := (t.cover _ _).mp h
      exact ⟨k,holds_tile.mpr ⟨x,y,hk,rfl,rfl⟩⟩
    · rintro ⟨k,hk⟩
      obtain ⟨x,y,h,rfl,rfl⟩ := holds_tile.mp hk
      exact ⟨x,y,(t.cover _ _).mpr ⟨k,h⟩,rfl,rfl⟩
  · intro u v i j ha hb
    obtain ⟨x,y,hi',rfl,rfl⟩ := holds_tile.mp ha
    obtain ⟨x',y',hj,ea,eb⟩ := holds_tile.mp hb
    rw [mapPoint_inj hi ea,mapPoint_inj hi eb] at hj
    exact t.unique hi' hj

def trim (C : Box r A) : Box r A :=
  fun i a b => C i a b ∧ ∃ x y, Holds C x y

theorem trimTiles (t : Tiles l R) : Tiles l (fun k => trim (R k)) := by
  constructor
  · intro u v
    rw [t.cover]
    constructor
    · rintro ⟨k,hk⟩
      exact ⟨k,fun i => ⟨hk i,u,v,hk⟩⟩
    · rintro ⟨k,hk⟩
      exact ⟨k,fun i => (hk i).1⟩
  · intro u v i j hi hj
    exact t.unique (x := u) (y := v) (fun a => (hi a).1) (fun a => (hj a).1)

theorem successor_unique {a : List A} {x y z : A}
    (ha : a.Nodup) (h : Step a x y) (k : Step a x z) : y = z := by
  induction a with
  | nil => exact (Step.nil h).elim
  | cons b a ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp ha
    rcases Step.cons.mp h with hy|⟨rfl,hy⟩ <;> rcases Step.cons.mp k with hz|⟨e,hz⟩
    · exact ih hd hy hz
    · exact (hn (e.symm ▸ hy.left)).elim
    · exact (hn hz.left).elim
    · exact Option.some.inj (hy.symm.trans hz)

theorem splice_step (t : Tiles l R) (k : I) (i : Fin r)
    {x y : Point r A} (hh : Holds (R k) x y) {a b : A} (h : R k i a b) :
    Step l (Function.update x i a) (Function.update y i b) := by
  refine (t.cover _ _).mpr ⟨k,fun j => ?_⟩
  by_cases e : j = i
  · subst j
    simpa
  · simpa [e] using hh j

/-- On a repetition-free list, a directed pair of any nonempty
box is determined by its source coordinate. -/
theorem trim_next (t : Tiles l R) (hd : l.Nodup) (k : I) (i : Fin r)
    {a b b' : A} (h : trim (R k) i a b) (h' : trim (R k) i a b') : b = b' := by
  obtain ⟨u,v,hv⟩ := h.2
  have eq := successor_unique hd (splice_step t k i hv h.1) (splice_step t k i hv h'.1)
  simpa using congrFun eq i

/-- Domain size of every local table, for every predicate including
the constant true predicate. -/
theorem trim_count {l : List (Point r Mask)} {R : I → Box r Mask}
    (t : Tiles l R) (hd : l.Nodup) (n : ℕ)
    (bd : ∀ X ∈ l, ∀ i, X i ⊆ range n)
    (P : Box r Mask) (k : I) (i : Fin r) :
    Nat.card (LocalHits (fun j => trim (R j)) P k i) ≤ 2^n := by
  let H := LocalHits (fun j => trim (R j)) P k i
  have sub (z : H) : z.val.1 ⊆ range n := by
    obtain ⟨x,y,h⟩ := z.property.1.2
    have he := splice_step t k i h z.property.1.1
    simpa using bd _ he.left i
  let f (z : H) : Tail n := ⟨z.val.1,mem_powerset.mpr (sub z)⟩
  have hf : Function.Injective f := by
    rintro ⟨⟨a,b⟩,h⟩ ⟨⟨a',b'⟩,h'⟩ he
    have e : a = a' := congrArg Subtype.val he
    subst a'
    exact Subtype.ext (Prod.ext rfl (trim_next t hd k i h.1 h'.1))
  rw [← tail_card]
  exact Nat.card_le_card_of_injective f hf

end Transport

/-! Every actual group has a full traversal satisfying the paper's
claims for every Walsh row, at most `2^(r+1)-1` disjoint tiles, and
axis tables needing at most as many entries as there are masks. -/

structure RawGroup (g : Key p s L r) (l : List (Point r Mask)) : Prop where
  nodup : l.Nodup
  mem : ∀ Z, Z ∈ l ↔ Listed g Z
  privateBits : ∀ {X Y}, Step l X Y → ∀ i,
    let d := (X i \ Y i).card
    let e := (Y i \ X i).card
    (d = 1 ∨ d = 2) ∧ (e = 1 ∨ e = 2)
  triangular : ∀ {X Y}, Step l X Y → ∀ Z ∈ ColorPerturb.grid X Y, Z ≠ X → Z ≠ Y →
    Discarded p s L Z ∨ ∃ g' : Key p s L r, Listed g' Z ∧ Earlier g' g

variable {F : Fin r → List (Payload s (remSize (rank g)))}
    {l : List (Point r (Field s (rank g)))}

def axisMap (g : Key p s L r) (i : Fin r) (v : Field s (rank g)) : Mask :=
  mask (entry g i v)

theorem axisMap_inj (g : Key p s L r) (i : Fin r) : Function.Injective (axisMap g i) :=
  mask_inj.comp (entry_inj g i)

theorem build_raw (h : GroupOrder F l)
    (a : ∀ i, AxisOrder (g.1 i).2.val (F i)) :
    RawGroup g (l.map (mapPoint (axisMap g))) := by
  have hf {u : Point r (Field s (rank g))} (hu : u ∈ l) : Fits g (entries g u) := by
    obtain ⟨b,x,hx,rfl⟩ := (h.mem u).mp hu
    exact entries_fits g b x (fun i => ((a i).mem _).mp (hx i))
  refine ⟨h.nodup.map (mapPoint_inj (axisMap_inj g)),?_,?_,?_⟩
  · intro Z
    rw [List.mem_map]
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨_,hf hu,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨b,u,hu,rfl⟩ := hx.build
      exact ⟨mark b u,(h.mem _).mpr ⟨b,u,fun i => ((a i).mem _).mpr (hu i),rfl⟩,rfl⟩
  · intro X Y e i
    obtain ⟨u,v,he,rfl,rfl⟩ := Step.map.mp e
    obtain ⟨b,x,y,rfl,rfl,move⟩ := h.moves he
    have hn : Near (x i) (y i) := by
      rcases move with rfl|⟨j,hj,eq⟩
      · exact Near.refl _
      by_cases hi : i = j
      · subst j
        exact hj.elim (a i).moves (fun e => ((a i).moves e).symm)
      · rw [eq i hi]
        exact Near.refl _
    have hb : b ≠ !b := by cases b <;> decide
    exact ⟨entry_private g i (u := mark b x i) (v := mark (!b) y i) hb hn,
      entry_private g i (u := mark (!b) y i) (v := mark b x i) hb.symm hn.symm⟩
  · intro X Y e Z hz old new
    obtain ⟨u,v,he,rfl,rfl⟩ := Step.map.mp e
    apply raw_triangular (hf he.left) (hf he.right) _ hz old new
    obtain ⟨b,x,y,rfl,rfl,_⟩ := h.moves he
    intro i
    cases b <;> simp [table,entries,entry,mark]

theorem raw_group (hr : 0 < r) (g : Key p s L r) :
    ∃ (l : List (Point r Mask)) (I : Type) (f : Fintype I) (R : I → Box r Mask),
      RawGroup g l ∧ @Fintype.card I f + 1 = 2^(r+1) ∧ Tiles l R ∧
      ∀ (P : Box r Mask) (k : I) (i : Fin r), Nat.card (LocalHits R P k i) ≤ 2^(2*p+s) := by
  obtain ⟨F,a⟩ := Classical.axiomOfChoice fun i =>
    axis_order (Nat.lt_succ_iff.mp (g.1 i).2.isLt) (remSize (rank g))
  obtain ⟨l,I,f,R,h,c,t⟩ := tiled_group hr (fun i => (a i).nonempty) (fun i => (a i).nodup)
  have path := build_raw h a
  have mapped := mapTiles (axisMap_inj g) t
  refine ⟨_,I,f,_,path,c,trimTiles mapped,?_⟩
  exact trim_count mapped path.nodup _ fun X hX i => (((path.mem X).mp hX).bounds i).1

namespace RawGroup

variable {w : List (Point r Mask)} (h : RawGroup g w) {X Y : Point r Mask}

include h

theorem nonempty : w ≠ [] := by
  obtain ⟨Z,hZ⟩ := key_nonempty g
  exact List.ne_nil_of_mem ((h.mem Z).mpr hZ)

theorem boxes (e : Step w X Y) : ColorPerturb.Boxes X Y := by
  intro i
  obtain ⟨ha,hb⟩ := h.privateBits e i
  exact ⟨card_pos.mp (by omega),card_pos.mp (by omega)⟩

theorem intersection (e : Step w X Y) (i : Fin r) :
    L-2 ≤ (X i ∩ Y i).card ∧ (Y i).card ≤ (X i ∩ Y i).card + 2 := by
  have hL := (((h.mem Y).mp e.right).bounds i).2
  have hp := (h.privateBits e i).2
  have hc := card_sdiff_add_card_inter (Y i) (X i)
  rw [inter_comm] at hc
  omega

theorem cost (e : Step w X Y) :
    weightOf Y ≤ (∑ i, (X i ∩ Y i).card) + 2*r := by
  have k := sum_le_sum (s := univ) fun i _ => (h.intersection e i).2
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id,
    Nat.mul_comm r] at k
  exact k

/-- The large-mask condition depends only on L and r, independently
of all coordinates restored from the prefix. -/
theorem large (e : Step w X Y) (hl : 4*r ≤ 2^(L-2)) (i : Fin r) :
    4 * (r:ℚ) ≤ ColorPerturb.denom (X i) (Y i) := by
  have k := hl.trans (Nat.pow_le_pow_right (by decide) (h.intersection e i).1)
  unfold ColorPerturb.denom
  exact_mod_cast k

theorem small (e : Step w X Y) (hr : 0 < r) (hl : 4*r ≤ 2^(L-2)) (i : Fin r) :
    ColorPerturb.eta (X i) (Y i) ≤ 1/(4*(r:ℚ)) := by
  have hp : (0:ℚ) < 4*r := by exact_mod_cast (show 0 < 4*r by omega)
  simpa only [one_div,ColorPerturb.eta] using one_div_le_one_div_of_le hp (h.large e hl i)

theorem growth (e : Step w X Y) (hr : 0 < r) (hl : 4*r ≤ 2^(L-2))
    (a : Point r Mask → ℚ) (eq : ColorPerturb.Tight X Y a)
    (earlier : (∑ Z ∈ ColorPerturb.remainder X Y, |a Z|) ≤ |a X|) :
    2 * |a X| ≤ |a Y| ∧ (2:ℚ)^weightOf Y * |a X| ≤ 2^(2*r+1) * |a Y| := by
  have sm := ColorPerturb.small_sum hr (h.large e hl)
  exact ⟨(ColorPerturb.growth hr (h.boxes e) eq sm earlier).1,
    ColorPerturb.growth_weight hr (h.boxes e) eq sm earlier (h.cost e)⟩

theorem integral (e : Step w X Y) (a : Point r Mask → ℚ) (eq : ColorPerturb.Tight X Y a)
    (off : ∀ Z, Discarded p s L Z → a Z = 0)
    (early : ∀ g', Earlier g' g → ∀ Z, Listed g' Z → ∃ z : ℤ, a Z = z)
    (old : ∃ z : ℤ, a X = z) : ∃ z : ℤ, a Y = z := by
  apply ColorPerturb.next_integral (h.boxes e) eq
  intro Z hz n
  by_cases hZ : Z = X
  · subst Z
    exact old
  rcases h.triangular e Z hz hZ n with out|⟨g',list,prior⟩
  · exact ⟨0,by rw [off Z out,Int.cast_zero]⟩
  · exact early _ prior Z list

end RawGroup

/-! Concatenate the groups in the prescribed order. The rank tie break
has to run in the decreasing direction. The family and mixed-prefix
tie breaks may be arbitrary. -/

/-- Enumeration data for one grid. Record both the actual group lists
and the test partition of each list. -/
structure Plan (p s L r : ℕ) where
  keys : List (Key p s L r)
  nodup : keys.Nodup
  complete : ∀ g, g ∈ keys
  order : keys.Pairwise (fun g₁ g₂ => ¬ Earlier g₂ g₁)
  path : Key p s L r → List (Point r Mask)
  group : ∀ g, RawGroup g (path g)
  tiles : ∀ g, ∃ (I : Type) (f : Fintype I) (R : I → Box r Mask),
    @Fintype.card I f + 1 = 2^(r+1) ∧ Tiles (path g) R ∧
    ∀ (P : Box r Mask) (k : I) (i : Fin r), Nat.card (LocalHits R P k i) ≤ 2^(2*p+s)

/-- Lexicographic sort, first by total weight, then family, then
decreasing first agreement. The initial list breaks remaining ties. -/
theorem plan_exists (hr : 0 < r) (p s L : ℕ) : Nonempty (Plan p s L r) := by
  classical
  let K := Key p s L r
  let _ := Fintype.ofFinite K
  let Fm := Point r (Family p s L)
  let _ := Fintype.ofFinite Fm
  let fam := Fintype.equivFin Fm
  let priority (g : K) := toLex (mass g,toLex ((fam g.1).val, L - (rank g).val))
  let ordered (g h : K) : Prop := priority g ≤ priority h
  have _ : Std.Total ordered := ⟨fun a b => le_total (priority a) (priority b)⟩
  have _ : IsTrans K ordered := ⟨fun _ _ _ => le_trans⟩
  let u := (univ : Finset K).toList
  let t := u.mergeSort (fun a b => decide (ordered a b))
  have ord : t.Pairwise (fun a b => ¬ Earlier b a) := by
    apply (List.pairwise_mergeSort' ordered u).imp
    intro a b h e
    apply (not_lt_of_ge h)
    rcases e with he | ⟨he,hrk⟩
    · exact Prod.Lex.toLex_lt_toLex.mpr (.inl he)
    · refine Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨mass_eq he,?_⟩)
      refine Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨congrArg (fun w => (fam w).val) he,?_⟩)
      change L - (rank b).val < L - (rank a).val
      omega
  obtain ⟨path,hp⟩ := Classical.axiomOfChoice (fun g : K => raw_group hr g)
  refine ⟨t,List.nodup_mergeSort.mpr (nodup_toList _),
    fun g => List.mem_mergeSort.mpr (mem_toList.mpr (mem_univ g)),ord,path,?_,?_⟩
  · intro g
    obtain ⟨_,_,_,h,_⟩ := hp g
    exact h
  · intro g
    obtain ⟨I,f,R,_,h⟩ := hp g
    exact ⟨I,f,R,h⟩

namespace Plan

variable (S : Plan p s L r)

/-- The actual sequence of retained mask tuples. -/
def words := S.keys.flatMap S.path

theorem words_nodup : S.words.Nodup := by
  rw [words,List.nodup_flatMap]
  refine ⟨fun g _ => (S.group g).nodup,?_⟩
  have h : S.keys.Pairwise (· ≠ ·) := S.nodup
  refine h.imp ?_
  intro a b e
  apply List.disjoint_iff_ne.mpr
  rintro u hu v hv rfl
  exact e ((((S.group a).mem u).mp hu).unique (((S.group b).mem u).mp hv))

theorem words_mem (Z : Point r Mask) :
    Z ∈ S.words ↔ ∃ g : Key p s L r, Listed g Z := by
  rw [words,List.mem_flatMap]
  constructor
  · rintro ⟨g,_,h⟩
    exact ⟨g,((S.group g).mem _).mp h⟩
  · rintro ⟨g,h⟩
    exact ⟨g,S.complete _,((S.group g).mem _).mpr h⟩

theorem words_length : S.words.length = Nat.card (Retained p s L r) := by
  classical
  rw [← listed_card,← List.toFinset_card_of_nodup S.words_nodup,
    ← Nat.card_eq_finsetCard]
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight (fun _ => List.mem_toFinset.trans (S.words_mem _))

theorem keys_length : S.keys.length = Nat.card (Key p s L r) := by
  classical
  let _ := Fintype.ofFinite (Key p s L r)
  have e : S.keys.toFinset = univ := by
    ext g
    simp [S.complete g]
  rw [← List.toFinset_card_of_nodup S.nodup,e,card_univ,Nat.card_eq_fintype_card]

/-- The number of within-group transitions, charging no test to
the first tuple in each group. -/
def steps := (S.keys.map (fun g => (S.path g).length - 1)).sum

theorem steps_exact : S.steps + Nat.card (Key p s L r) = Nat.card (Retained p s L r) := by
  rw [← S.words_length,← S.keys_length,words,List.length_flatMap,steps]
  have h (l : List (Key p s L r)) :
      (l.map (fun g => (S.path g).length - 1)).sum + l.length =
        (l.map (fun g => (S.path g).length)).sum := by
    induction l with
    | nil => simp
    | cons g t ih =>
      have p := List.length_pos_of_ne_nil (S.group g).nonempty
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      omega
  exact h S.keys

theorem words_sorted :
    S.words.Pairwise (fun X Y => ∀ g g' : Key p s L r,
      Listed g X → Listed g' Y → ¬ Earlier g' g) := by
  rw [words,List.pairwise_flatMap]
  constructor
  · intro g _
    have h : (S.path g).Pairwise (fun X Y => Listed g X ∧ Listed g Y) := by
      apply List.pairwise_iff_getElem.mpr
      exact fun _ _ _ _ _ => ⟨((S.group g).mem _).mp (List.getElem_mem _),
        ((S.group g).mem _).mp (List.getElem_mem _)⟩
    refine h.imp ?_
    intro _ _ hb a b ha hc
    rw [ha.unique hb.1,hc.unique hb.2]
    exact Earlier.irrefl _
  · refine S.order.imp ?_
    intro g g' no X hx Y hy a b ha hb
    rw [ha.unique (((S.group g).mem _).mp hx),hb.unique (((S.group g').mem _).mp hy)]
    exact no

theorem before {X Z : Point r Mask} {u v : List (Point r Mask)}
    (split : S.words = u ++ X :: v) (hx : Listed g X) (hz : Listed g' Z)
    (he : Earlier g' g) : Z ∈ u := by
  have hm := (S.words_mem Z).mpr ⟨g',hz⟩
  have ho := S.words_sorted
  rw [split] at hm ho
  rw [List.mem_append,List.mem_cons] at hm
  rcases hm with hu|rfl|hv
  · exact hu
  · rw [hz.unique hx] at he
    exact (Earlier.irrefl _ he).elim
  · exact ((List.pairwise_cons.mp (List.pairwise_append.mp ho).2.1).1 Z hv g g' hx hz he).elim

/-- Internal steps use tight rectangle rows. All other consecutive
pairs are joins between successive groups. -/
def Inside (X Y : Point r Mask) := ∃ g, Step (S.path g) X Y

theorem inside_step {X Y : Point r Mask} (he : S.Inside X Y) : Step S.words X Y := by
  obtain ⟨g,hg⟩ := he
  obtain ⟨u,v,h⟩ := List.mem_iff_append.mp (S.complete g)
  rw [words,h,List.flatMap_append,List.flatMap_cons]
  exact Step.append.mpr (.inr (.inl (Step.append.mpr (.inl hg))))

/-- All nondistinguished terms that survive occur strictly ahead of
the old coordinate, including on the first step of a group. -/
theorem support {X Y Z : Point r Mask} {u v : List (Point r Mask)}
    (split : S.words = u ++ X :: v) (e : S.Inside X Y)
    (hz : Z ∈ ColorPerturb.remainder X Y) : Z ∈ u ∨ Discarded p s L Z := by
  obtain ⟨g,he⟩ := e
  obtain ⟨new,hZ⟩ := mem_erase.mp hz
  obtain ⟨old,hZ⟩ := mem_erase.mp hZ
  rcases (S.group g).triangular he Z hZ old new with out | ⟨g',h,e⟩
  · exact .inr out
  · exact .inl (S.before split (((S.group g).mem _).mp he.left) h e)

/-! The homogeneous sequence. We work in one grid and set its
first value to one. Every discarded coordinate, including the unused
constant when viewed as an entry of this system, is assigned zero.
These are the coefficients a, not the color moments c. -/

open Theory.ColorPerturb

def Row (a : Point r Mask → ℚ) (X Y : Point r Mask) : Prop :=
  (S.Inside X Y → Tight X Y a) ∧ (¬S.Inside X Y → a Y = 2 * a X)

structure Solves (a : Point r Mask → ℚ) (init : ℚ := 1) : Prop where
  off : ∀ Z, Discarded p s L Z → a Z = 0
  first : ∀ X, S.words.head? = some X → a X = init
  next : ∀ {X Y}, Step S.words X Y → S.Row a X Y

variable {X Y Z : Point r Mask} {u v : List (Point r Mask)}

theorem inside_boxes (he : S.Inside X Y) : Boxes X Y := by
  obtain ⟨g,hg⟩ := he
  exact (S.group g).boxes hg

theorem step_split (split : S.words = u ++ X :: Y :: v) : Step S.words X Y := by
  exact ⟨u,v,by rw [split,List.append_assoc]; rfl⟩

theorem not_future (split : S.words = u ++ Y :: v)
    {A B : Point r Mask} (he : Step u A B) (hi : S.Inside A B) :
    Y ∉ grid A B := by
  have hm : Y ∈ Y :: v := by simp
  have nd := S.words_nodup
  have ho := S.words_sorted
  have hw := (S.words_mem Y).mp (by rw [split]; simp)
  rw [split] at nd ho
  have ne := (List.nodup_append.mp nd).2.2
  obtain ⟨g,hg⟩ := hi
  intro hy
  rcases (S.group g).triangular hg Y hy (ne _ he.left _ hm).symm (ne _ he.right _ hm).symm
    with out|⟨g',hz,earlier⟩
  · exact out hw
  · exact (ho.rel_of_mem_append he.left hm g g' (((S.group g).mem A).mp hg.left) hz) earlier

theorem diagonal_ne (h : S.Inside X Y) : row X Y Y ≠ 0 := by
  intro he
  have hv := scaled_new (S.inside_boxes h)
  rw [he,mul_zero] at hv
  exact (pow_ne_zero _ (show (-1:ℚ) ≠ 0 by decide)) hv.symm

theorem solve_next (a : Point r Mask → ℚ) (hn : X ≠ Y) :
    ∃ t : ℚ, S.Row (Function.update a Y t) X Y := by
  classical
  by_cases h : S.Inside X Y
  · let D := row X Y Y
    have hd : D ≠ 0 := S.diagonal_ne h
    let V := ∑ Z ∈ (grid X Y).erase Y, row X Y Z * a Z
    let t := -V / D
    refine ⟨t,fun _ => ?_,fun no => (no h).elim⟩
    rw [Tight,← add_sum_erase _ _ (grid_new X Y),Function.update_self]
    have e : (∑ Z ∈ (grid X Y).erase Y, row X Y Z * Function.update a Y t Z) = V := by
      exact sum_congr rfl fun Z hz => by rw [Function.update_of_ne (mem_erase.mp hz).1]
    rw [e]
    change D * (-V / D) + V = 0
    rw [mul_div_cancel₀ _ hd,neg_add_cancel]
  · exact ⟨2 * a X,fun h' => (h h').elim,fun _ => by simp [hn]⟩

theorem prefix_solve (u v : List (Point r Mask)) (split : S.words = u ++ v) :
    ∃ a : Point r Mask → ℚ,
      (∀ Z, Z ∉ u → a Z = 0) ∧
      (∀ X, u.head? = some X → a X = 1) ∧
      (∀ {X Y}, Step u X Y → S.Row a X Y) := by
  induction u using List.reverseRecOn generalizing v with
  | nil => exact ⟨fun _ => 0,fun _ _ => rfl,(fun _ he => by cases he),fun e => (Step.nil e).elim⟩
  | append_singleton u Y ih =>
    rw [List.append_assoc,List.singleton_append] at split
    obtain ⟨a,off,first,next⟩ := ih _ split
    have nd := S.words_nodup
    rw [split] at nd
    have ne (x) (hx : x ∈ u) := (List.nodup_append.mp nd).2.2 x hx Y (by simp)
    rcases List.eq_nil_or_concat u with rfl|⟨t,X,hu⟩
    · refine ⟨fun Z => if Z = Y then 1 else 0,?_,?_,?_⟩
      · intro Z hz
        simp_all
      · intro Z h
        simp at h
        rw [← h]
        simp
      · exact fun e => (Step.single e).elim
    rw [List.concat_eq_append] at hu
    have hx : X ∈ u := by rw [hu]; simp
    obtain ⟨b,hb⟩ := S.solve_next a (ne X hx)
    refine ⟨Function.update a Y b,?_,?_,?_⟩
    · intro Z hz
      simp only [List.mem_append,List.mem_singleton,not_or] at hz
      rw [Function.update_of_ne hz.2,off _ hz.1]
    · intro Z hz
      rw [List.head?_append_of_ne_nil _ (List.ne_nil_of_mem hx)] at hz
      rw [Function.update_of_ne (ne Z (List.mem_of_mem_head? hz)),first Z hz]
    · intro A B he
      rcases Step.append.mp he with he|he|⟨ha,hB⟩
      · constructor
        · intro hi
          have old := (next he).1 hi
          have no := S.not_future split he hi
          unfold Tight
          rw [← old]
          exact sum_congr rfl fun Z hz => by
            rw [Function.update_of_ne (show Z ≠ Y by rintro rfl; contradiction)]
        · intro hi
          rw [Function.update_of_ne (ne B he.right),Function.update_of_ne (ne A he.left)]
          exact (next he).2 hi
      · exact (Step.single he).elim
      · rw [hu,List.getLast?_concat,Option.some.injEq] at ha
        rw [List.head?_cons,Option.some.injEq] at hB
        rw [← ha,← hB]
        exact hb

theorem solve : ∃ a, S.Solves a := by
  obtain ⟨a,off,first,next⟩ := S.prefix_solve S.words [] (by simp)
  exact ⟨a,fun Z hz => off _ fun h => hz ((S.words_mem Z).mp h),first,next⟩

theorem solution_eq {a b : Point r Mask → ℚ} {z : ℚ}
    (ha : S.Solves a z) (hb : S.Solves b z) :
    a = b := by
  have fill (u v : List (Point r Mask)) (split : S.words = u ++ v) :
      ∀ X ∈ u, a X = b X := by
    induction u using List.reverseRecOn generalizing v with
    | nil => simp
    | append_singleton u Y ih =>
      rw [List.append_assoc,List.singleton_append] at split
      intro Z hz
      rw [List.mem_append,List.mem_singleton] at hz
      have prev := ih _ split
      rcases hz with he|rfl
      · exact prev _ he
      rcases List.eq_nil_or_concat u with rfl|⟨t,X,hu⟩
      · have h : S.words.head? = some Z := by rw [split]; rfl
        rw [ha.first _ h,hb.first _ h]
      rw [List.concat_eq_append] at hu
      have hx := prev X (by rw [hu]; simp)
      have hsplit : S.words = t ++ X :: Z :: v := by rw [split,hu,List.append_assoc]; rfl
      have e := S.step_split hsplit
      by_cases h : S.Inside X Z
      · have h₁ := (ha.next e).1 h
        have h₂ := (hb.next e).1 h
        have heq : (∑ W ∈ (grid X Z).erase Z, row X Z W * a W) =
            ∑ W ∈ (grid X Z).erase Z, row X Z W * b W := by
          apply sum_congr rfl
          intro W hw
          by_cases w : W = X
          · rw [w,hx]
          have hz : W ∈ remainder X Z := mem_erase.mpr ⟨(mem_erase.mp hw).1,
            mem_erase.mpr ⟨w,(mem_erase.mp hw).2⟩⟩
          rcases S.support hsplit h hz with ht|out
          · rw [prev _ (by rw [hu]; exact List.mem_append_left _ ht)]
          · rw [ha.off _ out,hb.off _ out]
        rw [Tight,← add_sum_erase _ _ (grid_new X Z),heq] at h₁
        rw [Tight,← add_sum_erase _ _ (grid_new X Z)] at h₂
        exact mul_left_cancel₀ (S.diagonal_ne h) (add_right_cancel (h₁.trans h₂.symm))
      · rw [(ha.next e).2 h,(hb.next e).2 h,hx]
  funext Z
  by_cases h : Z ∈ S.words
  · exact fill S.words [] (by simp) _ h
  have out : Discarded p s L Z := fun he => h ((S.words_mem _).mpr he)
  rw [ha.off _ out,hb.off _ out]

open scoped Classical in
/-- Only the weights of noninitial entries of groups contribute to
the sharper growth estimate. -/
def score (Z : Point r Mask) : ℕ :=
  if ∃ X, S.Inside X Z then weightOf Z else 0

theorem score_head (h : S.words.head? = some X) : S.score X = 0 := by
  obtain ⟨v,hv⟩ := List.head?_eq_some_iff.mp h
  have hn := S.words_nodup
  rw [hv,List.nodup_cons] at hn
  apply ite_eq_right
  rintro ⟨Y,e⟩
  have s := S.inside_step e
  rw [hv] at s
  rcases Step.cons.mp s with a|⟨_,a⟩
  · exact hn.1 a.right
  · exact hn.1 (List.mem_of_mem_head? a)

theorem score_step (e : Step S.words X Y) (h : ¬S.Inside X Y) : S.score Y = 0 := by
  apply ite_eq_right
  rintro ⟨Z,he⟩
  have eq := successor_unique (List.nodup_reverse.mpr S.words_nodup)
    (Step.rev.mpr e) (Step.rev.mpr (S.inside_step he))
  exact h (eq.symm ▸ he)

theorem next_bounds (hr : 0 < r) (hl : 4*r ≤ 2^(L-2))
    {a : Point r Mask → ℚ} (ha : S.Solves a)
    (split : S.words = u ++ X :: Y :: v)
    (int : ∀ Z ∈ u ++ [X], ∃ z : ℤ, a Z = z)
    (tail : (∑ Z ∈ u.toFinset, |a Z|) ≤ |a X|) :
    (∃ z : ℤ, a Y = z) ∧ 2 * |a X| ≤ |a Y| ∧
      (2:ℚ)^S.score Y * |a X| ≤ 2^(2*r+1) * |a Y| := by
  have e := S.step_split split
  by_cases h : S.Inside X Y
  · have eq := (ha.next e).1 h
    have sub (Z) (hz : Z ∈ remainder X Y) : Z ∈ u ∨ Discarded p s L Z :=
      S.support split h hz
    have before : (∑ Z ∈ remainder X Y, |a Z|) ≤ |a X| := by
      apply le_trans _ tail
      rw [← sum_filter_of_ne (p := fun Z => Z ∈ u) (s := remainder X Y)
        (f := fun Z => |a Z|) (fun Z hz nz =>
          (sub Z hz).resolve_right fun ho => nz (by rw [ha.off Z ho,abs_zero]))]
      exact sum_le_sum_of_subset_of_nonneg
        (fun Z hz => List.mem_toFinset.mpr (mem_filter.mp hz).2) (fun _ _ _ => abs_nonneg _)
    have sc : S.score Y = weightOf Y := ite_eq_left ⟨X,h⟩
    rw [sc]
    obtain ⟨g,hg⟩ := h
    refine ⟨?_,(S.group g).growth hg hr hl a eq before⟩
    apply next_integral ((S.group g).boxes hg) eq
    intro Z hz new
    by_cases old : Z = X
    · exact int Z (by simp [old])
    rcases sub Z (mem_erase.mpr ⟨new,mem_erase.mpr ⟨old,hz⟩⟩) with hu|out
    · exact int Z (List.mem_append_left _ hu)
    · exact ⟨0,by rw [ha.off Z out,Int.cast_zero]⟩
  · have eq := (ha.next e).2 h
    obtain ⟨z,hz⟩ := int X (by simp)
    have h₂ : 2 * |a X| = |a Y| := by rw [eq,abs_mul,abs_of_pos (by norm_num : (0:ℚ)<2)]
    refine ⟨⟨2*z,by rw [eq,hz,Int.cast_mul,Int.cast_ofNat]⟩,h₂.le,?_⟩
    rw [S.score_step e h,pow_zero,one_mul]
    have b := one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2) (n := 2*r+1)
    linarith [mul_le_mul_of_nonneg_right b (abs_nonneg (a Y)),abs_nonneg (a X)]

/-- Integer coefficients, doubling, and the sharp weight estimate,
all deduced from the actual ordered equations and the single
large-marker hypothesis. -/
theorem prefix_bounds (hr : 0 < r) (hl : 4*r ≤ 2^(L-2))
    {a : Point r Mask → ℚ} (ha : S.Solves a)
    (u : List (Point r Mask)) (X : Point r Mask) (v : List (Point r Mask))
    (split : S.words = u ++ X :: v) :
    (∀ Z ∈ u ++ [X], ∃ z : ℤ, a Z = z) ∧
    (∑ Z ∈ u.toFinset, |a Z|) ≤ |a X| ∧ (2:ℚ)^u.length ≤ |a X| ∧
    (2:ℚ)^((u ++ [X]).map S.score).sum ≤ 2^((2*r+1)*u.length) * |a X| := by
  induction u using List.reverseRecOn generalizing X v with
  | nil =>
    have h : S.words.head? = some X := by rw [split]; rfl
    rw [ha.first X h]
    refine ⟨?_,by simp [S.score_head h]⟩
    intro Z hz
    simp only [List.nil_append,List.mem_singleton] at hz
    exact ⟨1,by rw [hz,ha.first _ h,Int.cast_one]⟩
  | append_singleton u Y ih =>
    rw [List.append_assoc,List.singleton_append] at split
    obtain ⟨hi,ht,hb,hw⟩ := ih Y _ split
    obtain ⟨ix,grow,sharp⟩ := S.next_bounds hr hl ha split hi ht
    refine ⟨?_,?_,?_,?_⟩
    · intro Z hz
      rcases List.mem_append.mp hz with h|h
      · exact hi _ h
      · rwa [List.mem_singleton.mp h]
    · have h : Y ∉ u.toFinset := by
        have nd := S.words_nodup
        rw [split,List.nodup_append] at nd
        exact fun hh => nd.2.2 Y (List.mem_toFinset.mp hh) Y (by simp) rfl
      have eq : (u ++ [Y]).toFinset = insert Y u.toFinset := by ext; simp
      rw [eq,sum_insert h]
      linarith
    · rw [List.length_append,List.length_singleton,pow_succ']
      exact le_trans (mul_le_mul_of_nonneg_left hb (by norm_num)) grow
    · rw [List.map_append,List.sum_append,List.map_singleton,List.sum_singleton,pow_add,
        List.length_append,List.length_singleton,Nat.mul_add,Nat.mul_one,pow_add]
      calc
        _ ≤ 2^((2*r+1)*u.length) * |a Y| * 2^S.score X :=
          mul_le_mul_of_nonneg_right hw (pow_pos (by norm_num) _).le
        _ = 2^((2*r+1)*u.length) * (2^S.score X * |a Y|) := by ring
        _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left sharp (pow_pos (by norm_num) _).le

/-! Finite weight accounting. All bits occur in half of the ambient
tuples, by simultaneous complementation. Discarded tuples and group
starts may lose up to the whole width of one tuple each. -/

def cube (r h : ℕ) : Finset (Point r Mask) :=
  Fintype.piFinset (fun _ => (range h).powerset)

variable {h : ℕ}

theorem cube_card (r h : ℕ) : (cube r h).card = (2^h)^r := by
  rw [cube,Fintype.card_piFinset]
  simp

theorem in_cube : Z ∈ cube r h ↔ ∀ i, Z i ⊆ range h := by
  simp only [cube,Fintype.mem_piFinset,mem_powerset]

theorem cube_bound (hZ : Z ∈ cube r h) : weightOf Z ≤ r*h := by
  have g := sum_le_sum (s := univ) fun i _ => card_le_card (in_cube.mp hZ i)
  simpa [weightOf] using g

def complement (h : ℕ) (X : Point r Mask) : Point r Mask := fun i => range h \ X i

theorem cube_weight (r h : ℕ) :
    2 * (∑ X ∈ cube r h, weightOf X) = (2^h)^r * (r*h) := by
  have closed (X : Point r Mask) : complement h X ∈ cube r h :=
    in_cube.mpr (fun _ => sdiff_subset)
  have inv (X) (hx : X ∈ cube r h) : complement h (complement h X) = X :=
    funext fun i => Finset.sdiff_sdiff_eq_self (in_cube.mp hx i)
  have e : (∑ X ∈ cube r h, weightOf (complement h X)) = ∑ X ∈ cube r h, weightOf X := by
    apply sum_bij (fun X _ => complement h X) (fun X _ => closed X)
    · intro X hx Y hy he
      rw [← inv X hx,he,inv Y hy]
    · exact fun X hx => ⟨_,closed X,inv X hx⟩
    · exact fun _ _ => rfl
  have w (X) (hx : X ∈ cube r h) : weightOf (complement h X) + weightOf X = r*h := by
    unfold weightOf
    rw [← sum_add_distrib]
    calc
      _ = ∑ _i : Fin r, h := by
        apply sum_congr rfl
        intro i _
        have b := in_cube.mp hx i
        have le := card_le_card b
        rw [complement,card_sdiff_of_subset b,Nat.sub_add_cancel le,card_range]
      _ = _ := by simp
  rw [two_mul]
  calc
    _ = (∑ X ∈ cube r h, weightOf (complement h X)) + ∑ X ∈ cube r h, weightOf X :=
      congrArg (· + _) e.symm
    _ = ∑ _ ∈ cube r h, r*h := by rw [← sum_add_distrib]; exact sum_congr rfl w
    _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.cast_id,cube_card]

theorem words_subset : S.words.toFinset ⊆ cube r (2*p+s) := by
  intro Z hz
  obtain ⟨g,h⟩ := (S.words_mem _).mp (List.mem_toFinset.mp hz)
  exact in_cube.mpr (fun i => (h.bounds i).1)

theorem block_weight (g : Key p s L r) :
    ((S.path g).map weightOf).sum ≤ ((S.path g).map S.score).sum + r*(2*p+s) := by
  have hn := (S.group g).nonempty
  cases he : S.path g with
  | nil => contradiction
  | cons X t =>
    have hx := ((S.group g).mem X).mp (by rw [he]; simp)
    have le := cube_bound (in_cube.mpr (fun i => (hx.bounds i).1))
    have h : t.map weightOf = t.map S.score := by
      apply List.map_congr_left
      intro Y hy
      obtain ⟨u,v,hu⟩ := List.mem_iff_append.mp hy
      have hu' : S.path g = (X::u) ++ Y :: v := by rw [he,hu]; rfl
      have hne : X::u ≠ [] := by simp
      have e : Step (S.path g) ((X::u).getLast hne) Y := by
        rw [hu']
        exact Step.append.mpr (.inr (.inr ⟨List.getLast?_eq_some_getLast hne,rfl⟩))
      exact Eq.symm (ite_eq_left ⟨_,g,e⟩)
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,h]
    omega

theorem charged_weight :
    (S.words.map weightOf).sum ≤ (S.words.map S.score).sum + S.keys.length * (r*(2*p+s)) := by
  have cap (ks : List (Key p s L r)) :
      ((ks.flatMap S.path).map weightOf).sum ≤
      ((ks.flatMap S.path).map S.score).sum + ks.length * (r*(2*p+s)) := by
    induction ks with
    | nil => simp
    | cons g t ih =>
      have := S.block_weight g
      rw [List.flatMap_cons,List.map_append,List.sum_append,List.map_append,
        List.sum_append,List.length_cons,Nat.succ_mul]
      omega
  exact cap S.keys

theorem total_score :
    let M := (2^(2*p+s))^r
    M * (r*(2*p+s)) / 2 ≤ (S.words.map S.score).sum + (M - S.steps) * (r*(2*p+s)) := by
  let D := cube r (2*p+s)
  let H := r*(2*p+s)
  let M := (2^(2*p+s))^r
  have sub : S.words.toFinset ⊆ D := S.words_subset
  have cap := sum_le_card_nsmul (D \ S.words.toFinset) weightOf H
    (fun _ hx => cube_bound (mem_sdiff.mp hx).1)
  have c : D.card = M := cube_card _ _
  rw [nsmul_eq_mul,Nat.cast_id,card_sdiff_of_subset sub,c,
    List.toFinset_card_of_nodup S.words_nodup] at cap
  have val : (∑ Z ∈ D, weightOf Z) = M*H/2 := by
    change _ = (2^(2*p+s))^r * (r*(2*p+s)) / 2
    rw [← cube_weight,Nat.mul_div_cancel_left _ (by decide)]
  have all := sum_sdiff (f := weightOf) sub
  rw [List.sum_toFinset _ S.words_nodup,val] at all
  have le := card_le_card sub
  rw [List.toFinset_card_of_nodup S.words_nodup,c] at le
  have count := S.steps_exact
  rw [← S.keys_length,← S.words_length] at count
  have eq : M-S.steps = M-S.words.length + S.keys.length := by omega
  have w : (S.words.map weightOf).sum ≤ (S.words.map S.score).sum + S.keys.length*H :=
    S.charged_weight
  change M*H/2 ≤ (S.words.map S.score).sum + (M-S.steps) * H
  rw [eq,Nat.add_mul,← all]
  exact (Nat.add_le_add cap w).trans_eq (by ac_rfl)

/-- Finite analogue of the logarithmic lower bound, without logarithms
or hidden constants. Here h is the bit width on one axis, M the number
of tuples, N the number retained and T the number of steps inside groups.
The loss in the exponent is at most `(M-T)rh + (2r+1)(N-1)`. -/
theorem final_bound (hr : 0 < r) (hl : 4*r ≤ 2^(L-2))
    {a : Point r Mask → ℚ} (ha : S.Solves a) (last : S.words.getLast? = some Y) :
    let h := 2*p+s
    let M := (2^h)^r
    let N := S.words.length
    (∃ z : ℤ, a Y = z) ∧ a Y ≠ 0 ∧ (2:ℚ)^(N-1) ≤ |a Y| ∧
    (2:ℚ)^(M*(r*h)/2) ≤ 2^((M-S.steps)*(r*h) + (2*r+1)*(N-1)) * |a Y| := by
  obtain ⟨u,hu⟩ := List.getLast?_eq_some_iff.mp last
  have sn : S.words.length - 1 = u.length := by rw [hu]; simp
  obtain ⟨hi,_,hpow,hb⟩ := S.prefix_bounds hr hl ha u Y [] hu
  rw [← hu] at hb
  dsimp only
  rw [sn]
  refine ⟨hi _ (by simp), abs_pos.mp ((pow_pos (by norm_num) _).trans_le hpow),hpow,?_⟩
  have sc := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) S.total_score
  rw [Nat.add_comm (S.words.map S.score).sum,pow_add (2:ℚ) _ (S.words.map S.score).sum] at sc
  apply sc.trans
  rw [pow_add (2:ℚ) _ ((2*r+1)*u.length),mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (pow_pos (by norm_num) _).le

theorem words_le : S.words.length ≤ (2^(2*p+s))^r := by
  have h := card_le_card S.words_subset
  rwa [List.toFinset_card_of_nodup S.words_nodup,cube_card] at h

theorem words_nonempty (hp : L ≤ p) (hl : 0 < L) : S.words ≠ [] := by
  let A : Prefix p L := ⟨fun _ => pair false,by simpa [eligible,pair]⟩
  let u : Tail s := ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  let X (i : Fin r) : Word p s L := (A,u)
  have one : Same (table X ⟨0,hl⟩) := ⟨bits A ⟨0,hl⟩,fun _ => rfl⟩
  obtain ⟨g,hg,_⟩ := (fits_iff X).mpr ⟨_,one⟩
  exact List.ne_nil_of_mem ((S.words_mem _).mpr ⟨g,X,hg,rfl⟩)

theorem terminal (hr : 0 < r) (hp : L ≤ p) (hl : 4*r ≤ 2^(L-2)) :
    ∃ Y, S.words.getLast? = some Y ∧
      ∃! a, S.Solves a ∧ (∃ z : ℤ, a Y = z) ∧ a Y ≠ 0 ∧
        (2:ℚ)^(S.words.length-1) ≤ |a Y| ∧
        (2:ℚ)^((2^(2*p+s))^r * (r*(2*p+s)) / 2) ≤
          2^(((2^(2*p+s))^r-S.steps)*(r*(2*p+s)) +
            (2*r+1)*(S.words.length-1)) * |a Y| := by
  have pos : 0 < L := by
    by_contra! he
    have e : L-2 = 0 := by omega
    rw [e,pow_zero] at hl
    omega
  obtain ⟨a,ha⟩ := S.solve
  have last := List.getLast?_eq_some_getLast (S.words_nonempty hp pos)
  exact ⟨_,last,a,⟨ha,S.final_bound hr hl ha last⟩,fun _ h => S.solution_eq h.1 ha⟩

end Plan

/-! The estimates for the paper's choice of marker length can be
checked entirely with powers of naturals. The next statements assume
an explicit polynomial times h² fits in the grid, as is eventual for
each fixed positive r. -/

/-- When `h ≥ 2`, rounding `3·2^(r-1)·log₂ h` upwards meets both
conditions here. -/
def MarkerScale (r h L : ℕ) : Prop :=
  h^(3*2^(r-1)) ≤ 2^L ∧ 2^L ≤ 2*h^(3*2^(r-1))

/-- Explicit polynomial upper bound for the number of groups. -/
def poly (r h : ℕ) : ℕ :=
  let a := 2*h^(3*2^(r-1))
  (a^16*(h+1))^r * (h*a^r)

/-- Exact cubic bound for the discarded fraction. Apply the one-block factor of two
to the d-th power of the missing fraction, where d is the length
of one block. This avoids rounding L/d down to an integer. -/
theorem cubic_discards (hr : 0 < r) {h : ℕ} (hh : 2 ≤ h)
    (scale : MarkerScale r h L) (width : 2*(8*L)+s = h) :
    let M := (2^h)^r
    (M - Nat.card (Retained (8*L) s L r))*h^3 ≤ (r+1)*M := by
  let d := 2^(r-1)
  have hd : 0 < d := Nat.pow_pos (by decide)
  have hs : (h^3)^d ≤ 2^L := by rw [← pow_mul]; exact scale.1
  have h₁ : (tooFew (8*L) L).card * h^3 ≤ 4^(8*L) := by
    have h₀ := Nat.pow_le_pow_right (show 0 < h^3 from Nat.pow_pos (by omega)) hd
    rw [pow_one] at h₀
    have hh := h₀.trans (hs.trans (Nat.pow_le_pow_left (by decide : 2 ≤ 4) L))
    exact (Nat.mul_le_mul_left _ hh).trans (eight_pairs L)
  have h₂ : Nat.card (Miss r L) * h^3 ≤ (2^r)^L := by
    have half := unanimous_discard hr (L:=d) (b:=1) (by simp [d])
    rw [misses hr,pow_one] at half
    rw [misses hr]
    have bound : ((2^r-2)^L * h^3)^d ≤ ((2^r)^L)^d := by
      rw [mul_pow,← pow_mul (2^r-2) L d,← pow_mul (2^r) L d,Nat.mul_comm L d,
        pow_mul (2^r-2) d L,pow_mul (2^r) d L]
      exact (Nat.mul_le_mul_left _ hs).trans (by
        rw [← mul_pow]
        exact Nat.pow_le_pow_left half L)
    exact Nat.le_of_not_gt fun e => (Nat.not_lt.mpr bound) (Nat.pow_lt_pow_left e hd.ne')
  have fm := all_discards hr h₁ h₂ s
  dsimp only at fm ⊢
  rwa [width] at fm

theorem finite_discards (hr : 0 < r) {h : ℕ} (hh : 2 ≤ h)
    (scale : MarkerScale r h L) (width : 2*(8*L)+s = h) :
    let M := (2^h)^r
    (M - Nat.card (Retained (8*L) s L r))*h^2 ≤ (r+1)*M ∧
      Nat.card (Key (8*L) s L r) ≤ poly r h := by
  have le := Nat.pow_le_pow_right (show 0 < h by omega) (by decide : 2 ≤ 3)
  exact ⟨(Nat.mul_le_mul_left _ le).trans (cubic_discards hr hh scale width),
    key_poly hr width scale.2⟩

theorem large_masks (hr : 0 < r) {h : ℕ} (hh : 16*r ≤ h)
    (scale : MarkerScale r h L) : 4*r ≤ 2^(L-2) := by
  have e : 1 ≤ 3*2^(r-1) := by
    have := Nat.pow_pos (a := 2) (n := r-1) (by decide)
    omega
  have le : h ≤ 2^L := by
    rw [← pow_one h]
    exact (Nat.pow_le_pow_right (by omega) e).trans scale.1
  have h₂ : 2 ≤ L := by
    by_contra! hbad
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show L ≤ 1 by omega)
    rw [pow_one] at this
    omega
  rw [← Nat.pow_sub_mul_pow 2 h₂] at le
  norm_num at le
  omega

theorem step_loss (hr : 0 < r) {h : ℕ} (hh : 2 ≤ h)
    (scale : MarkerScale r h L) (width : 2*(8*L)+s = h)
    (fit : poly r h * h^2 ≤ (2^h)^r) (S : Plan (8*L) s L r) :
    let M := (2^h)^r
    (M-S.steps)*h^2 ≤ (r+2)*M := by
  obtain ⟨hd,hk⟩ := finite_discards hr hh scale width
  have a := (Nat.mul_le_mul_right (h^2) hk).trans fit
  have b := S.steps_exact
  have c := S.words_le
  rw [width,S.words_length] at c
  dsimp only
  have he : (2^h)^r - S.steps = ((2^h)^r - Nat.card (Retained (8*L) s L r)) +
      Nat.card (Key (8*L) s L r) := by omega
  rw [he,Nat.add_mul,Nat.succ_mul (r+1)]
  exact Nat.add_le_add hd a

theorem finite_exponent (hr : 0 < r) {h : ℕ} (hh : 2 ≤ h) (wide : r*(r+2) ≤ h)
    (scale : MarkerScale r h L) (width : 2*(8*L)+s = h)
    (fit : poly r h * h^2 ≤ (2^h)^r) (S : Plan (8*L) s L r) :
    let M := (2^h)^r
    (M-S.steps)*(r*h) + (2*r+1)*(S.words.length-1) ≤ (2*r+2)*M := by
  let M := (2^h)^r
  have h₁ : (M-S.steps)*(r*h) ≤ M := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<h by omega)
    calc
      _ = r*((M-S.steps)*h^2) := by ring
      _ ≤ r*((r+2)*M) := Nat.mul_le_mul_left _ (step_loss hr hh scale width fit S)
      _ = r*(r+2)*M := (Nat.mul_assoc _ _ _).symm
      _ ≤ h*M := Nat.mul_le_mul_right _ wide
      _ = M*h := Nat.mul_comm _ _
  have le := S.words_le
  rw [width] at le
  have h₂ : (2*r+1)*(S.words.length-1) ≤ (2*r+1)*M :=
    Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans le)
  exact (Nat.add_le_add h₁ h₂).trans_eq (by ring)

/-- The single-grid conclusion under explicit finite parameter tests.
All Walsh rows, omitted terms, group joins and the initial normalization
are specified by the plan. In particular the final coefficient is
nonzero and the loss in its base-two logarithm is at most `(2*r+2)M`.
The statement involves no assumed existence or growth of coefficients. -/
theorem hardened_grid (hr : 0 < r) {h : ℕ} (hh : 16*r ≤ h) (wide : r*(r+2) ≤ h)
    (scale : MarkerScale r h L) (width : 2*(8*L)+s = h)
    (fit : poly r h * h^2 ≤ (2^h)^r) :
    let M := (2^h)^r
    ∃ (S : Plan (8*L) s L r) (Y : Point r Mask) (a : Point r Mask → ℚ),
      S.words.getLast? = some Y ∧ S.Solves a ∧ (∀ b, S.Solves b → b = a) ∧
      (∃ z : ℤ, a Y = z) ∧ a Y ≠ 0 ∧ (2:ℚ)^(S.words.length-1) ≤ |a Y| ∧
      (2:ℚ)^(M*(r*h)/2) ≤ 2^((2*r+2)*M) * |a Y| ∧
      (M-S.steps)*h^2 ≤ (r+2)*M ∧ Nat.card (Key (8*L) s L r) ≤ poly r h := by
  have h₂ : 2 ≤ h := by omega
  obtain ⟨S⟩ := plan_exists hr (8*L) s L
  obtain ⟨Y,last,a,⟨ha,hi,hn,hp,hb⟩,_⟩ :=
    S.terminal hr (by omega) (large_masks hr hh scale)
  refine ⟨S,Y,a,last,ha,fun _ b => S.solution_eq b ha,hi,hn,hp,?_,
    step_loss hr h₂ scale width fit S,(finite_discards hr h₂ scale width).2⟩
  rw [width] at hb
  have exp := finite_exponent hr h₂ wide scale width fit S
  exact hb.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) exp) (abs_nonneg _))

/-! Eventual feasibility, using elementary powers rather than a
passage to real logarithms. -/

def markerCount (r h : ℕ) := Nat.clog 2 (h^(3*2^(r-1)))

theorem marker_scale {h : ℕ} (hh : 2 ≤ h) (r : ℕ) : MarkerScale r h (markerCount r h) := by
  let c := 3*2^(r-1)
  have cp : 0 < c := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have h₂ : 2 ≤ h^c := by
    have e := Nat.pow_le_pow_right (show 0 < h by omega) (show 1 ≤ c from cp)
    rw [pow_one] at e
    exact hh.trans e
  have he : 0 < Nat.clog 2 (h^c) :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by rw [pow_zero]; omega)
  have pr := Nat.pow_lt_of_lt_clog (show Nat.clog 2 (h^c)-1 < Nat.clog 2 (h^c) by omega)
  refine ⟨Nat.le_pow_clog (by decide) _,?_⟩
  change 2^Nat.clog 2 (h^c) ≤ 2*h^c
  rw [← Nat.pow_sub_mul_pow 2 he,pow_one,Nat.mul_comm]
  exact Nat.mul_le_mul_left _ pr.le

private theorem square_le_exp {n : ℕ} (hn : 4 ≤ n) : n*n ≤ 2^n := by
  induction n,hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    nlinarith

/-- One elementary (intentionally loose) threshold for polynomial
versus exponential growth. -/
theorem powers_fit {n d : ℕ} (hn : 2^(2*d+4) ≤ n) : n^d ≤ 2^n := by
  let k := Nat.clog 2 n
  have e : n ≤ 2^k := Nat.le_pow_clog (by decide) _
  have kl : 2*d+4 ≤ k := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (hn.trans e)
  have hk := square_le_exp (show 4 ≤ k by omega)
  have kd : 2*(k*d) ≤ 2^k := by
    apply le_trans _ hk
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  have pk : 1 ≤ k := by omega
  rw [← Nat.pow_sub_mul_pow 2 pk,pow_one] at kd
  have lt : 2^(k-1) < n := Nat.pow_lt_of_lt_clog (by change k-1 < k; omega)
  calc
    _ ≤ (2^k)^d := Nat.pow_le_pow_left e _
    _ = 2^(k*d) := (pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

/-- Degree of a monomial that dominates `poly r h * h^2` for h ≥ 2. -/
def polyDeg (r : ℕ) : ℕ :=
  let k := 3*2^(r-1)+1
  (k*16+2)*r + (1+k*r) + 2

theorem poly_monomial {h : ℕ} (hh : 2 ≤ h) (r : ℕ) : poly r h * h^2 ≤ h^(polyDeg r) := by
  let c := 3*2^(r-1)
  let k := c+1
  have a : 2*h^c ≤ h^k := by
    rw [show k = c+1 from rfl,pow_succ']
    exact Nat.mul_le_mul_right _ hh
  have b : h+1 ≤ h^2 := by nlinarith
  have le := Nat.mul_le_mul_right (h^2)
    (Nat.mul_le_mul
      (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.pow_le_pow_left a 16) b) r)
      (Nat.mul_le_mul_left h (Nat.pow_le_pow_left a r)))
  apply le.trans_eq
  change _ = h^((k*16+2)*r+(1+k*r)+2)
  rw [pow_add h ((k*16+2)*r+(1+k*r)) 2,pow_add h ((k*16+2)*r) (1+k*r),
      pow_mul h (k*16+2) r,pow_add h (k*16) 2,
      pow_mul h k 16,pow_add h 1 (k*r),pow_one,pow_mul h k r]

theorem eventual_parameters (hr : 0 < r) :
    ∃ h₀, ∀ h ≥ h₀, 16*r ≤ h ∧ r*(r+2) ≤ h ∧
      MarkerScale r h (markerCount r h) ∧
      (∃ s, 2*(8*markerCount r h)+s = h) ∧ poly r h * h^2 ≤ (2^h)^r := by
  let c := 3*2^(r-1)
  let d := (c+1)*16
  refine ⟨max (max (16*r) (r*(r+2))) (max (2^(2*d+4)) (2^(2*polyDeg r+4))),?_⟩
  intro h hh
  simp only [max_le_iff] at hh
  obtain ⟨⟨a,b⟩,u,v⟩ := hh
  have h₂ : 2 ≤ h := by omega
  have scale := marker_scale h₂ r
  have hp : h^(polyDeg r) ≤ 2^h := powers_fit v
  have hw : h^d ≤ 2^h := powers_fit u
  have cap : 2^markerCount r h ≤ h^(c+1) :=
    scale.2.trans (by rw [pow_succ']; exact Nat.mul_le_mul_right _ h₂)
  have width : 2*(8*markerCount r h) ≤ h := by
    have hle := Nat.pow_le_pow_left cap 16
    rw [← pow_mul 2,← pow_mul h] at hle
    have low := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (hle.trans hw)
    omega
  refine ⟨a,b,scale,Nat.exists_eq_add_of_le width |>.imp (fun _ e => e.symm),?_⟩
  have high := Nat.pow_le_pow_right (Nat.pow_pos (a:=2) (n:=h) (by decide)) hr
  rw [pow_one] at high
  exact ((poly_monomial h₂ r).trans hp).trans high

/-! Join grids by doubling the last coefficient at each join. The
result is the full homogeneous recurrence, still without reference to
a coloring or to the implementation of a size gate. -/

def volume (r h : ℕ) := (2^h)^r

def halfWeight (r h : ℕ) := volume r h * (r*h) / 2

/-- Actual equations in one grid of width h on each of r axes.
The first and last coefficients are prescribed. -/
def GridRows (r h : ℕ) (u v : ℤ) : Prop :=
  let m := markerCount r h
  ∃ (s : ℕ) (S : Plan (8*m) s m r) (a : Point r Mask → ℚ),
    2*(8*m)+s = h ∧ 4*r ≤ 2^(m-2) ∧
    (volume r h - S.steps)*h^2 ≤ (r+2)*volume r h ∧
    Nat.card (Key (8*m) s m r) ≤ poly r h ∧
    (∀ Z, ∃ z : ℤ, a Z = z) ∧
    (∀ Z, Discarded (8*m) s m Z → a Z = 0) ∧
    (∀ X, S.words.head? = some X → a X = u) ∧
    (∀ X Y, Step S.words X Y → S.Row a X Y) ∧
    (∃ Y, S.words.getLast? = some Y ∧ a Y = v)

theorem scaled_row {S : Plan p s L r} {a : Point r Mask → ℚ} (ha : S.Solves a)
    (u : ℚ) {X Y} (e : Step S.words X Y) : S.Row (fun Z => a Z * u) X Y := by
  constructor
  · intro inside
    have h := (ha.next e).1 inside
    unfold ColorPerturb.Tight at *
    simp_rw [← mul_assoc]
    rw [← sum_mul,h,zero_mul]
  · intro join
    simp only [(ha.next e).2 join,mul_assoc]

theorem integer_values (hr : 0 < r) (large : 4*r ≤ 2^(L-2))
    {S : Plan p s L r} {a : Point r Mask → ℚ} (ha : S.Solves a)
    (Z : Point r Mask) : ∃ z : ℤ, a Z = z := by
  by_cases h : Z ∈ S.words
  · obtain ⟨u,v,spl⟩ := List.mem_iff_append.mp h
    exact (S.prefix_bounds hr large ha u Z v spl).1 Z (by simp)
  · have out : Discarded p s L Z := fun he => h ((S.words_mem _).mpr he)
    exact ⟨0,by rw [ha.off Z out,Int.cast_zero]⟩

theorem grid_growth (hr : 0 < r) {h : ℕ} (hh : 16*r ≤ h) (wide : r*(r+2) ≤ h)
    (scale : MarkerScale r h (markerCount r h)) (width : 2*(8*markerCount r h)+s = h)
    (fit : poly r h * h^2 ≤ (2^h)^r) (u : ℤ) :
    ∃ v : ℤ, GridRows r h u v ∧
      (2:ℚ)^halfWeight r h * |(u:ℚ)| ≤ 2^((2*r+2)*volume r h) * |(v:ℚ)| := by
  obtain ⟨S,Y,a,last,ha,_,⟨b,hb⟩,_,_,bound,loss,keys⟩ :=
    hardened_grid hr hh wide scale width fit
  have large := large_masks hr hh scale
  refine ⟨b*u,⟨s,S,fun Z => a Z * u,width,large,loss,keys,?_,?_,?_,?_,Y,last,?_⟩,?_⟩
  · intro Z
    obtain ⟨z,hz⟩ := integer_values hr large ha Z
    exact ⟨z*u,by simp only [hz,Int.cast_mul]⟩
  · intro Z ho
    simp only [ha.off _ ho,zero_mul]
  · intro X hx
    simp only [ha.first _ hx,one_mul]
  · exact fun _ _ => scaled_row ha _
  · simp only [hb,Int.cast_mul]
  · rw [Int.cast_mul,abs_mul,← hb,← mul_assoc]
    exact mul_le_mul_of_nonneg_right bound (abs_nonneg _)

/-- `Joined r hs u v` means that the widths are exactly `hs`, the
first entry is u, every grid satisfies its actual equations, every
between-grid join doubles the coefficient, and the last entry is v. -/
inductive Joined (r : ℕ) : List ℕ → ℤ → ℤ → Prop where
  | last {h u v} : GridRows r h u v → Joined r [h] u v
  | join {h tail u v w} :
      GridRows r h u v → Joined r tail (2*v) w → Joined r (h :: tail) u w

private theorem combine {a b c d : ℕ} {u v w : ℤ}
    (one : (2:ℚ)^a * |(u:ℚ)| ≤ 2^b * |(v:ℚ)|)
    (two : (2:ℚ)^c * |((2*v:ℤ):ℚ)| ≤ 2^d * |(w:ℚ)|) :
    (2:ℚ)^(a+c) * |(u:ℚ)| ≤ 2^(b+d) * |(w:ℚ)| := by
  have increase : |(v:ℚ)| ≤ |((2*v:ℤ):ℚ)| := by
    rw [Int.cast_mul,Int.cast_ofNat,abs_mul,abs_of_pos (by norm_num : (0:ℚ)<2)]
    linarith [abs_nonneg (v:ℚ)]
  rw [pow_add,pow_add,mul_comm (2^a:ℚ),mul_assoc,mul_assoc]
  calc
    _ ≤ 2^c * (2^b * |(v:ℚ)|) :=
      mul_le_mul_of_nonneg_left one (pow_pos (by norm_num) _).le
    _ = 2^b * (2^c * |(v:ℚ)|) := mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left increase (pow_pos (by norm_num) _).le).trans two)
      (pow_pos (by norm_num) _).le

/-- For every fixed positive number of axes, the coefficient system
exists for every nonempty list of sufficiently wide grids. Starting
from one it has an integer, nonzero last coefficient. The bound is
the growth estimate in power form, with explicit loss `(2r+2)∑ M`. -/
theorem joined_grids (hr : 0 < r) :
    ∃ h₀, ∀ hs : List ℕ, hs ≠ [] → (∀ h ∈ hs, h₀ ≤ h) →
      ∃ aN : ℤ, Joined r hs 1 aN ∧ aN ≠ 0 ∧
        (2:ℚ)^(hs.map (halfWeight r)).sum ≤
          2^((2*r+2)*(hs.map (volume r)).sum) * |(aN:ℚ)| := by
  obtain ⟨h₀,hp⟩ := eventual_parameters hr
  refine ⟨h₀,fun hs hn widths => ?_⟩
  have run (ds : List ℕ) (ne : ds ≠ []) (large : ∀ h ∈ ds, h₀ ≤ h) (u : ℤ) :
      ∃ v : ℤ, Joined r ds u v ∧
        (2:ℚ)^(ds.map (halfWeight r)).sum * |(u:ℚ)| ≤
          2^((2*r+2)*(ds.map (volume r)).sum) * |(v:ℚ)| := by
    induction ds generalizing u with
    | nil => contradiction
    | cons d t ih =>
      obtain ⟨hh,wide,scale,⟨s,width⟩,fit⟩ := hp d (large d (by simp))
      obtain ⟨v,hv,one⟩ := grid_growth hr hh wide scale width fit u
      by_cases ht : t = []
      · subst t
        exact ⟨v,.last hv,by simpa⟩
      obtain ⟨w,hw,two⟩ := ih ht (fun h h' => large h (List.mem_cons_of_mem _ h')) (2*v)
      refine ⟨w,.join hv hw,?_⟩
      rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,Nat.mul_add]
      exact combine one two
  obtain ⟨aN,h,b⟩ := run hs hn widths 1
  rw [Int.cast_one,abs_one,mul_one] at b
  refine ⟨aN,h,?_,b⟩
  intro hzero
  rw [hzero,Int.cast_zero,abs_zero,mul_zero] at b
  exact (not_le_of_gt (pow_pos (by norm_num) _)) b

namespace Plan

open Theory.ColorPerturb

variable (S : Plan p s L r)

/-- Each factor checks the positive side of the actual perturbed sign. -/
def passes (z : Point r Mask) : Box r Mask :=
  fun i P Q => test P Q (z i) = 1

/-- One product partition works simultaneously for every cell.
The inner cardinal is the lookup-table entry on one axis. -/
theorem pass_count (g : Key p s L r) :
    ∃ (I : Type) (f : Fintype I) (R : I → Box r Mask),
      @Fintype.card I f + 1 = 2^(r+1) ∧ Tiles (S.path g) R ∧
      ∀ z : Point r Mask,
        Nat.card (Hits (S.path g) (passes z)) =
          ∑ k : I, ∏ i, Nat.card (LocalHits R (passes z) k i) ∧
        ∀ k i, Nat.card (LocalHits R (passes z) k i) ≤ 2^(2*p+s) := by
  obtain ⟨I,f,R,c,t,b⟩ := S.tiles g
  exact ⟨I,f,R,c,t,fun z => ⟨t.count _,b _⟩⟩

theorem full_support (hl : 0 < L) {Z : Point r Mask} (h : Z ∈ S.words) :
    ColorPerturb.support Z = univ := by
  obtain ⟨_,hg⟩ := (S.words_mem Z).mp h
  ext i
  have hn : Z i ≠ ∅ := (card_pos.mp (hl.trans_le (hg.bounds i).2)).ne_empty
  simp [ColorPerturb.support,hn]

theorem rescale {a : Point r Mask → ℚ} (ha : S.Solves a) (z : ℚ) :
    S.Solves (fun X => a X * z) z := by
  refine ⟨fun Z ho => ?_,fun X first => ?_,fun e => scaled_row ha z e⟩
  · rw [ha.off Z ho,zero_mul]
  · rw [ha.first X first,one_mul]

/-- Sufficient hypotheses on an actual color assignment in one grid.
Vanishing is required only on nonconstant discarded masks inside the
ambient cube. The count of each tight rectangle and all joins are
expressed directly, with no order or growth assumptions on the moments. -/
theorem moments {α : Type} {B : Finset α} {u : α → Point r Mask}
    (hr : 0 < r) (hl : 0 < L) {a : Point r Mask → ℚ} (ha : S.Solves a)
    (off : ∀ Z ∈ cube r (2*p+s), (ColorPerturb.support Z).Nonempty →
      Discarded p s L Z → coordinate B u Z = 0)
    (tight : ∀ X Y, S.Inside X Y → (2:ℚ)^r * (rectangle B u X Y).card = B.card)
    (join : ∀ X Y, Step S.words X Y → ¬ S.Inside X Y →
      coordinate B u Y = 2 * coordinate B u X)
    {A : Point r Mask} (head : S.words.head? = some A) :
    ∀ Z ∈ S.words, coordinate B u Z = a Z * coordinate B u A := by
  let c (Z) := if Z ∈ S.words then coordinate B u Z else 0
  have kept {Z} (h : Z ∈ S.words) : c Z = coordinate B u Z := ite_eq_left h
  have hc : S.Solves c (coordinate B u A) := by
    refine ⟨fun Z ho => ?_,fun X hx => ?_,?_⟩
    · exact ite_eq_right (fun h => ho ((S.words_mem Z).mp h))
    · rw [Option.some.inj (hx.symm.trans head)]
      exact kept (List.mem_of_mem_head? head)
    intro X Y e
    constructor
    · intro inside
      have bx := S.inside_boxes inside
      have sub (i : Fin r) {M : Mask} (hm : M ∈ terms (X i) (Y i)) :
          M ⊆ range (2*p+s) := by
        rcases term_subset hm with h|h
        · exact h.trans (in_cube.mp (S.words_subset (List.mem_toFinset.mpr e.left)) i)
        · exact h.trans (in_cube.mp (S.words_subset (List.mem_toFinset.mpr e.right)) i)
      have lower : LowerZero B u X Y := by
        intro Z hz hn nfull
        refine off Z (in_cube.mpr fun i => ?_) hn (fun ho =>
          nfull (S.full_support hl ((S.words_mem _).mpr ho)))
        rcases hz i with he|ht
        · rw [he]
          exact empty_subset _
        · exact sub i ht
      have h := tight_of_rectangle hr bx lower (tight X Y inside)
      unfold Tight at h ⊢
      rw [← h]
      apply sum_congr rfl
      intro Z hz
      by_cases keep : Z ∈ S.words
      · rw [kept keep]
      have out : Discarded p s L Z := fun ho => keep ((S.words_mem _).mpr ho)
      have zin : Z ∈ cube r (2*p+s) :=
        in_cube.mpr (fun i => sub i (Fintype.mem_piFinset.mp hz i))
      let i : Fin r := ⟨0,hr⟩
      have non : (ColorPerturb.support Z).Nonempty :=
        ⟨i,mem_filter.mpr ⟨mem_univ i,(bx.full hz i).ne_empty⟩⟩
      rw [off Z zin non out]
      simp [c,keep]
    · intro no
      rw [kept e.left,kept e.right,join X Y e no]
  have h := S.solution_eq hc (S.rescale ha (coordinate B u A))
  exact fun Z hz => (kept hz).symm.trans (congrFun h Z)

end Plan

end Theory.ColorFamilies
end
