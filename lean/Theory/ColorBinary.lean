module
public import Theory.ColorLogic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Binary arithmetic in the subset dictionary

A wire is the subset on which one Boolean function is true. Its target
interpretation is a subset of a palette B. The dictionary is chosen on
the source alone. One certificate works on every target palette and
for every target interpretation of all the input wires. The gates
use only the logical conditions on the dictionary, so a single good
color can be read as a palette of size one.

The low b bits suffice throughout. Overflow at the high end is
irrelevant because no operation can move it into those b bits.
Each ripple adder costs at most 399 b. A multiplication uses one
conditional copy and one adder at each decreasing width, at cost
at most 416 b². These bounds count both names and disjoint unions.
-/

@[expose] public section
namespace Theory.ColorBinary

open Finset ColorData

variable {α : Type} [DecidableEq α] [Fintype α] {b : ℕ}
variable {B : Finset ℕ} {f : Finset α → Finset ℕ} {D : Book α}
variable {X Y : α → ℕ} {x y : ℕ → ℕ}

/-! ## Scalar identities -/

def parity (a b : Bool) := (a || b) && !(a && b)
def low (a b c : Bool) := parity (parity a b) c
def carry (a b c : Bool) := (a && b) || (parity a b && c)

theorem full_add (x y : ℕ) (c : Bool) :
    (x+y+c.toNat).testBit 0 = low (x.testBit 0) (y.testBit 0) c ∧
    (x+y+c.toNat)/2 = x/2 + y/2 + (carry (x.testBit 0) (y.testBit 0) c).toNat := by
  simp only [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
    rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;>
    cases c <;> simp [hx,hy,low,parity,carry] <;> omega

def select (p : Bool) (n : ℕ) := if p then n else 0

theorem select_bit (p : Bool) (n j : ℕ) :
    (select p n).testBit j = (p && n.testBit j) := by
  cases p <;> simp [select]

theorem product_step (x y : ℕ) :
    x*y = select (y.testBit 0) x + 2 * (x*(y/2)) := by
  have h := congrArg (x * ·) (Nat.mod_add_div y 2)
  rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;>
    simp only [hy] at h <;> simp [select,Nat.testBit_zero,hy] <;> linarith only [h]

/-! ## Interpretation of individual wires and words -/

def wire (a : α → Bool) := univ.filter fun i => a i = true

def Agrees (B : Finset ℕ) (f : Finset α → Finset ℕ)
    (a : α → Bool) (u : ℕ → Bool) : Prop :=
  f (wire a) = B.filter fun i => u i = true

def digit {γ : Type} (X : γ → ℕ) (j : ℕ) : γ → Bool := fun i => (X i).testBit j

theorem digit_eq {γ : Type} (X : γ → ℕ) (j : ℕ) :
    digit X j = fun i => (X i).testBit j := rfl

def ReadsBits (b : ℕ) (B : Finset ℕ) (f : Finset α → Finset ℕ)
    (X : α → ℕ) (x : ℕ → ℕ) : Prop :=
  ∀ j < b, Agrees B f (digit X j) (digit x j)

def NamedBits (b : ℕ) (D : Book α) (X : α → ℕ) : Prop :=
  ∀ j < b, wire (digit X j) ∈ D.names

theorem Agrees.constant (read : Logical D B f) (a : Bool) :
    Agrees B f (fun _ => a) (fun _ => a) := by
  cases a <;> simp [Agrees,wire,read.zero,read.full]

theorem ReadsBits.constant (read : Logical D B f) (b n : ℕ) :
    ReadsBits b B f (fun _ => n) (fun _ => n) :=
  fun j _ => Agrees.constant read (n.testBit j)

omit [DecidableEq α] in
theorem ReadsBits.zero (X : α → ℕ) (x : ℕ → ℕ) : ReadsBits 0 B f X x :=
  fun _ h => False.elim (Nat.not_lt_zero _ h)

omit [DecidableEq α] in
theorem ReadsBits.mono {k : ℕ} (h : ReadsBits b B f X x) (hk : k ≤ b) :
    ReadsBits k B f X x :=
  fun j hj => h j (hj.trans_le hk)

omit [DecidableEq α] in
theorem ReadsBits.tail (h : ReadsBits (b+1) B f X x) :
    ReadsBits b B f (fun i => X i / 2) (fun i => x i / 2) := by
  intro j hj
  simpa only [digit_eq,Nat.testBit_add_one] using h (j+1) (Nat.succ_lt_succ hj)

theorem ReadsBits.double (read : Logical D B f) (h : ReadsBits b B f X x) :
    ReadsBits (b+1) B f (fun i => 2*X i) (fun i => 2*x i) := by
  intro j hj
  cases j with
  | zero =>
    simpa [digit_eq,Nat.testBit_zero] using Agrees.constant read false
  | succ j =>
    simpa only [digit_eq,Nat.testBit_add_one,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      using h j (Nat.lt_of_succ_lt_succ hj)

omit [DecidableEq α] in
theorem ReadsBits.congr (h : ReadsBits b B f X x)
    (source : ∀ i, X i = Y i) (target : ∀ i ∈ B, x i = y i) :
    ReadsBits b B f Y y := by
  intro j hj
  have q := h j hj
  have e : X = Y := funext source
  subst Y
  unfold Agrees at q ⊢
  rw [q]
  exact filter_congr (fun i hi => by simp only [digit,target i hi])

/-! ## Fixed-size Boolean gates -/

theorem and_gate (A C : α → Bool) :
    LogicCert 17 (fun _ B f => ∀ a c, Agrees B f A a → Agrees B f C c →
      Agrees B f (fun i => A i && C i) (fun i => a i && c i)) := by
  apply (LogicCert.inter (wire A) (wire C)).imp
  intro D B f _ h a c ha hc
  have e : wire (fun i => A i && C i) = wire A ∩ wire C := by
    ext i
    simp [wire]
  unfold Agrees at *
  rw [e,h.2.2.2,ha,hc]
  ext i
  simp only [mem_inter,mem_filter,Bool.and_eq_true]
  grind

theorem not_gate (A : α → Bool) :
    LogicCert 13 (fun _ B f => ∀ a, Agrees B f A a →
      Agrees B f (fun i => !(A i)) (fun i => !(a i))) := by
  apply (LogicCert.neg (wire A)).imp
  intro D B f _ h a ha
  have e : wire (fun i => !(A i)) = univ \ wire A := by
    ext i
    simp [wire]
  unfold Agrees at *
  rw [e,h.2.2,ha]
  ext i
  simp only [mem_sdiff,mem_filter]
  grind

theorem or_gate (A C : α → Bool) :
    LogicCert 56 (fun _ B f => ∀ a c, Agrees B f A a → Agrees B f C c →
      Agrees B f (fun i => A i || C i) (fun i => a i || c i)) := by
  let A' := fun i => !(A i)
  let C' := fun i => !(C i)
  apply (((not_gate A).and (not_gate C)).and
    ((and_gate A' C').and (not_gate (fun i => A' i && C' i)))).imp
  intro D B f _ h a c ha hc
  obtain ⟨⟨hA,hC⟩,hAC,hn⟩ := h
  have he := hn _ (hAC _ _ (hA a ha) (hC c hc))
  simpa only [A',C',Bool.not_and,Bool.not_not] using he

theorem parity_gate (A C : α → Bool) :
    LogicCert 103 (fun _ B f => ∀ a c, Agrees B f A a → Agrees B f C c →
      Agrees B f (fun i => parity (A i) (C i)) (fun i => parity (a i) (c i))) := by
  apply (((or_gate A C).and (and_gate A C)).and
    ((not_gate (fun i => A i && C i)).and
      (and_gate (fun i => A i || C i) (fun i => !(A i && C i))))).imp
  intro D B f _ h a c ha hc
  obtain ⟨⟨ho,hi⟩,hn,hg⟩ := h
  exact hg _ _ (ho a c ha hc) (hn _ (hi a c ha hc))

theorem low_gate (A C E : α → Bool) :
    LogicCert 206 (fun _ B f => ∀ a c e,
      Agrees B f A a → Agrees B f C c → Agrees B f E e →
      Agrees B f (fun i => low (A i) (C i) (E i)) (fun i => low (a i) (c i) (e i))) := by
  apply ((parity_gate A C).and (parity_gate (fun i => parity (A i) (C i)) E)).imp
  intro D B f _ h a c e ha hc he
  exact h.2 _ e (h.1 a c ha hc) he

theorem carry_gate (A C E : α → Bool) :
    LogicCert 193 (fun _ B f => ∀ a c e,
      Agrees B f A a → Agrees B f C c → Agrees B f E e →
      Agrees B f (fun i => carry (A i) (C i) (E i))
        (fun i => carry (a i) (c i) (e i))) := by
  let T := fun i => parity (A i) (C i)
  apply (((and_gate A C).and (parity_gate A C)).and
    ((and_gate T E).and (or_gate (fun i => A i && C i) (fun i => T i && E i)))).imp
  intro D B f _ h a c e ha hc he
  obtain ⟨⟨hi,hp⟩,ht,ho⟩ := h
  exact ho _ _ (hi a c ha hc) (ht _ e (hp a c ha hc) he)

/-! ## Ripple addition and shifted multiplication -/

private theorem head_add (x y : ℕ) (c : Bool) :
    (x+y+c.toNat).testBit 0 = low (x.testBit 0) (y.testBit 0) c :=
  (full_add x y c).1

private theorem tail_add (x y : ℕ) (c : Bool) :
    (x+y+c.toNat)/2 = x/2 + y/2 + (carry (x.testBit 0) (y.testBit 0) c).toNat :=
  (full_add x y c).2

/-- One parity gate supplies the low bit and one majority gate supplies
the carry into the shorter addition. No high-bit assumptions are used. -/
theorem add_carry (b : ℕ) (X Y : α → ℕ) (C : α → Bool) :
    LogicCert (399*b) (fun _ B f => ∀ x y c, ReadsBits b B f X x → ReadsBits b B f Y y →
      Agrees B f C c → ReadsBits b B f (fun i => X i + Y i + (C i).toNat)
        (fun i => x i + y i + (c i).toNat)) := by
  induction b generalizing X Y C with
  | zero =>
    rw [mul_zero]
    exact LogicCert.free fun _ _ _ _ _ _ _ _ _ _ => ReadsBits.zero _ _
  | succ b ih =>
    let A := digit X 0
    let T := digit Y 0
    let K := fun i => carry (A i) (T i) (C i)
    let full := (low_gate A T C).and (carry_gate A T C)
    have smaller := ih (fun i => X i/2) (fun i => Y i/2) K
    apply ((full.and smaller).mono (show 206+193+399*b ≤ 399*(b+1) by omega)).imp
    intro D B f _ data x y c hx hy hc j hj
    obtain ⟨⟨lo,hi⟩,rest⟩ := data
    have ax := hx 0 (by omega)
    have ay := hy 0 (by omega)
    cases j with
    | zero =>
      simpa only [digit_eq,head_add,A,T] using lo _ _ _ ax ay hc
    | succ j =>
      have e := rest _ _ _ hx.tail hy.tail (hi _ _ _ ax ay hc) j (Nat.lt_of_succ_lt_succ hj)
      simpa only [digit_eq,Nat.testBit_add_one,tail_add,K,A,T] using e

theorem add (b : ℕ) (X Y : α → ℕ) :
    LogicCert (399*b) (fun _ B f => ∀ x y, ReadsBits b B f X x → ReadsBits b B f Y y →
      ReadsBits b B f (fun i => X i+Y i) (fun i => x i+y i)) := by
  apply (add_carry b X Y (fun _ => false)).imp
  intro D B f read h x y hx hy
  simpa using h _ _ _ hx hy (Agrees.constant read false)

theorem select_word (b : ℕ) (A : α → Bool) (X : α → ℕ) :
    LogicCert (17*b) (fun _ B f => ∀ a x, Agrees B f A a → ReadsBits b B f X x →
      ReadsBits b B f (fun i => select (A i) (X i)) (fun i => select (a i) (x i))) := by
  have gates := LogicCert.all (range b)
    (p := fun j _ B f => ∀ a c, Agrees B f A a → Agrees B f (digit X j) c →
      Agrees B f (fun i => A i && digit X j i) (fun i => a i && c i))
    (fun j _ => and_gate A (digit X j))
  rw [card_range,mul_comm b] at gates
  apply gates.imp
  intro D B f _ h a x ha hx j hj
  simpa only [digit_eq,select_bit] using h j (mem_range.mpr hj) _ _ ha (hx j hj)

/-- Shift the shorter product one bit left and add a copy of X selected
by the lowest bit of Y. Only b-1 bits are needed before the shift. -/
theorem mul (b : ℕ) (X Y : α → ℕ) :
    LogicCert (416*b^2) (fun _ B f => ∀ x y, ReadsBits b B f X x → ReadsBits b B f Y y →
      ReadsBits b B f (fun i => X i*Y i) (fun i => x i*y i)) := by
  induction b generalizing X Y with
  | zero =>
    rw [zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact LogicCert.free fun _ _ _ _ _ _ _ _ => ReadsBits.zero _ _
  | succ b ih =>
    let C := fun i => select (digit Y 0 i) (X i)
    let V := fun i => Y i/2
    let T := fun i => 2 * (X i * V i)
    have first := select_word (b+1) (digit Y 0) X
    have next := ih X V
    have budget : 17*(b+1)+416*b^2+399*(b+1) ≤ 416*(b+1)^2 := by nlinarith
    apply (((first.and next).and (add (b+1) C T)).mono budget).imp
    intro D B f read data x y hx hy
    obtain ⟨⟨sel,smaller⟩,plus⟩ := data
    have c := sel _ _ (hy 0 (by omega)) hx
    have t := ReadsBits.double read (smaller _ _ (hx.mono (Nat.le_succ _)) hy.tail)
    exact (plus _ _ c t).congr (fun i => (product_step (X i) (Y i)).symm)
      (fun i _ => (product_step (x i) (y i)).symm)

/-! ## Sums of products -/

theorem name_bits (b : ℕ) (X : α → ℕ) :
    LogicCert (4*b) (fun D _ _ => NamedBits b D X) := by
  have h := LogicCert.all (range b)
    (p := fun j D _ _ => wire (digit X j) ∈ D.names)
    (fun j _ => LogicCert.name _)
  rw [card_range,mul_comm b] at h
  exact h.imp fun _ _ _ _ e j hj => e j (mem_range.mpr hj)

variable {ι κ : Type}

theorem sum_words (b : ℕ) (s : Finset ι) (X : ι → α → ℕ) :
    LogicCert (s.card*(399*b)) (fun _ B f => ∀ x : ι → ℕ → ℕ,
      (∀ i ∈ s, ReadsBits b B f (X i) (x i)) →
      ReadsBits b B f (fun a => ∑ i ∈ s, X i a) (fun a => ∑ i ∈ s, x i a)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [card_empty,zero_mul]
    apply LogicCert.free
    intro D B f read x _
    simpa using ReadsBits.constant read b 0
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi,add_mul,one_mul]
    apply (ih.and (add b (X i) (fun a => ∑ j ∈ s, X j a))).imp
    intro D B f _ h x bits
    have old := h.1 x (fun j hj => bits j (mem_insert_of_mem hj))
    simpa only [sum_insert hi] using h.2 _ _ (bits i (mem_insert_self _ _)) old

theorem prod_words (b : ℕ) (s : Finset ι) (X : ι → α → ℕ) :
    LogicCert (s.card*(416*b^2)) (fun _ B f => ∀ x : ι → ℕ → ℕ,
      (∀ i ∈ s, ReadsBits b B f (X i) (x i)) →
      ReadsBits b B f (fun a => ∏ i ∈ s, X i a) (fun a => ∏ i ∈ s, x i a)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [card_empty,zero_mul]
    apply LogicCert.free
    intro D B f read x _
    simpa using ReadsBits.constant read b 1
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi,add_mul,one_mul]
    apply (ih.and (mul b (X i) (fun a => ∏ j ∈ s, X j a))).imp
    intro D B f _ h x bits
    have old := h.1 x (fun j hj => bits j (mem_insert_of_mem hj))
    simpa only [prod_insert hi] using h.2 _ _ (bits i (mem_insert_self _ _)) old

/-- Sums of products of arbitrary arity, evaluated on all colors at once. -/
theorem sum_products [Fintype ι] [Fintype κ] (b : ℕ) (X : ι → κ → α → ℕ) :
    LogicCert (Fintype.card ι * (Fintype.card κ * (416*b^2) + 399*b))
      (fun _ B f => ∀ x : ι → κ → ℕ → ℕ,
        (∀ i j, ReadsBits b B f (X i j) (x i j)) →
        ReadsBits b B f (fun a => ∑ i, ∏ j, X i j a) (fun a => ∑ i, ∏ j, x i j a)) := by
  have hs := LogicCert.all univ
    (p := fun i _ B f => ∀ y : κ → ℕ → ℕ,
      (∀ j ∈ univ, ReadsBits b B f (X i j) (y j)) →
      ReadsBits b B f (fun a => ∏ j, X i j a) (fun a => ∏ j, y j a))
    (fun i _ => prod_words b univ (X i))
  have ht := sum_words b univ (fun i a => ∏ j, X i j a)
  rw [card_univ,card_univ] at hs
  rw [card_univ] at ht
  rw [mul_add]
  apply (hs.and ht).imp
  intro D B f _ h x bits
  exact h.2 (fun i a => ∏ j, x i j a) fun i hi =>
    h.1 i hi (x i) (fun j _ => bits i j)

/-- A list sum keeps repeated entries. A set sum could lose test
multiplicities when different groups induce the same subsets. -/
theorem list_sum (b : ℕ) (s : List ι) (X : ι → α → ℕ) :
    LogicCert (s.length*(399*b)) (fun _ B f => ∀ x : ι → ℕ → ℕ,
      (∀ i ∈ s, ReadsBits b B f (X i) (x i)) →
      ReadsBits b B f (fun a => (s.map fun i => X i a).sum)
        (fun a => (s.map fun i => x i a).sum)) := by
  induction s with
  | nil =>
    rw [List.length_nil,zero_mul]
    apply LogicCert.free
    intro D B f read x _
    simpa using ReadsBits.constant read b 0
  | cons i s ih =>
    rw [List.length_cons,add_mul,one_mul]
    apply (ih.and (add b (X i) (fun a => (s.map fun j => X j a).sum))).imp
    intro D B f _ h x bits
    have old := h.1 x (fun j hj => bits j (List.mem_cons_of_mem i hj))
    simpa only [List.map_cons,List.sum_cons] using h.2 _ _ (bits i (by simp)) old

theorem list_all (s : List ι) (cost : ι → ℕ) (P : ι → Goal α)
    (each : ∀ i ∈ s, LogicCert (cost i) (P i)) :
    LogicCert (s.map cost).sum (fun D B f => ∀ i ∈ s, P i D B f) := by
  induction s with
  | nil => exact LogicCert.free (by simp)
  | cons i s ih =>
    rw [List.map_cons,List.sum_cons]
    apply ((each i (by simp)).and (ih fun j hj => each j (List.mem_cons_of_mem i hj))).imp
    intro D B f _ h j hj
    rcases List.mem_cons.mp hj with rfl | mem
    · exact h.1
    · exact h.2 j mem

end Theory.ColorBinary
end
