module
public import Theory.ColorGraph
public import Theory.ColorLP
public import Theory.ColorRepair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section
namespace Theory.ColorValue

open Finset Theory.GraphEdge Theory.ColorData Theory.ColorGraph
open Theory.ColorLP Theory.ColorDeterminant

/-!
# From a decoded period to both graph optima

Only the interface `Built` and its triangle lower bound are used from
the graph implementation. The palette cardinality is the period q.
The tracked signal is a singleton at multiplicity q.

All graph values are statements about the real covering LP. The
multiplicities refer to actual integral multicolorings. The reduced
denominator and the least attaining multiplicity of the new graph
are bounded separately.
-/

variable {V : Type} {G : V → V → Prop} {u v : V}
variable {a b k t q : ℕ} {F : V → Finset ℕ}

/-- A one-fold coloring is an ordinary coloring. Both existence and
minimality are part of this predicate. -/
def Chromatic (G : V → V → Prop) (k : ℕ) : Prop :=
  (∃ F, Colouring G k 1 F) ∧ ∀ {n F}, Colouring G n 1 F → k ≤ n

/-- All optimal multicolorings of the old graph have this overlap. -/
def Overlap (G : V → V → Prop) (u v : V) (q : ℕ) : Prop :=
  ∀ {t F}, Colouring G (3*t) t F → (F u ∩ F v).card * q = t

/-- Including multiplicity zero here makes the divisibility equivalence
unconditional. The old and new least multiplicities below are positive. -/
def Spectrum (G : V → V → Prop) (q : ℕ) : Prop :=
  ∀ t, (∃ F, Colouring G (3*t) t F) ↔ q ∣ t

theorem restrict (h : Colouring (AddEdge G u v) k t F) : Colouring G k t F :=
  ⟨h.1,h.2.1,fun i j e => h.2.2 i j (.inl e)⟩

theorem Overlap.exact (o : Overlap G u v q) (hq : 0 < q)
    (h : Colouring G (3*t) t F) : (F u ∩ F v).card = t / q :=
  (Nat.div_eq_of_eq_mul_left hq (o h).symm).symm

theorem Overlap.spectrum (o : Overlap G u v q) (paint : Colouring G (3*q) q F) :
    Spectrum G q := by
  intro t
  constructor
  · rintro ⟨f,h⟩
    exact ⟨_,(o h).symm.trans (Nat.mul_comm _ _)⟩
  · rintro ⟨m,rfl⟩
    simpa only [Nat.mul_assoc] using ColorRepair.repeat_coloring paint m

theorem Overlap.strict (o : Overlap G u v q) (ht : 0 < t)
    (h : Colouring (AddEdge G u v) k t F) : 3*t < k := by
  by_contra! le
  have e := o (relax h le)
  have d := h.2.2 u v (.inr (.inl ⟨rfl,rfl⟩))
  rw [disjoint_iff_inter_eq_empty.mp d,card_empty,zero_mul] at e
  exact ht.ne e

theorem Spectrum.four (sp : Spectrum G q) (hq : 1 < q)
    (lower : ∀ {k t F}, Colouring G k t F → 3*t ≤ k)
    (paint : ∃ F, Colouring (AddEdge G u v) 4 1 F) :
    Chromatic G 4 ∧ Chromatic (AddEdge G u v) 4 := by
  have forced {n f} (h : Colouring G n 1 f) : 4 ≤ n := by
    have le := lower h
    by_contra! gt
    rw [show n = 3*1 by omega] at h
    exact hq.ne' (Nat.dvd_one.mp ((sp 1).mp ⟨f,h⟩))
  obtain ⟨f,hf⟩ := paint
  exact ⟨⟨⟨f,restrict hf⟩,fun h => forced h⟩,
    ⟨f,hf⟩,fun h => forced (restrict h)⟩

theorem Spectrum.least (sp : Spectrum G q) (hq : 0 < q) :
    IsLeast (Multiplicities G 3 1) q := by
  obtain ⟨f,hf⟩ := (sp q).mpr (dvd_refl _)
  refine ⟨⟨hq,3*q,f,hf,(one_mul _).symm⟩,?_⟩
  rintro t ⟨ht,k,F,hF,e⟩
  rw [one_mul] at e
  rw [← e] at hF
  exact Nat.le_of_dvd ht ((sp t).mp ⟨F,hF⟩)

/-! Reduction of an attained value preserves optimality. -/

theorem divide_optimal (h : Optimal G a b) :
    Optimal G (a / a.gcd b) (b / a.gcd b) := by
  have pos := Nat.gcd_pos_of_pos_right a h.1
  have ha := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hb := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have nonzero : 0 < b / a.gcd b := Nat.div_pos (Nat.le_of_dvd h.1 (Nat.gcd_dvd_right _ _)) pos
  refine ⟨nonzero,?_,?_⟩
  · intro k t F ht hF
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [← mul_assoc,← mul_assoc,ha,hb]
    exact h.2.1 ht hF
  · obtain ⟨k,t,F,ht,hF,e⟩ := h.2.2
    refine ⟨k,t,F,ht,hF,Nat.mul_left_cancel pos ?_⟩
    rw [← mul_assoc,← mul_assoc,ha,hb,e]

theorem strict_optimal (o : Overlap G u v q) (h : Optimal (AddEdge G u v) a b) :
    3*b < a := by
  obtain ⟨k,t,F,ht,hF,e⟩ := h.2.2
  apply Nat.lt_of_mul_lt_mul_right (a := t)
  rw [e,mul_comm 3 b,mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left (o.strict ht hF) h.1

/-- In integer form the excess numerator a−3b is positive and can
consume at most b/(2q−1). This holds for an unreduced ratio as well. -/
theorem integer_gap (hq : 1 < q) (low : 3*b < a)
    (high : a*(2*q-1) ≤ b*(6*q-2)) :
    (a-3*b)*(2*q-1) ≤ b ∧ 2*q-1 ≤ b := by
  have h : (a-3*b)*(2*q-1) ≤ b := by
    rw [show a = 3*b+(a-3*b) by omega,add_mul,show 6*q-2 = 3*(2*q-1)+1 by omega,
      mul_add,mul_one,show 3*b*(2*q-1) = b*(3*(2*q-1)) by ac_rfl] at high
    exact Nat.le_of_add_le_add_left high
  exact ⟨h,(Nat.le_mul_of_pos_left _ (by omega : 0 < a-3*b)).trans h⟩

/-- Translate the integer comparisons to the real LP cost. -/
theorem real_gap (hq : 1 < q) (hb : 0 < b) (low : 3*b < a)
    (high : a*(2*q-1) ≤ b*(6*q-2)) :
    3 < (a:ℝ)/b ∧ (a:ℝ)/b ≤ 3+1/(2*q-1:ℝ) ∧ (a:ℝ)/b ≤ 3+1/q := by
  have hb' : 0 < (b:ℝ) := Nat.cast_pos.mpr hb
  have hq' : 0 < (q:ℝ) := Nat.cast_pos.mpr (by omega)
  have le : (q:ℝ) ≤ 2*q-1 := by
    have h : (1:ℝ) < q := by exact_mod_cast hq
    linarith
  have hd := hq'.trans_le le
  have goal : (a:ℝ)/b ≤ 3+1/(2*q-1:ℝ) := by
    rw [div_le_iff₀ hb']
    apply (mul_le_mul_iff_of_pos_right hd).mp
    rw [show 6*q-2 = 3*(2*q-1)+1 by omega] at high
    have h : (a:ℝ)*((2*q-1:ℕ):ℝ) ≤ b*(3*((2*q-1:ℕ):ℝ)+1) := by exact_mod_cast high
    rw [Nat.cast_sub (by omega : 1 ≤ 2*q),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at h
    rw [mul_comm _ (b:ℝ),mul_assoc (b:ℝ),add_mul,div_mul_cancel₀ _ hd.ne']
    exact h
  exact ⟨(lt_div_iff₀ hb').mpr (by exact_mod_cast low),goal,
    goal.trans (add_le_add_right (one_div_le_one_div_of_le hq' le) _)⟩

variable [Fintype V]

theorem reduced_minimum (loopless : ∀ x, ¬ G x x) :
    ∃ a b, Nat.Coprime a b ∧ Minimum G a b := by
  obtain ⟨k,t,h⟩ := exists_minimum loopless
  exact ⟨_,_,Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right k h.1),
    minimum_iff_optimal.mpr (divide_optimal (minimum_iff_optimal.mp h))⟩

theorem old_minimum (hq : 0 < q)
    (lower : ∀ {k t F}, Colouring G k t F → 3*t ≤ k)
    (paint : Colouring G (3*q) q F) : Minimum G 3 1 := by
  apply minimum_iff_optimal.mpr
  refine ⟨by decide,?_,3*q,q,F,hq,paint,(one_mul _).symm⟩
  intro k t f _ hf
  rw [one_mul]
  exact lower hf

/-- All bounds for the new LP at a reduced optimum. The least attaining
multiplicity can be larger than the denominator. -/
structure Inserted (G : V → V → Prop) (q a b : ℕ) : Prop where
  reduced : Nat.Coprime a b
  value : Minimum G a b
  strict : 3*b < a
  comparison : a*(2*q-1) ≤ b*(6*q-2)
  numerator : (a-3*b)*(2*q-1) ≤ b
  denominator : 2*q-1 ≤ b
  gap : 3 < (a:ℝ)/b ∧ (a:ℝ)/b ≤ 3+1/(2*q-1:ℝ)
  upper : (a:ℝ)/b ≤ 3+1/q
  bound : Bound (Fintype.card V) b
  least : ∃ m, IsLeast (Multiplicities G a b) m ∧ b ∣ m ∧ Bound (Fintype.card V) m

theorem inserted_of_repair (hq : 1 < q) (o : Overlap G u v q)
    (paint : ∃ F, Colouring (AddEdge G u v) (6*q-2) (2*q-1) F)
    (coprime : Nat.Coprime a b) (value : Minimum (AddEdge G u v) a b) :
    Inserted (AddEdge G u v) q a b := by
  obtain ⟨f,hf⟩ := paint
  have opt := minimum_iff_optimal.mp value
  have low := strict_optimal o opt
  have high := value.lower (by omega) hf
  obtain ⟨num,den⟩ := integer_gap hq low high
  obtain ⟨pos,lim,upper⟩ := real_gap hq value.1 low high
  obtain ⟨m,least,bound,dvd⟩ := least_multiplicity value
  rw [coprime.gcd_eq_one,Nat.div_one] at dvd
  exact ⟨coprime,value,low,high,num,den,⟨pos,lim⟩,upper,reduced_bound opt coprime,
    m,least,dvd,bound⟩

/-- Consequences for both graphs, independent of the particular
dictionary, the order of the graph and the size of the vertex cover. -/
structure Result (G : V → V → Prop) (u v : V) (q : ℕ) : Prop where
  large : 1 < q
  symmetric : ∀ {x y}, G x y → G y x
  loopless : ∀ x, ¬ G x x
  connected : ∀ x y, Relation.ReflTransGen G x y
  triangle : ∃ x y z, G x y ∧ G y z ∧ G x z
  ne : u ≠ v
  nonedge : ¬ G u v
  new_symmetric : ∀ {x y}, AddEdge G u v x y → AddEdge G u v y x
  new_loopless : ∀ x, ¬ AddEdge G u v x x
  new_connected : ∀ x y, Relation.ReflTransGen (AddEdge G u v) x y
  old_chromatic : Chromatic G 4
  new_chromatic : Chromatic (AddEdge G u v) 4
  old_value : Minimum G 3 1
  spectrum : Spectrum G q
  overlap : Overlap G u v q
  old_least : IsLeast (Multiplicities G 3 1) q
  old_bound : Bound (Fintype.card V) q
  paint : ∃ F, Colouring G (3*q) q F ∧ (F u ∩ F v).card = 1
  repaired : ∃ F, Colouring (AddEdge G u v) (6*q-2) (2*q-1) F
  new_value : ∃ a b, Inserted (AddEdge G u v) q a b

theorem Result.common (h : Result G u v q) (c : Colouring G (3*t) t F) :
    (F u ∩ F v).card = t/q := Overlap.exact h.overlap (by have := h.large; omega) c

theorem Result.positive_multiplicities (h : Result G u v q) (t : ℕ) :
    t ∈ Multiplicities G 3 1 ↔ 0 < t ∧ q ∣ t := by
  constructor
  · rintro ⟨ht,k,f,hf,e⟩
    rw [one_mul] at e
    rw [← e] at hf
    exact ⟨ht,(h.spectrum t).mp ⟨_,hf⟩⟩
  · rintro ⟨ht,dvd⟩
    obtain ⟨f,hf⟩ := (h.spectrum t).mpr dvd
    exact ⟨ht,3*t,f,hf,(one_mul _).symm⟩

/-- Any reduced representation of the new LP optimum obeys the same
bounds, including the lower bound on the denominator. -/
theorem Result.inserted (h : Result G u v q)
    (coprime : Nat.Coprime a b) (value : Minimum (AddEdge G u v) a b) :
    Inserted (AddEdge G u v) q a b :=
  inserted_of_repair h.large h.overlap h.repaired coprime value

/-- Assemble the conclusions using just a triangle lower bound, the
four-coloring, and a rigid overlap at ratio three. -/
theorem of_overlap (hq : 1 < q) (symm : ∀ {x y}, G x y → G y x)
    (loopless : ∀ x, ¬ G x x) (connected : ∀ x y, Relation.ReflTransGen G x y)
    (triangle : ∃ x y z, G x y ∧ G y z ∧ G x z) (ne : u ≠ v) (nonedge : ¬ G u v)
    (four : ∃ F, Colouring (AddEdge G u v) 4 1 F)
    (lower : ∀ {k t F}, Colouring G k t F → 3*t ≤ k)
    (paint : Colouring G (3*q) q F) (one : (F u ∩ F v).card = 1)
    (o : Overlap G u v q) : Result G u v q := by
  have pos : 0 < q := by omega
  have sp := o.spectrum paint
  have old := old_minimum pos lower paint
  have least := sp.least pos
  obtain ⟨m,hm,bound,_⟩ := least_multiplicity old
  have limit := bound.down (least.2 hm.1)
  obtain ⟨oc,nc⟩ := sp.four hq lower four
  have repaired := ColorRepair.repair paint ne pos one
  have loop' : ∀ x, ¬ AddEdge G u v x x := by
    rintro x (e|⟨h,k⟩|⟨h,k⟩)
    · exact loopless x e
    · exact ne (h.symm.trans k)
    · exact ne (k.symm.trans h)
  obtain ⟨a,b,cop,value⟩ := reduced_minimum loop'
  refine ⟨hq,symm,loopless,connected,triangle,ne,nonedge,?_,loop',?_,oc,nc,old,sp,o,least,
    limit,⟨F,paint,one⟩,repaired,a,b,inserted_of_repair hq o repaired cop value⟩
  · rintro x y (e|⟨h,k⟩|⟨h,k⟩)
    · exact .inl (symm e)
    · exact .inr (.inr ⟨k,h⟩)
    · exact .inr (.inl ⟨k,h⟩)
  · have sub : G ≤ AddEdge G u v := fun _ _ e => .inl e
    exact fun x y => Relation.ReflTransGen.mono sub x y (connected x y)

variable {α : Type} [Fintype α] [DecidableEq α] {D : Book α} {P : Finset α}

omit [Fintype V] in
/-- Any decoded palette obeys the period equation. In a coloring, the
palette read by the graph is the color set at u, of size t. -/
theorem forced (H : Built D P G u v)
    (period : ∀ B : Finset ℕ, ∀ f, Reads D B f → B.card = (f P).card * Fintype.card α) :
    Overlap G u v (Fintype.card α) := by
  intro t F hF
  obtain ⟨f,rd,he⟩ := H.read hF
  rw [← he,← period _ f rd,hF.2.1]

/-- A singleton tracked signal and the decoding identity suffice for
the exact period and the strict LP increase. -/
theorem result (H : Built D P G u v) (hp : P.card = 1) (hq : 1 < Fintype.card α)
    (period : ∀ B : Finset ℕ, ∀ f, Reads D B f → B.card = (f P).card * Fintype.card α) :
    Result G u v (Fintype.card α) := by
  obtain ⟨F,hF,one⟩ := H.paint
  exact of_overlap hq H.symmetric H.loopless H.connected H.triangle H.ne H.nonedge H.four
    (fun h => H.lower h) hF (one.trans hp) (forced H period)

end Theory.ColorValue
end
