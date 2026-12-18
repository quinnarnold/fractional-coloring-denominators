module
public import Theory.ColorDeterminant
public import Theory.GraphThreshold
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

/-!
# Fractional coloring and attaining multiplicities

A real fractional cover assigns nonnegative weights to independent
sets and gives every vertex weight at least one. From any such cover
we build an integer coloring of no larger cost with multiplicity
bounded by the signed determinant estimate. Taking a minimum on a
common integer scale proves rational attainment without a compactness
argument. We also compare the real and multicoloring optima and
derive bounds for a reduced denominator and a least multiplicity.

The relation describing adjacency can be directed. Looplessness is
only needed to guarantee a feasible starting assignment.
-/

namespace Theory.ColorLP

open Finset Theory.GraphEdge Theory.ColorDeterminant
open scoped Classical

/-! ## Removing a dependence without increasing the objective -/

section Sparse

variable {I W : Type} [Fintype I] [AddCommGroup W] [Module ℝ W]

def value (c x : I → ℝ) := ∑ i, c i * x i
def active (x : I → ℝ) := univ.filter fun i => x i ≠ 0

private theorem plus (c : I → ℝ) (hc : ∀ i, 0 ≤ c i) (g : I → ℝ)
    (h : 0 < value c g) : ∃ j, 0 < g j := by
  by_contra! hn
  exact h.not_ge (sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hc i) (hn i))

/-- Orient a nonzero dependence so that subtracting a positive
multiple of it has nonpositive cost and decreases some coordinate. -/
private theorem orient (a : I → W) (c : I → ℝ) (hc : ∀ i, 0 ≤ c i) (x g : I → ℝ)
    (sub : ∀ i, x i = 0 → g i = 0) (nil : ∑ i, g i • a i = 0)
    (nonzero : ∃ j, g j ≠ 0) :
    ∃ d : I → ℝ, (∀ i, x i = 0 → d i = 0) ∧ (∑ i, d i • a i) = 0 ∧
      0 ≤ value c d ∧ ∃ j, 0 < d j := by
  have neg : ∑ i, -g i • a i = 0 := by simp only [neg_smul,sum_neg_distrib,nil,neg_zero]
  have sub' : ∀ i, x i = 0 → -g i = 0 := fun i h => by rw [sub i h,neg_zero]
  have eq : value c (fun i => -g i) = -value c g := by
    simp only [value,mul_neg,sum_neg_distrib]
  rcases lt_trichotomy 0 (value c g) with h|h|h
  · exact ⟨g,sub,nil,h.le,plus c hc g h⟩
  · obtain ⟨j,hj⟩ := nonzero
    rcases lt_or_gt_of_ne hj with h₁|h₁
    · exact ⟨fun i => -g i,sub',neg,by rw [eq,← h,neg_zero],j,neg_pos.mpr h₁⟩
    · exact ⟨g,sub,nil,h.le,j,h₁⟩
  have hp : 0 < value c (fun i => -g i) := by rw [eq]; exact neg_pos.mpr h
  exact ⟨fun i => -g i,sub',neg,hp.le,plus c hc _ hp⟩

private theorem remove (a : I → W) (c : I → ℝ) (x d : I → ℝ)
    (hx : ∀ i, 0 ≤ x i) (sub : ∀ i, x i = 0 → d i = 0)
    (nil : ∑ i, d i • a i = 0) (cheap : 0 ≤ value c d) (pos : ∃ j, 0 < d j) :
    ∃ y : I → ℝ, (∀ i, 0 ≤ y i) ∧ (∑ i, y i • a i) = ∑ i, x i • a i ∧
      value c y ≤ value c x ∧ (active y).card < (active x).card := by
  let S := univ.filter fun i => 0 < d i
  obtain ⟨j,hj⟩ := pos
  obtain ⟨p,hp,low⟩ := exists_min_image S (fun i => x i / d i)
    ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  have dp := (mem_filter.mp hp).2
  have xp : x p ≠ 0 := fun e => dp.ne' (sub p e)
  let r := x p / d p
  have rp : 0 ≤ r := div_nonneg (hx p) dp.le
  let y (i) := x i - r*d i
  have nonneg (i) : 0 ≤ y i := by
    apply sub_nonneg.mpr
    by_cases hd : 0 < d i
    · exact (le_div_iff₀ hd).mp (low i (mem_filter.mpr ⟨mem_univ _,hd⟩))
    exact (mul_nonpos_of_nonneg_of_nonpos rp (le_of_not_gt hd)).trans (hx i)
  have eq : (∑ i, y i • a i) = ∑ i, x i • a i := by
    simp only [y,sub_smul,mul_smul,sum_sub_distrib,← smul_sum,nil,smul_zero,sub_zero]
  have val : value c y = value c x - r * value c d := by
    simp only [value,y,mul_sub,sum_sub_distrib,mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    ring
  have ins : active y ⊆ active x := by
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _,fun h => (mem_filter.mp hi).2 ?_⟩
    simp [y,h,sub i h]
  have yp : y p = 0 := by simp [y,r,div_mul_cancel₀ _ dp.ne']
  have strict : active y ⊂ active x :=
    (ssubset_iff_of_subset ins).mpr ⟨p,mem_filter.mpr ⟨mem_univ _,xp⟩,by simp [active,yp]⟩
  exact ⟨y,nonneg,eq,by rw [val]; exact sub_le_self _ (mul_nonneg rp cheap),card_lt_card strict⟩

/-- Among all solutions of no greater cost than a given one, take
one with minimum support. Its positive columns are independent. -/
theorem sparse (a : I → W) (c : I → ℝ) (hc : ∀ i, 0 ≤ c i)
    (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∃ y : I → ℝ, (∀ i, 0 ≤ y i) ∧ (∑ i, y i • a i) = ∑ i, x i • a i ∧
      value c y ≤ value c x ∧ LinearIndepOn ℝ a {i | y i ≠ 0} := by
  let P (m : ℕ) := ∃ y : I → ℝ, (∀ i, 0 ≤ y i) ∧ (∑ i, y i • a i) = ∑ i, x i • a i ∧
    value c y ≤ value c x ∧ (active y).card = m
  have ex : ∃ m, P m := ⟨_,x,hx,rfl,le_rfl,rfl⟩
  obtain ⟨y,hy,eq,cheap,least⟩ := Nat.find_spec ex
  refine ⟨y,hy,eq,cheap,linearIndepOn_iff''.mpr ?_⟩
  intro T g sub nz nil j _
  by_contra hj
  have supported (i) (h : y i = 0) : g i = 0 :=
    nz i fun hi => (show y i ≠ 0 from sub hi) h
  have zero : ∑ i, g i • a i = 0 := by
    rw [← sum_subset (subset_univ T) (f:=fun i => g i • a i)
      (fun i _ hi => by rw [nz i hi,zero_smul])]
    exact nil
  obtain ⟨d,s,nil',cost,pos⟩ := orient a c hc y g supported zero ⟨j,hj⟩
  obtain ⟨z,hz,same,price,lt⟩ := remove a c y d hy s nil' cost pos
  have le := Nat.find_min' ex (show P (active z).card from
    ⟨z,hz,same.trans eq,price.trans cheap,rfl⟩)
  exact lt.not_ge (least.le.trans le)

end Sparse

/-! ## The real covering LP -/

variable {V : Type} [Fintype V] {G : V → V → Prop} {a b k t : ℕ} {F : V → Finset ℕ}

/-- Independent sets of G, including the empty set. -/
abbrev Stable (G : V → V → Prop) :=
  {s : Finset V // ∀ i j, G i j → i ∈ s → j ∉ s}

/-- Total weight assigned to all independent sets. -/
def cost (x : Stable G → ℝ) : ℝ := ∑ s, x s

/-- The weight of sets containing vertex v. -/
def load (x : Stable G → ℝ) (v : V) : ℝ := ∑ s, if v ∈ s.val then x s else 0

def Cover (x : Stable G → ℝ) : Prop := (∀ s, 0 ≤ x s) ∧ ∀ v, 1 ≤ load x v

/-- The minimum of the real LP exists and equals a/b. -/
def Minimum (G : V → V → Prop) (a b : ℕ) : Prop :=
  0 < b ∧ (∀ x : Stable G → ℝ, Cover x → (a:ℝ) ≤ b * cost x) ∧
  ∃ x : Stable G → ℝ, Cover x ∧ (a:ℝ) = b * cost x

/-- Columns are the independent-set incidence vectors and negative
unit vectors, the latter recording the surplus above one. -/
def incidence (G : V → V → Prop) : Matrix V (Stable G ⊕ V) ℤ :=
  Matrix.of fun v j => match j with
    | .inl s => if v ∈ s.val then 1 else 0
    | .inr w => if v = w then -1 else 0

omit [Fintype V] in
theorem signed (G : V → V → Prop) : Signed (incidence G) := by
  intro j
  cases j with
  | inl s =>
    refine ⟨1,rfl,fun i => ?_⟩
    by_cases h : i ∈ s.val <;> simp [incidence,h]
  | inr w =>
    refine ⟨-1,rfl,fun i => ?_⟩
    by_cases h : i = w <;> simp [incidence,h]

theorem spans (G : V → V → Prop) :
    Submodule.span ℝ (Set.range (columns (incidence G))) = ⊤ := by
  apply top_unique
  rw [← (Pi.basisFun ℝ V).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨v,rfl⟩
  have eq : Pi.basisFun ℝ V v = -columns (incidence G) (.inr v) := by
    ext i
    by_cases h : i = v <;> simp [Pi.basisFun_apply,columns,incidence,h]
  rw [eq]
  exact Submodule.neg_mem _ (Submodule.subset_span ⟨.inr v,rfl⟩)

private def price (G : V → V → Prop) : Stable G ⊕ V → ℝ := Sum.elim (fun _ => 1) (fun _ => 0)

private def weights (y : Stable G ⊕ V → ℝ) (s : Stable G) := y (.inl s)

private theorem component (y : Stable G ⊕ V → ℝ) (v : V) :
    (∑ i, y i • columns (incidence G) i) v = load (weights y) v - y (.inr v) := by
  rw [Fintype.sum_sum_type,Pi.add_apply,Finset.sum_apply,Finset.sum_apply]
  simp [load,weights,columns,incidence,smul_eq_mul,mul_ite,sub_eq_add_neg]

private theorem price_eq (y : Stable G ⊕ V → ℝ) :
    value (price G) y = cost (weights y) := by
  simp [value,price,Fintype.sum_sum_type,cost,weights]

/-- From any feasible real cover, produce a feasible cover of no
greater cost with a bounded common denominator for all coordinates. -/
theorem common {x : Stable G → ℝ} (hx : Cover x) :
    ∃ (y : Stable G → ℝ) (t : ℕ), Cover y ∧ cost y ≤ cost x ∧ 0 < t ∧
      Bound (Fintype.card V) t ∧ ∀ s, ∃ u : ℕ, (u:ℝ) = t * y s := by
  let z : Stable G ⊕ V → ℝ := Sum.elim x (fun v => load x v - 1)
  have hp (i) : 0 ≤ price G i := by cases i <;> simp [price]
  have hz (i) : 0 ≤ z i := by
    cases i with
    | inl s => exact hx.1 s
    | inr v => exact sub_nonneg.mpr (hx.2 v)
  have one : ∑ i, z i • columns (incidence G) i = 1 := by
    ext v
    rw [component]
    change load x v - (load x v - 1) = 1
    ring
  obtain ⟨u,hu,eq,cheap,li⟩ := sparse (columns (incidence G)) (price G) hp z hz
  have rhs := eq.trans one
  obtain ⟨t,ht,lim,ints⟩ := integral (signed G) (spans G) u hu rhs li
  rw [price_eq,price_eq] at cheap
  refine ⟨weights u,t,⟨fun s => hu (.inl s),?_⟩,cheap,ht,lim,fun s => ints (.inl s)⟩
  intro v
  have e := congrFun rhs v
  rw [component,Pi.one_apply] at e
  exact e.ge.trans (sub_le_self _ (hu _))

/-! ## Passing between covers and colorings -/

/-- Repeat each independent set c(s) times as a separate block of
colors. Each vertex keeps exactly t of the colors it receives. -/
theorem repeat_sets (c : Stable G → ℕ)
    (enough : ∀ v, t ≤ ∑ s, if v ∈ s.val then c s else 0) :
    ∃ F, Colouring G (∑ s, c s) t F := by
  let P := Σ s : Stable G, Fin (c s)
  let slots (v : V) := univ.filter fun p : P => v ∈ p.1.val
  have cap (v : V) : t ≤ (slots v).card := by
    apply (enough v).trans
    unfold slots P
    rw [card_filter,Fintype.sum_sigma]
    apply le_of_eq
    apply sum_congr rfl
    intro s _
    by_cases h : v ∈ s.val <;> simp [h]
  choose D sub size using fun v => exists_subset_card_eq (cap v)
  have total : Fintype.card P = ∑ s, c s := by simp [P,Fintype.card_sigma]
  let e := Fintype.equivFinOfCardEq total
  let f := e.toEmbedding.trans Fin.valEmbedding
  refine ⟨fun v => (D v).map f,?_,fun v => by rw [card_map,size],?_⟩
  · intro v a ha
    obtain ⟨p,_,rfl⟩ := mem_map.mp ha
    exact mem_range.mpr (e p).isLt
  intro i j edge
  apply disjoint_left.mpr
  intro a hi hj
  obtain ⟨p,hp,rfl⟩ := mem_map.mp hi
  obtain ⟨q,hq,h⟩ := mem_map.mp hj
  obtain rfl := f.injective h
  exact q.1.property i j edge (mem_filter.mp (sub i hp)).2 (mem_filter.mp (sub j hq)).2

/-- A real LP cover is dominated by an actual coloring of bounded
multiplicity. This does not require the original cover to be optimal. -/
theorem dominate {x : Stable G → ℝ} (hx : Cover x) :
    ∃ k t F, 0 < t ∧ Bound (Fintype.card V) t ∧ Colouring G k t F ∧ (k:ℝ) ≤ t * cost x := by
  obtain ⟨y,t,hy,cheap,ht,lim,integral⟩ := common hx
  choose c hc using integral
  have enough (v : V) : t ≤ ∑ s, if v ∈ s.val then c s else 0 := by
    apply (Nat.cast_le (α:=ℝ)).mp
    calc
      _ = (t:ℝ) * 1 := (mul_one _).symm
      _ ≤ (t:ℝ) * load y v := mul_le_mul_of_nonneg_left (hy.2 v) (Nat.cast_nonneg _)
      _ = _ := by simp [load,mul_sum,mul_ite,hc]
  obtain ⟨F,hF⟩ := repeat_sets c enough
  refine ⟨_,_,F,ht,lim,hF,?_⟩
  calc
    _ = (t:ℝ) * cost y := by simp [cost,mul_sum,hc]
    _ ≤ _ := mul_le_mul_of_nonneg_left cheap (Nat.cast_nonneg _)

/-- The vertices using a given color are independent. -/
def block (h : Colouring G k t F) (a : ℕ) : Stable G :=
  ⟨univ.filter fun v => a ∈ F v, by
    intro i j edge hi hj
    exact disjoint_left.mp (h.2.2 i j edge) (mem_filter.mp hi).2 (mem_filter.mp hj).2⟩

/-- Give each color weight 1/t on the set of vertices using it.
Repeated and unused colors are included in the objective. -/
theorem schedule (ht : 0 < t) (h : Colouring G k t F) :
    ∃ x : Stable G → ℝ, Cover x ∧ (k:ℝ) = t * cost x := by
  let x (s : Stable G) := ∑ a ∈ range k, if block h a = s then (1:ℝ) / t else 0
  have pos : 0 < (t:ℝ) := by exact_mod_cast ht
  refine ⟨x,⟨?_,?_⟩,?_⟩
  · intro s
    exact sum_nonneg fun _ _ => by split <;> positivity
  · intro v
    apply le_of_eq
    symm
    calc
      load x v = ∑ a ∈ range k, ∑ s : Stable G,
          if block h a = s then (if v ∈ s.val then (1:ℝ) / t else 0) else 0 := by
        rw [sum_comm]
        unfold load x
        apply sum_congr rfl
        intro s _
        by_cases hv : v ∈ s.val <;> simp [hv]
      _ = ∑ a ∈ range k, if a ∈ F v then (1:ℝ) / t else 0 := by
        apply sum_congr rfl
        intro a _
        simp [block]
      _ = 1 := by
        rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (h.1 v),sum_const,
          h.2.1,nsmul_eq_mul]
        field_simp
  unfold cost x
  rw [sum_comm]
  simp only [sum_ite_eq,mem_univ,ite_true,sum_const,card_range,nsmul_eq_mul]
  field_simp

/-! ## Comparing optima -/

private theorem scale_up {r : ℝ} (lb : (a:ℝ) ≤ b * r) (ub : (t:ℝ) * r ≤ k) :
    a*t ≤ b*k := by
  apply (Nat.cast_le (α:=ℝ)).mp
  rw [Nat.cast_mul,Nat.cast_mul]
  calc
    _ ≤ (b:ℝ) * r * t := mul_le_mul_of_nonneg_right lb (Nat.cast_nonneg _)
    _ = (b:ℝ) * (t * r) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ub (Nat.cast_nonneg _)

private theorem scale_down {r : ℝ} (ht : 0 < t) (lb : a*t ≤ b*k) (ub : (k:ℝ) ≤ t * r) :
    (a:ℝ) ≤ b * r := by
  apply (mul_le_mul_iff_of_pos_right (show 0 < (t:ℝ) by exact_mod_cast ht)).mp
  calc
    _ ≤ (b:ℝ) * k := by exact_mod_cast lb
    _ ≤ (b:ℝ) * (t * r) := mul_le_mul_of_nonneg_left ub (Nat.cast_nonneg _)
    _ = _ := by ring

theorem Minimum.lower (h : Minimum G a b) (ht : 0 < t) (hF : Colouring G k t F) :
    a*t ≤ b*k := by
  obtain ⟨x,hx,e⟩ := schedule ht hF
  exact scale_up (h.2.1 x hx) e.ge

/-- At any specified LP optimum, the ratio can be attained using a
bounded multiplicity even if its specified representation is unreduced. -/
theorem Minimum.attain (h : Minimum G a b) :
    ∃ k t F, 0 < t ∧ Bound (Fintype.card V) t ∧ Colouring G k t F ∧ a*t = b*k := by
  obtain ⟨x,hx,e⟩ := h.2.2
  obtain ⟨k,t,F,ht,lim,hF,ub⟩ := dominate hx
  refine ⟨_,_,_,ht,lim,hF,le_antisymm (h.lower ht hF) ?_⟩
  rw [Nat.mul_comm b,Nat.mul_comm a]
  exact scale_up ub e.ge

/-- Agreement with the attained coloring-ratio definition used by
the edge-insertion lemmas. This equivalence needs no feasibility hypothesis. -/
theorem minimum_iff_optimal : Minimum G a b ↔ Optimal G a b := by
  constructor
  · intro h
    obtain ⟨k,t,F,ht,_,hF,e⟩ := h.attain
    exact ⟨h.1,fun ht hF => h.lower ht hF,k,t,F,ht,hF,e⟩
  intro h
  have lower (x : Stable G → ℝ) (hx : Cover x) : (a:ℝ) ≤ b * cost x := by
    obtain ⟨k,t,F,ht,_,hF,ub⟩ := dominate hx
    exact scale_down ht (h.2.1 ht hF) ub
  obtain ⟨k,t,F,ht,hF,e⟩ := h.2.2
  obtain ⟨x,hx,eq⟩ := schedule ht hF
  refine ⟨h.1,lower,x,hx,?_⟩
  apply mul_right_cancel₀ (show (t:ℝ) ≠ 0 by exact_mod_cast ht.ne')
  calc
    _ = (b:ℝ) * k := by exact_mod_cast e
    _ = _ := by rw [eq]; ring

/-! ## Existence, including the empty graph -/

/-- Give each vertex a separate color. Symmetry is immaterial. -/
theorem feasible (loopless : ∀ v, ¬ G v v) : ∃ x : Stable G → ℝ, Cover x := by
  let e := Fintype.equivFin V
  have h : Colouring G (Fintype.card V) 1 (fun v => {(e v).val}) := by
    refine ⟨fun v => singleton_subset_iff.mpr (mem_range.mpr (e v).isLt),fun _ => card_singleton _,?_⟩
    intro i j edge
    apply disjoint_singleton.mpr
    intro h
    obtain rfl := e.injective (Fin.ext h)
    exact loopless i edge
  obtain ⟨x,hx,_⟩ := schedule Nat.one_pos h
  exact ⟨x,hx⟩

/-- A common integer scale for all the bounded multiplicities. -/
private def scale (n : ℕ) : ℕ := Nat.factorial ((n+1)^(n+1))

private theorem scaled {x : Stable G → ℝ} (hx : Cover x) :
    ∃ m : ℕ, (∃ y : Stable G → ℝ, Cover y ∧ (m:ℝ) = scale (Fintype.card V) * cost y) ∧
      (m:ℝ) ≤ scale (Fintype.card V) * cost x := by
  obtain ⟨k,t,F,ht,lim,hF,ub⟩ := dominate hx
  obtain ⟨y,hy,eq⟩ := schedule ht hF
  obtain ⟨d,hd⟩ : t ∣ scale (Fintype.card V) := Nat.dvd_factorial ht lim.capped
  refine ⟨d*k,⟨y,hy,?_⟩,?_⟩
  · rw [hd,Nat.cast_mul,Nat.cast_mul,eq]
    ring
  rw [hd,Nat.cast_mul,Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left ub (Nat.cast_nonneg d)).trans_eq (by ring)

/-- Every real feasible cover is dominated by another cover whose cost
is an integer on the same fixed scale. Minimize this integer. -/
theorem exists_minimum (loopless : ∀ v, ¬ G v v) :
    ∃ a b, Minimum G a b := by
  let M := scale (Fintype.card V)
  let P (m : ℕ) := ∃ y : Stable G → ℝ, Cover y ∧ (m:ℝ) = M * cost y
  obtain ⟨x,hx⟩ := feasible loopless
  obtain ⟨m,hm,_⟩ := scaled hx
  have ex : ∃ r, P r := ⟨m,hm⟩
  refine ⟨Nat.find ex,M,Nat.factorial_pos _,?_,Nat.find_spec ex⟩
  intro y hy
  obtain ⟨r,hr,le⟩ := scaled hy
  exact (Nat.cast_le.mpr (Nat.find_min' ex hr)).trans le

/-- A finite loopless graph admits a coloring that attains the real
LP and the minimum coloring ratio, with
2^(2n) t² ≤ (n+1)^(n+1), where n is the vertex count. -/
theorem attainment (loopless : ∀ v, ¬ G v v) :
    ∃ k t F, 0 < t ∧ Bound (Fintype.card V) t ∧ Colouring G k t F ∧
      Minimum G k t ∧ Optimal G k t := by
  obtain ⟨a,b,h⟩ := exists_minimum loopless
  obtain ⟨k,t,F,ht,lim,hF,eq⟩ := h.attain
  have best : Minimum G k t := by
    refine ⟨ht,?_,schedule ht hF⟩
    intro x hx
    apply scale_down h.1 _ (h.2.1 x hx)
    rw [Nat.mul_comm k,Nat.mul_comm t,eq]
  exact ⟨k,t,F,ht,lim,hF,best,minimum_iff_optimal.mp best⟩

/-! ## The two denominators -/

/-- Even for an unreduced ratio, the reduced denominator divides
every multiplicity attaining that ratio. -/
theorem denominator_dvd (hb : 0 < b) (eq : a*t = b*k) : b / Nat.gcd a b ∣ t := by
  have hg := Nat.gcd_pos_of_pos_right a hb
  apply (Nat.coprime_div_gcd_div_gcd hg).symm.dvd_of_dvd_mul_left
  refine ⟨k,Nat.mul_left_cancel hg ?_⟩
  rw [← Nat.mul_assoc,← Nat.mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _),eq]

/-- The determinant bound on the denominator of the optimum value. -/
theorem denominator_bound (h : Minimum G a b) :
    Bound (Fintype.card V) (b / Nat.gcd a b) := by
  obtain ⟨_,_,_,ht,lim,_,eq⟩ := h.attain
  exact lim.down (Nat.le_of_dvd ht (denominator_dvd h.1 eq))

theorem reduced_bound (h : Optimal G a b) (coprime : Nat.Coprime a b) :
    Bound (Fintype.card V) b := by
  simpa only [coprime.gcd_eq_one,Nat.div_one] using denominator_bound (minimum_iff_optimal.mpr h)

/-- The set of positive multiplicities implementing a given ratio. -/
def Multiplicities (G : V → V → Prop) (a b : ℕ) : Set ℕ :=
  {u | 0 < u ∧ ∃ k F, Colouring G k u F ∧ a*u = b*k}

/-- A separate determinant bound for the least attaining multiplicity,
which need not equal the reduced denominator. -/
theorem least_multiplicity (h : Minimum G a b) :
    ∃ m, IsLeast (Multiplicities G a b) m ∧ Bound (Fintype.card V) m ∧
      b / Nat.gcd a b ∣ m := by
  obtain ⟨k,t,F,ht,lim,hF,eq⟩ := h.attain
  have mem : t ∈ Multiplicities G a b := ⟨ht,k,F,hF,eq⟩
  have ex : ∃ m, m ∈ Multiplicities G a b := ⟨t,mem⟩
  have least : IsLeast (Multiplicities G a b) (Nat.find ex) :=
    ⟨Nat.find_spec ex,fun _ => Nat.find_min' ex⟩
  obtain ⟨_,_,_,_,e⟩ := least.1
  exact ⟨_,least,lim.down (least.2 mem),denominator_dvd h.1 e⟩

/-- At value three this gives the bound on μ(G), with an actual
(3μ:μ) coloring and a lower bound on all other such multiplicities. -/
theorem least_at_three (h : Minimum G 3 1) :
    ∃ m, 0 < m ∧ Bound (Fintype.card V) m ∧ (∃ F, Colouring G (3*m) m F) ∧
      ∀ {u F}, 0 < u → Colouring G (3*u) u F → m ≤ u := by
  obtain ⟨m,least,lim,_⟩ := least_multiplicity h
  obtain ⟨hm,k,F,hF,eq⟩ := least.1
  rw [Nat.one_mul] at eq
  refine ⟨m,hm,lim,⟨F,by rw [eq]; exact hF⟩,?_⟩
  intro u f hu hf
  exact least.2 ⟨hu,3*u,f,hf,(Nat.one_mul _).symm⟩

end Theory.ColorLP
end
