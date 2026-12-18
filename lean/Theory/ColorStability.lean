module
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section
namespace Theory.ColorStability

open Finset

/-!
# Stability of a signed triangular system

The coordinates are numbered 0 through n. Row i goes from coordinate i
to i+1, for i < n. Each row may be multiplied by an arbitrary sign.
The residuals use the original rows, before clearing denominators.
-/

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {a c y w p : ℕ → K} {L : ℕ → ℕ → K} {i n : ℕ} {g : K}

def residual (L : ℕ → ℕ → K) (c : ℕ → K) (i : ℕ) : K :=
  ∑ j ∈ range (i+2), L i j * c j

def ratio (a c : ℕ → K) (i : ℕ) := c i / a i

def step (y : ℕ → K) (i : ℕ) := |y (i+1) - y i|

def variation (y : ℕ → K) (n : ℕ) := ∑ i ∈ range n, step y i

def mass (a : ℕ → K) (i : ℕ) := ∑ j ∈ range i, |a j|

/-- The earlier ratios' total distance to the current ratio, with weights
given by the magnitudes of the exact homogeneous solution. -/
def history (a y : ℕ → K) (i : ℕ) := ∑ j ∈ range i, |a j| * |y i - y j|

theorem history_nonneg (a y : ℕ → K) (i : ℕ) : 0 ≤ history a y i :=
  sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)

theorem history_step (a y : ℕ → K) (i : ℕ) :
    history a y (i+1) ≤ history a y i + mass a (i+1) * step y i := by
  have f (j : ℕ) : |a j| * |y (i+1) - y j| ≤
      |a j| * |y i - y j| + |a j| * step y i := by
    rw [← mul_add, add_comm _ (step y i)]
    exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (abs_nonneg _)
  have h := sum_le_sum (s := range (i+1)) (fun j _ => f j)
  rw [sum_add_distrib, ← sum_mul, sum_range_succ (f := fun j => |a j| * |y i - y j|)] at h
  simpa [history,mass] using h

theorem endpoint (y : ℕ → K) (n : ℕ) : |y n - y 0| ≤ variation y n := by
  induction n with
  | zero => simp [variation]
  | succ n ih =>
    rw [variation,sum_range_succ,add_comm _ (step y n)]
    exact (abs_sub_le _ (y n) _).trans (add_le_add le_rfl ih)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem centered_row (exactRow : residual L a i = 0)
    (values : ∀ j ≤ i+1, c j = a j * y j) :
    residual L c i =
      (∑ j ∈ range i, L i j * a j * (y j - y i)) +
      L i (i+1) * a (i+1) * (y (i+1) - y i) := by
  calc
    _ = residual L c i - residual L a i * y i := by rw [exactRow,zero_mul,sub_zero]
    _ = ∑ j ∈ range (i+2), L i j * a j * (y j - y i) := by
      rw [residual,residual,sum_mul,← sum_sub_distrib]
      apply sum_congr rfl
      intro j hj
      rw [values j (by have := mem_range.mp hj; omega)]
      ring
    _ = _ := by
      rw [sum_range_succ,sum_range_succ]
      simp

theorem pivot_estimate (exactRow : residual L a i = 0)
    (values : ∀ j ≤ i+1, c j = a j * y j) :
    |L i (i+1) * a (i+1)| * step y i ≤
      |residual L c i| + ∑ j ∈ range i, |L i j| * (|a j| * |y i - y j|) := by
  have h := centered_row exactRow values
  let t := ∑ j ∈ range i, L i j * a j * (y j - y i)
  have e : L i (i+1) * a (i+1) * (y (i+1) - y i) = residual L c i - t := by
    rw [h]
    exact (add_sub_cancel_left _ _).symm
  rw [step,← abs_mul,e]
  apply (abs_sub _ _).trans
  apply add_le_add le_rfl
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j _
  rw [abs_mul,abs_mul,abs_sub_comm,mul_assoc]


/-- A sufficient certificate using one nonnegative residual weight per row
and one nonnegative charge per coordinate. It permits variable pivots
and variable bounds on all entries before the preceding column. -/
structure Certificate (L : ℕ → ℕ → K) (a w p : ℕ → K) (g : K) (n : ℕ) : Prop where
  weights : ∀ i < n, 0 ≤ w i
  charges : ∀ i ≤ n, 0 ≤ p i
  pivot : ∀ i < n, g + p (i+1) * mass a (i+1) ≤ w i * |L i (i+1) * a (i+1)|
  early : ∀ i < n, ∀ j < i, w i * |L i j| + p (i+1) ≤ p i

theorem Certificate.local_bound (h : Certificate L a w p g n) (hi : i < n)
    (exactRow : residual L a i = 0) (values : ∀ j ≤ i+1, c j = a j * y j) :
    g * step y i + p (i+1) * history a y (i+1) ≤
      w i * |residual L c i| + p i * history a y i := by
  have t : w i * (∑ j ∈ range i, |L i j| * (|a j| * |y i - y j|)) +
      p (i+1) * history a y i ≤ p i * history a y i := by
    rw [history,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro j hj
    rw [← mul_assoc, ← add_mul]
    exact mul_le_mul_of_nonneg_right (h.early i hi j (mem_range.mp hj))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have s := mul_le_mul_of_nonneg_right (h.pivot i hi) (show 0 ≤ step y i from abs_nonneg _)
  have k := mul_le_mul_of_nonneg_left (history_step a y i) (h.charges (i+1) hi)
  have b := mul_le_mul_of_nonneg_left (pivot_estimate exactRow values) (h.weights i hi)
  linarith only [t,s,k,b]

theorem Certificate.total (h : Certificate L a w p g n)
    (exactRows : ∀ i < n, residual L a i = 0)
    (values : ∀ j ≤ n, c j = a j * y j) :
    g * variation y n + p n * history a y n ≤
      ∑ i ∈ range n, w i * |residual L c i| := by
  have b (i : ℕ) (hi : i < n) := h.local_bound hi (exactRows i hi)
    (fun j hj => values j (hj.trans hi))
  have s := sum_le_sum (s := range n) fun i hi => b i (mem_range.mp hi)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum] at s
  let f (i : ℕ) := p i * history a y i
  have z : f 0 = 0 := by simp [f,history]
  have e : (∑ i ∈ range n, f (i+1)) = (∑ i ∈ range n, f i) + f n := by
    rw [← sum_range_succ, sum_range_succ', z, add_zero]
  unfold f at e
  unfold variation
  linarith only [s,e]

theorem Certificate.stability (h : Certificate L a w p g n)
    (exactRows : ∀ i < n, residual L a i = 0)
    (hne : ∀ j ≤ n, a j ≠ 0) (c : ℕ → K) :
    g * variation (ratio a c) n ≤ ∑ i ∈ range n, w i * |residual L c i| := by
  have values (j : ℕ) (hj : j ≤ n) : c j = a j * ratio a c j := by
    rw [ratio,mul_comm,div_mul_cancel₀ _ (hne j hj)]
  exact (le_add_of_nonneg_right
    (mul_nonneg (h.charges n le_rfl) (history_nonneg _ _ _))).trans (h.total exactRows values)


/-! Specialization to the magnitudes used in the paper. -/

structure Doubling (a : ℕ → K) (n : ℕ) : Prop where
  first : 1 ≤ |a 0|
  next : ∀ i < n, 2 * |a i| ≤ |a (i+1)|

theorem Doubling.lower (h : Doubling a n) (i : ℕ) (hi : i ≤ n) : 1 ≤ |a i| := by
  induction i with
  | zero => exact h.first
  | succ i ih => linarith [h.next i hi,ih (by omega)]

theorem Doubling.pos (h : Doubling a n) (i : ℕ) (hi : i ≤ n) : 0 < |a i| :=
  zero_lt_one.trans_le (h.lower i hi)

theorem Doubling.mass_le (h : Doubling a n) (i : ℕ) (hi : i ≤ n) : mass a i ≤ |a i| := by
  induction i with
  | zero => simp [mass]
  | succ i ih =>
    rw [mass,sum_range_succ]
    have e := ih (by omega)
    unfold mass at e
    linarith [h.next i hi]

variable {d η : K}

/-- The unscaled equation may include any entries on the two last
columns. All entries strictly before those columns have magnitude ≤ η. -/
def Small (L : ℕ → ℕ → K) (η : K) (n : ℕ) : Prop :=
  ∀ i < n, ∀ j < i, |L i j| ≤ η

def Pivot (L : ℕ → ℕ → K) (a : ℕ → K) (d : K) (n : ℕ) : Prop :=
  ∀ i < n, d * |a i| ≤ |L i (i+1) * a (i+1)|

theorem doubling_certificate (h : Doubling a n) (he : 0 ≤ η) (small : Small L η n)
    (pivot : Pivot L a d n) :
    Certificate L a (fun i => 1 / |a i|) (fun i => (2*η) / |a i|) (d - 2*η) n := by
  have hn : 0 ≤ 2*η := mul_nonneg (by norm_num) he
  refine ⟨fun i hi => div_nonneg zero_le_one (abs_nonneg _),
    fun i hi => div_nonneg hn (abs_nonneg _),?_,?_⟩
  · intro i hi
    have h0 := h.pos i hi.le
    have h1 := h.pos (i+1) hi
    have l := mul_le_mul_of_nonneg_left (h.mass_le (i+1) hi)
      (div_nonneg hn h1.le)
    rw [div_mul_cancel₀ _ h1.ne'] at l
    have r := mul_le_mul_of_nonneg_left (pivot i hi) (div_nonneg zero_le_one h0.le)
    rw [mul_left_comm,div_mul_cancel₀ _ h0.ne',mul_one] at r
    linarith
  · intro i hi j hj
    have h0 := h.pos i hi.le
    have h1 := h.pos (i+1) hi
    have l := mul_le_mul_of_nonneg_left (small i hi j hj) (div_nonneg zero_le_one h0.le)
    have k : 2*η / |a (i+1)| ≤ η / |a i| := by
      rw [div_le_div_iff₀ h1 h0]
      linarith only [mul_le_mul_of_nonneg_left (h.next i hi) he]
    simp only [div_eq_mul_inv] at l k ⊢
    linarith only [l,k]

/-- Earlier rows carry more weight. The estimate retains the improvement
from the factor 1/|a_i| even for rapidly growing signed solutions. -/
theorem weighted (h : Doubling a n) (he : 0 ≤ η) (small : Small L η n)
    (pivot : Pivot L a d n) (exactRows : ∀ i < n, residual L a i = 0) (c : ℕ → K) :
    (d - 2*η) * variation (ratio a c) n ≤
      ∑ i ∈ range n, |residual L c i| / |a i| := by
  have g := (doubling_certificate h he small pivot).stability exactRows
    (fun j hj => abs_pos.mp (h.pos j hj)) c
  simpa only [div_eq_inv_mul,mul_one] using g

theorem uniform (h : Doubling a n) (he : 0 ≤ η) (small : Small L η n)
    (pivot : Pivot L a d n) (exactRows : ∀ i < n, residual L a i = 0) (c : ℕ → K) :
    (d - 2*η) * variation (ratio a c) n ≤ ∑ i ∈ range n, |residual L c i| := by
  apply (weighted h he small pivot exactRows c).trans
  exact sum_le_sum fun i hi => div_le_self (abs_nonneg _) (h.lower i (mem_range.mp hi).le)

/-- The factor four in the variation bound. The doubling and pivot assumptions also cover
a group boundary c_{i+1} = 2 c_i, with homogeneity for a. -/
theorem factor_four (h : Doubling a n) (small : Small L (1/8) n)
    (pivot : Pivot L a (1/2) n) (exactRows : ∀ i < n, residual L a i = 0) (c : ℕ → K) :
    variation (ratio a c) n ≤ 4 * ∑ i ∈ range n, |residual L c i| := by
  linarith only [uniform h (by norm_num) small pivot exactRows c]


/-- Under the paper's stronger preceding-entry estimate, exactness
itself bounds each pivot from below, regardless of signs. -/
theorem pivot_from_preceding (h : Doubling a n) (he : 0 ≤ η) (small : Small L η n)
    (leading : ∀ i < n, d ≤ |L i i|) (exactRows : ∀ i < n, residual L a i = 0) :
    Pivot L a (d-η) n := by
  intro i hi
  let t := ∑ j ∈ range i, L i j * a j
  have ht : |t| ≤ η * |a i| := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (h.mass_le i hi.le) he)
    rw [mass,mul_sum]
    apply sum_le_sum
    intro j hj
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (small i hi j (mem_range.mp hj)) (abs_nonneg _)
  have eq := exactRows i hi
  rw [residual,sum_range_succ,sum_range_succ] at eq
  have g : L i i * a i = -(t + L i (i+1) * a (i+1)) := by
    unfold t
    linarith only [eq]
  have z := abs_add_le t (L i (i+1) * a (i+1))
  rw [← abs_neg (t + _), ← g, abs_mul (L i i)] at z
  linarith only [mul_le_mul_of_nonneg_right (leading i hi) (abs_nonneg (a i)),ht,z]

/-- Every original retained row has a preceding coefficient of magnitude
at least 3/4. This gives a smaller sufficient constant, 8/3. -/
theorem stronger (h : Doubling a n) (small : Small L (1/8) n)
    (leading : ∀ i < n, 3/4 ≤ |L i i|) (exactRows : ∀ i < n, residual L a i = 0)
    (c : ℕ → K) :
    variation (ratio a c) n ≤ 8/3 * ∑ i ∈ range n, |residual L c i| / |a i| := by
  have p := pivot_from_preceding h (by norm_num) small leading exactRows
  linarith only [weighted h (by norm_num) small p exactRows c]

/-- The group-boundary row with either overall sign. -/
theorem boundary {b : K} (hb : |b| = 1)
    (past : ∀ j < i, L i j = 0) (old : L i i = -(2*b)) (new : L i (i+1) = b)
    (next : a (i+1) = 2 * a i) :
    residual L a i = 0 ∧ (∀ j < i, |L i j| ≤ 1/8) ∧ 3/4 ≤ |L i i| ∧
      1/2 * |a i| ≤ |L i (i+1) * a (i+1)| ∧ 2 * |a i| ≤ |a (i+1)| := by
  have z : ∑ j ∈ range i, L i j * a j = 0 := by
    apply sum_eq_zero
    intro j hj
    rw [past j (mem_range.mp hj), zero_mul]
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [residual,sum_range_succ,sum_range_succ,z,old,new,next]
    ring
  · intro j hj
    rw [past j hj]
    norm_num
  · rw [old,abs_neg,abs_mul,hb]
    norm_num
  · rw [new,next,abs_mul,hb,abs_mul,abs_of_pos (by norm_num : (0:K) < 2)]
    linarith [abs_nonneg (a i)]
  · rw [next,abs_mul,abs_of_pos (by norm_num : (0:K) < 2)]


/-! Absolute residuals before clearing denominators. -/

variable {s z b : ℕ → K} {U k D : K}

/-- A bound on total slack suffices if each slack is bounded from below.
Missing tests, including group boundaries, can have zero slack. -/
theorem absolute_slack (low : ∀ i < n, -z i ≤ s i)
    (total : (∑ i ∈ range n, s i) ≤ U) :
    (∑ i ∈ range n, |s i|) ≤ U + 2 * ∑ i ∈ range n, |z i| := by
  have g : (∑ i ∈ range n, |s i|) ≤ ∑ i ∈ range n, (s i + 2 * |z i|) := by
    apply sum_le_sum
    intro i hi
    rw [abs_le]
    constructor <;> linarith [low i (mem_range.mp hi),le_abs_self (z i),abs_nonneg (z i)]
  rw [sum_add_distrib, ← mul_sum] at g
  exact g.trans (add_le_add_left total _)

/-- Any collection of omitted terms with total absolute coefficient
mass ≤ D and individual errors ≤ b contributes at most D times b. -/
theorem discarded {α : Type*} {F : Finset α} {m v : α → K} {B : K}
    (massBound : (∑ j ∈ F, |m j|) ≤ D)
    (err : ∀ j ∈ F, |v j| ≤ B) (nn : 0 ≤ B) :
    |∑ j ∈ F, m j * v j| ≤ D * B := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right massBound nn)
  rw [sum_mul]
  exact sum_le_sum fun j hj => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (err j hj) (abs_nonneg _)

/-- k is the common multiplier from the test slack to the original row,
usually 2^r. b_i covers omitted terms and boundary comparison errors.
The signs of the rows need not be the signs used to define slack. -/
theorem residual_budget (low : ∀ i < n, -z i ≤ s i)
    (total : (∑ i ∈ range n, s i) ≤ U) (hk : 0 ≤ k)
    (localError : ∀ i < n, |residual L c i| ≤ k * |s i| + b i) :
    (∑ i ∈ range n, |residual L c i|) ≤
      k * (U + 2 * ∑ i ∈ range n, |z i|) + ∑ i ∈ range n, b i := by
  have g := sum_le_sum (s := range n) fun i hi => localError i (mem_range.mp hi)
  rw [sum_add_distrib,← mul_sum] at g
  exact g.trans (add_le_add (mul_le_mul_of_nonneg_left (absolute_slack low total) hk) le_rfl)

theorem controlled_variation (h : Doubling a n) (small : Small L (1/8) n)
    (pivot : Pivot L a (1/2) n) (exactRows : ∀ i < n, residual L a i = 0)
    (low : ∀ i < n, -z i ≤ s i) (total : (∑ i ∈ range n, s i) ≤ U)
    (hk : 0 ≤ k) (localError : ∀ i < n, |residual L c i| ≤ k * |s i| + b i) :
    variation (ratio a c) n ≤
      4 * (k * (U + 2 * ∑ i ∈ range n, |z i|) + ∑ i ∈ range n, b i) :=
  (factor_four h small pivot exactRows c).trans
    (mul_le_mul_of_nonneg_left (residual_budget low total hk localError) (by norm_num))


/-! Quantitative transfer to the initial excess and then to qδ.
Here P is the normalized size of the initial excess subset and σ is
the sign of the final homogeneous entry. The first ratio is just c₀
when a₀ = 1. -/

variable {σ q P δ E : K} {r R : ℕ}

theorem magnitude_sign (ha : a n ≠ 0) (hs : σ * |a n| = a n) : |σ| = 1 := by
  have e := congrArg abs hs
  rw [abs_mul,abs_abs] at e
  exact mul_right_cancel₀ (abs_pos.mpr ha).ne' (by rw [one_mul,e])

theorem anchor_identity (ha : a n ≠ 0) (hs : σ * |a n| = a n)
    (hq : q = 4 * |a n| * 2^(r+R)) :
    (2:K)^r * (2^R / q) = σ * ((1/4) / a n) := by
  have pos : 0 < q := by
    rw [hq]
    exact mul_pos (mul_pos (by norm_num) (abs_pos.mpr ha)) (pow_pos (by norm_num) _)
  rw [← mul_div_assoc,div_eq_iff pos.ne',hq,pow_add]
  calc
    _ = ((1/4:K) / a n * (σ * |a n|)) * 4 * (2^r * 2^R) := by
      rw [hs,div_mul_cancel₀ _ ha]
      ring
    _ = _ := by ring

theorem initial_error (ha : a n ≠ 0) (hs : σ * |a n| = a n)
    (hq : q = 4 * |a n| * 2^(r+R)) (c : ℕ → K) (P : K) :
    |(2:K)^r * (P - 2^R / q)| ≤
      |2^r * P - σ * ratio a c 0| + variation (ratio a c) n + |c n - 1/4| / |a n| := by
  let t := (1/4:K) / a n
  have e : |ratio a c 0 - t| ≤ variation (ratio a c) n + |c n - 1/4| / |a n| := by
    apply (abs_sub_le _ (ratio a c n) _).trans
    rw [abs_sub_comm (ratio a c 0) _]
    refine add_le_add (endpoint _ _) (le_of_eq ?_)
    unfold t
    rw [ratio, ← sub_div,abs_div]
  have b : 2^r * (P - 2^R / q) =
      (2^r * P - σ * ratio a c 0) + σ * (ratio a c 0 - t) := by
    rw [mul_sub,anchor_identity ha hs hq]
    unfold t
    ring
  rw [b,add_assoc]
  apply (abs_add_le _ _).trans
  rw [abs_mul σ,magnitude_sign ha hs,one_mul]
  exact add_le_add le_rfl e

/-- The finite denominator in the lower bound for qδ. The earlier error
budget E refers to the initial excess multiplied by 2^r. -/
def cost (r R : ℕ) (E : K) := 3 * (1 - ((2:K)^R)⁻¹) + E / 2^(r+R)

theorem cost_mul (r R : ℕ) (E : K) :
    (2:K)^(r+R) * cost r R E = 3 * 2^r * (2^R - 1) + E := by
  have nz (m : ℕ) : (2:K)^m ≠ 0 := (pow_pos (by norm_num) _).ne'
  rw [cost,mul_add,mul_div_cancel₀ _ (nz _),pow_add]
  have e : (2:K)^R * (1 - (2^R)⁻¹) = 2^R - 1 := by
    rw [mul_sub,mul_inv_cancel₀ (nz _),mul_one]
  rw [← e]
  ring

/-- Combine the early error and the final halving inequality. -/
theorem edge_lower (hq : 0 < q) (hd : 0 ≤ δ)
    (early : |(2:K)^r * (P - 2^R / q)| ≤ E * δ)
    (halving : P ≤ 3 * (2^R - 1) * δ) :
    1 / cost r R E ≤ q * δ := by
  have pos (m : ℕ) : 0 < (2:K)^m := pow_pos (by norm_num) _
  have g : (2:K)^(r+R) / q ≤ 2^(r+R) * cost r R E * δ := by
    rw [cost_mul,pow_add,mul_div_assoc]
    linarith only [(abs_le.mp early).1, mul_le_mul_of_nonneg_left halving (pos r).le]
  have e := (div_le_iff₀ hq).mp g
  have b : 1 ≤ q * δ * cost r R E := by
    apply le_of_mul_le_mul_left _ (pos (r+R))
    linarith only [e]
  have t : 0 < cost r R E := by
    by_contra! h
    linarith only [b,mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hq.le hd) h]
  exact (div_le_iff₀ t).mpr b


/-- Direct finite form of the lower bound for the edge cost. If the sum of absolute
residuals is at most Bδ, an endpoint error is at most Vδ and the first
signed intersection costs at most Uδ, then this bound uses total cost
U + 4B + V before division by 2^(r+R). -/
theorem quantitative {B V : K}
    (h : Doubling a n) (small : Small L (1/8) n)
    (pivot : Pivot L a (1/2) n) (exactRows : ∀ i < n, residual L a i = 0)
    (rows : (∑ i ∈ range n, |residual L c i|) ≤ B * δ)
    (first : |2^r * P - σ * ratio a c 0| ≤ U * δ)
    (last : |c n - 1/4| ≤ V * δ)
    (hs : σ * |a n| = a n) (hq : q = 4 * |a n| * 2^(r+R))
    (hd : 0 ≤ δ) (halving : P ≤ 3 * (2^R - 1) * δ) :
    |(2:K)^r * (P - 2^R / q)| ≤ (U + 4*B + V) * δ ∧
      1 / cost r R (U + 4*B + V) ≤ q * δ := by
  have ho := h.pos n le_rfl
  have hp : 0 < q := by
    rw [hq]
    exact mul_pos (mul_pos (by norm_num) ho) (pow_pos (by norm_num) _)
  have v := factor_four h small pivot exactRows c
  have e := initial_error (abs_pos.mp ho) hs hq c P
  have t := div_le_self (abs_nonneg (c n - 1/4)) (h.lower n le_rfl)
  have b : |(2:K)^r * (P - 2^R / q)| ≤ (U + 4*B + V) * δ := by
    linarith only [e,v,t,rows,first,last]
  exact ⟨b,edge_lower hp hd b halving⟩

end Theory.ColorStability
