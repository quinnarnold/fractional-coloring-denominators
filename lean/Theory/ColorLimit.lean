module
public import Theory.ColorPrice
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# One graph at each sufficiently large order, with the limiting price

We first bound the normalized price error using only the integer
budgets of the compiled construction. The rate is uniform in all
choices from that construction at the same order.
-/

@[expose] public section
noncomputable section
namespace Theory.ColorLimit

open ColorPrice ColorScale ColorPadding ColorBuild ColorInverse ColorFamilies
  ColorControls ColorControls.Moments ColorControls.Controls
  ColorValue GraphEdge Filter Topology

variable {r m k R n t : ℕ} {z : ℚ}

/-- All constants in this estimate depend only on the number of axes. -/
def factor (r : ℕ) := 1 + priceLoss r 1 1

theorem pieces (r : ℕ) : 0 ≤ firstLoss r ∧ 0 ≤ lastLoss r ∧ 0 ≤ rowFactor r := by
  unfold firstLoss lastLoss rowFactor loss
  constructor
  · exact add_nonneg (reading_nonneg r) (by positivity)
  constructor
  · exact add_nonneg (reading_nonneg r) (by positivity)
  exact add_nonneg (by positivity) (row_nonneg r)

theorem loss_pos (r m k : ℕ) : 0 ≤ priceLoss r m k := by
  obtain ⟨f,l,h⟩ := pieces r
  unfold priceLoss
  positivity

theorem factor_ge (r : ℕ) : 1 ≤ factor r :=
  le_add_of_nonneg_right (loss_pos r 1 1)

theorem loss_le (r k : ℕ) (hm : 1 ≤ m) :
    priceLoss r m k ≤ factor r * m * k := by
  obtain ⟨f,l,h⟩ := pieces r
  have h' : (1:ℚ) ≤ m := by exact_mod_cast hm
  have e := mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (add_nonneg f l) h') (Nat.cast_nonneg (α := ℚ) k)
  unfold factor priceLoss
  simp only [Nat.cast_one]
  linarith only [e,mul_nonneg (Nat.cast_nonneg (α := ℚ) m) (Nat.cast_nonneg k)]

theorem interval {u E : ℚ} (hu : 0 < u) (half : u ≤ 1/2)
    (nn : 0 ≤ E) (low : 1/(3*(1-u)+E) ≤ z) (high : z ≤ 1/(3*(1-u))) :
    1/3-E ≤ z ∧ z ≤ 1/3+u := by
  have base : 0 < 3*(1-u) := by linarith
  constructor
  · apply le_trans _ low
    rw [le_div_iff₀ (by linarith only [base,nn] : 0 < 3*(1-u)+E)]
    nlinarith only [hu,nn,mul_nonneg base.le nn,sq_nonneg E]
  apply high.trans
  rw [div_le_iff₀ base]
  nlinarith only [hu,half]


theorem band_abs (hr : 0 < R) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (b : Band r R m k z) : |z - 1/3| ≤ factor r * m * k / 2^R := by
  have hp : (2:ℚ) ≤ 2^R :=
    (pow_one _).symm.le.trans (pow_le_pow_right₀ (by norm_num) hr)
  have half : ((2:ℚ)^R)⁻¹ ≤ 1/2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hp
  obtain ⟨lo,hi⟩ := interval (by positivity) half
    (div_nonneg (loss_pos r m k) (by positivity)) b.low b.high
  have him : (1:ℚ) ≤ m := by exact_mod_cast hm
  have hik : (1:ℚ) ≤ k := by exact_mod_cast hk
  have h1 : 1 ≤ factor r * m * k := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (factor_ge r) him) hik
  have l := div_le_div₀ (zero_le_one.trans h1) (loss_le r k hm)
    (by positivity : (0:ℚ) < 2^R)
    (pow_le_pow_right₀ (show (1:ℚ) ≤ 2 by norm_num) (Nat.le_add_left R r))
  have h := div_le_div_of_nonneg_right h1 (by positivity : (0:ℚ) ≤ 2^R)
  rw [one_div] at h
  rw [abs_le]
  constructor <;> linarith only [lo,hi,l,h]

def constant (r : ℕ) := factor r * (2 * (base r:ℚ)^2)

theorem rate (x : Stage r) (hr : 2 ≤ r) (paid : total x ≤ k) (h : Fits x n k)
    (b : Band r (depth x.gs) x.m k z) :
    |z - 1/3| ≤ constant r / (x.s:ℚ)^2 := by
  have pos : 0 < r := by omega
  have hs : (0:ℚ) < x.s := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) x.large)
  have hmk : x.m * k * x.s^2 ≤ 2 * (base r)^2 * 2^depth x.gs := by
    rw [mul_assoc]
    apply le_trans (Nat.mul_le_mul_left _ h.spare)
    rw [← sq]
    exact x.lower_depth pos
  have hq : (x.m:ℚ) * k * (x.s:ℚ)^2 ≤ 2 * (base r:ℚ)^2 * 2^depth x.gs := by
    exact_mod_cast hmk
  have bound := mul_le_mul_of_nonneg_left hq (zero_le_one.trans (factor_ge r))
  apply (band_abs (x.conn.depth_pos pos) x.m_pos (by unfold total at paid; omega) b).trans
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  unfold constant
  linarith only [bound]


/-- The integer form avoids extracting roots from large natural
numbers. Both sides record the exponential losses explicitly. -/
def size (r n d : ℕ) : Prop :=
  2^n*d^2 ≤ n^n ∧ n^n ≤ 2^(exponentLoss r*n) * d^2

def Witness (r t n : ℕ) (p : ℝ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G : V → V → Prop) (u v : V) (k q a b : ℕ),
    Fintype.card V = n ∧ Result G u v q ∧ Covers G u v k ∧ k^t ≤ n ∧
    Inserted (AddEdge G u v) q a b ∧ size r n q ∧ size r n b ∧
    p = (q:ℝ)*((a:ℝ)/b-3)


theorem finite (hr : 2 ≤ r) (ht : 2*t ≤ r) :
    ∃ n₀, ∀ n ≥ n₀, ∃ (s : ℕ) (p : ℝ), 4 ≤ s ∧ n < volume r (topLevel s) ∧
      |p - 1/3| ≤ (constant r : ℝ) / (s:ℝ)^2 ∧ Witness r t n p := by
  obtain ⟨n₀,j⟩ := plenty hr total_light 4
  refine ⟨n₀+4,fun n hn => ?_⟩
  obtain ⟨x,k,hs,paid,h⟩ := j n (by omega)
  obtain ⟨V,inst,G,u,v,a,b,order,H,C,L,B⟩ := assemble x hr paid h.tests
  have bd := rate x hr paid h B
  unfold value at bd
  have ge : q x.gs x.A ≤ b := by
    have := H.large
    have := L.denominator
    omega
  refine ⟨x.s,(q x.gs x.A:ℝ)*((a:ℝ)/b-3),hs,h.order ▸ x.high,?_,
    V,inst,G,u,v,k,_,a,b,order,H,C,h.cover t ht,L,⟨?_,h.power.nat⟩,⟨?_,?_⟩,rfl⟩
  · have transfer := (Rat.cast_le (K := ℝ)).mpr bd
    push_cast at transfer
    exact transfer
  · apply exponential_upper (by omega)
    rw [← order]; exact H.old_bound
  · apply exponential_upper (by omega)
    rw [← order]; exact L.bound
  exact h.power.nat.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ge 2))


def Rate (r t : ℕ) (θ E : ℝ) :=
  ∃ n₀, ∀ n ≥ n₀, ∃ (s : ℕ) (p : ℝ), 4 ≤ s ∧ n < volume r (topLevel s) ∧
    |p - θ| ≤ E / (s:ℝ)^2 ∧ Witness r t n p

/-- Select a single sequence of prices, each witnessed by an actual
pair of the specified order after a fixed initial segment. -/
theorem choose_limit {θ E : ℝ} (bound : Rate r t θ E) :
    ∃ p : ℕ → ℝ, Tendsto p atTop (𝓝 θ) ∧ ∀ᶠ n in atTop, Witness r t n (p n) := by
  obtain ⟨n₀,h⟩ := bound
  have pick (n : ℕ) : ∃ p : ℝ, n₀ ≤ n → ∃ s : ℕ, 4 ≤ s ∧ n < volume r (topLevel s) ∧
      |p - θ| ≤ E / (s:ℝ)^2 ∧ Witness r t n p := by
    by_cases hn : n₀ ≤ n
    · obtain ⟨s,p,b⟩ := h n hn
      exact ⟨p,fun _ => ⟨s,b⟩⟩
    exact ⟨0,fun e => (hn e).elim⟩
  choose p hp using pick
  refine ⟨p, Metric.tendsto_nhds.mpr ?_, ?_⟩
  · intro ε he
    obtain ⟨a,ha⟩ := exists_nat_gt (E / ε)
    filter_upwards [eventually_ge_atTop n₀,eventually_ge_atTop (volume r (topLevel a))]
      with n hn hna
    obtain ⟨s,large,high,bd,_⟩ := hp n hn
    have alt : a < s := by
      by_contra! le
      exact (not_lt_of_ge (le_trans (vol_mono r (show topLevel s ≤ topLevel a by
        unfold topLevel; omega)) hna)) high
    have hs : (1:ℝ) ≤ s := Nat.one_le_cast.mpr (by omega)
    have hs' := lt_of_lt_of_le (Nat.cast_lt.mpr alt : (a:ℝ) < s)
      (le_self_pow₀ hs (by decide : (2:ℕ) ≠ 0))
    rw [Real.dist_eq]
    apply lt_of_le_of_lt bd
    rw [div_lt_iff₀ (pow_pos (zero_lt_one.trans_le hs) _),mul_comm]
    exact (div_lt_iff₀ he).mp (ha.trans hs')
  filter_upwards [eventually_ge_atTop n₀] with n hn
  obtain ⟨_,_,_,_,w⟩ := hp n hn
  exact w

theorem limit (hr : 2 ≤ r) (ht : 2*t ≤ r) :
    ∃ p : ℕ → ℝ, Tendsto p atTop (𝓝 (1/3)) ∧ ∀ᶠ n in atTop, Witness r t n (p n) :=
  choose_limit (E := constant r) (finite hr ht)

theorem cover_bound {ε : ℝ} (he : 0 < ε) (ht : 1/ε < t) (hn : 1 ≤ n)
    (h : k^t ≤ n) : (k:ℝ) ≤ (n:ℝ)^ε := by
  have pos : (0:ℝ) < t := (by positivity : (0:ℝ) < 1/ε).trans ht
  have one : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  have prod : 1 ≤ ε * t := by rw [mul_comm]; exact ((div_lt_iff₀ he).mp ht).le
  apply (Real.rpow_le_rpow_iff (by positivity) (by positivity) pos).mp
  rw [← Real.rpow_mul (Nat.cast_nonneg n), Real.rpow_natCast]
  apply le_trans _ (Real.rpow_le_rpow_of_exponent_le one prod)
  rw [Real.rpow_one]
  exact_mod_cast h

theorem period_bound {d : ℕ} (h : size r n d) :
    (n:ℝ)^((n:ℝ)/2) ≤ (2:ℝ)^(exponentLoss r*n)*d := by
  apply (Real.rpow_le_rpow_iff (by positivity) (by positivity)
    (show (0:ℝ) < ((2:ℕ):ℝ) by norm_num)).mp
  rw [← Real.rpow_mul (Nat.cast_nonneg n),Nat.cast_ofNat,div_mul_cancel₀ _ (by norm_num),
    Real.rpow_natCast,Real.rpow_two,mul_pow]
  have b : (n:ℝ)^n ≤ (2:ℝ)^(exponentLoss r*n)*(d:ℝ)^2 := by exact_mod_cast h.2
  exact b.trans (mul_le_mul_of_nonneg_right
    (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide)) (sq_nonneg _))

theorem denominator {V : Type} [Fintype V] {G : V → V → Prop} {d a b : ℕ}
    (h : Inserted G d a b) : (d:ℝ) ≤ b * ((d:ℝ)*((a:ℝ)/b-3)) := by
  have hp : (0:ℝ) < b := Nat.cast_pos.mpr h.value.1
  have step : (3:ℝ)*b + 1 ≤ a := by exact_mod_cast Nat.succ_le_of_lt h.strict
  have mul := mul_le_mul_of_nonneg_left step (Nat.cast_nonneg (α := ℝ) d)
  field_simp
  linarith only [mul]


theorem with_cover {ε θ : ℝ} (he : 0 < ε)
    (limiting : ∀ {r t : ℕ}, 2 ≤ r → 2*t ≤ r →
      ∃ p : ℕ → ℝ, Tendsto p atTop (𝓝 θ) ∧ ∀ᶠ n in atTop, Witness r t n (p n)) :
    ∃ (C : ℕ) (p : ℕ → ℝ), Tendsto p atTop (𝓝 θ) ∧
      ∀ᶠ n in atTop, ∃ (V : Type) (_ : Fintype V) (G : V → V → Prop)
        (u v : V) (k q a b : ℕ),
        Fintype.card V = n ∧ Result G u v q ∧ Covers G u v k ∧ (k:ℝ) ≤ (n:ℝ)^ε ∧
        (n:ℝ)^((n:ℝ)/2) ≤ (2:ℝ)^(C*n)*q ∧ Inserted (AddEdge G u v) q a b ∧
        p n = (q:ℝ)*((a:ℝ)/b-3) ∧ (q:ℝ) ≤ b * p n := by
  obtain ⟨t,ht⟩ := exists_nat_gt (1/ε)
  let r := 2*t + 2
  obtain ⟨p,lim,event⟩ := limiting (r := r) (t := t) (by unfold r; omega) (by unfold r; omega)
  refine ⟨exponentLoss r,p,lim,?_⟩
  filter_upwards [event,eventually_ge_atTop 1] with n w hn
  obtain ⟨V,inst,G,u,v,k,q,a,b,order,H,cover,cap,L,s,_,eq⟩ := w
  refine ⟨V,inst,G,u,v,k,q,a,b,order,H,cover,cover_bound he ht hn cap,period_bound s,L,eq,?_⟩
  rw [eq]
  exact denominator L

/-- The graph pair including the limiting price. The lower period bound
has been multiplied through by its exponential denominator. The
last inequality gives the asymptotic lower bound for b as well. -/
theorem theorem_one {ε : ℝ} (he : 0 < ε) :
    ∃ (C : ℕ) (p : ℕ → ℝ), Tendsto p atTop (𝓝 (1/3)) ∧
      ∀ᶠ n in atTop, ∃ (V : Type) (_ : Fintype V) (G : V → V → Prop)
        (u v : V) (k q a b : ℕ),
        Fintype.card V = n ∧ Result G u v q ∧ Covers G u v k ∧ (k:ℝ) ≤ (n:ℝ)^ε ∧
        (n:ℝ)^((n:ℝ)/2) ≤ (2:ℝ)^(C*n)*q ∧ Inserted (AddEdge G u v) q a b ∧
        p n = (q:ℝ)*((a:ℝ)/b-3) ∧ (q:ℝ) ≤ b * p n :=
  with_cover he limit

end Theory.ColorLimit
end
end
