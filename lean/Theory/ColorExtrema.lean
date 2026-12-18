module
public import Theory.ColorPrice
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
/-!
# The two extrema in the fractional coloring corollary

We work with all simple graphs on Fin n and use the real independent-set
covering program to define each attainable quantity. A relabeling step
transports both invariants from arbitrary finite vertex types.
-/

@[expose] public section
noncomputable section
namespace Theory.ColorExtrema

open Theory.GraphEdge Theory.ColorLP Theory.ColorDeterminant Filter Real

open scoped Topology

variable {V W : Type} {G : V → V → Prop} {H : W → W → Prop} {a b n k t d : ℕ}

theorem transport (e : V ≃ W) (h : ∀ x y, H (e x) (e y) ↔ G x y)
    {F : V → Finset ℕ} (f : Colouring G k t F) :
    Colouring H k t (F ∘ e.symm) := by
  refine ⟨fun w => f.1 _, fun w => f.2.1 _,fun i j adj => f.2.2 _ _ ?_⟩
  apply (h _ _).mp
  simpa only [e.apply_symm_apply] using adj

theorem transport_back (e : V ≃ W) (h : ∀ x y, H (e x) (e y) ↔ G x y)
    {F : W → Finset ℕ} (f : Colouring H k t F) :
    Colouring G k t (F ∘ e) :=
  ⟨fun _ => f.1 _,fun _ => f.2.1 _,fun i j adj => f.2.2 _ _ ((h i j).mpr adj)⟩

theorem relabel [Fintype V] [Fintype W] (e : V ≃ W)
    (h : ∀ x y, H (e x) (e y) ↔ G x y) (m : Minimum G a b) :
    Minimum H a b ∧ Multiplicities H a b = Multiplicities G a b := by
  obtain ⟨hb,lower,k,t,F,ht,hF,eq⟩ := minimum_iff_optimal.mp m
  refine ⟨minimum_iff_optimal.mpr ⟨hb,?_,k,t,_,ht,transport e h hF,eq⟩,?_⟩
  · intro j s f hs hf
    exact lower hs (transport_back e h hf)
  · ext u
    constructor
    · rintro ⟨hu,l,g,hg,eqg⟩
      exact ⟨hu,l,_,transport_back e h hg,eqg⟩
    · rintro ⟨hu,l,g,hg,eqg⟩
      exact ⟨hu,l,_,transport e h hg,eqg⟩

theorem labeled [Fintype V] (card : Fintype.card V = n)
    (symm : ∀ {x y}, G x y → G y x) (irr : ∀ x, ¬ G x x) (m : Minimum G a b) :
    ∃ J : SimpleGraph (Fin n), Minimum J.Adj a b ∧
      Multiplicities J.Adj a b = Multiplicities G a b := by
  let e := Fintype.equivFinOfCardEq card
  let J : SimpleGraph (Fin n) := ⟨fun x y => G (e.symm x) (e.symm y),
    ⟨fun _ _ => symm⟩,⟨fun _ => irr _⟩⟩
  refine ⟨J,relabel e ?_ m⟩
  intro x y
  change G (e.symm (e x)) (e.symm (e y)) ↔ G x y
  simp

inductive Quantity where
  | denominator
  | multiplicity

/-- In the first set the optimum a/d must be in lowest terms. In
the second set the optimum is three and d is the least feasible period. -/
def possible (i : Quantity) (n : ℕ) : Set ℕ := {d | ∃ J : SimpleGraph (Fin n),
    match i with
    | .denominator => ∃ a, Minimum J.Adj a d ∧ Nat.Coprime a d
    | .multiplicity => Minimum J.Adj 3 1 ∧ IsLeast (Multiplicities J.Adj 3 1) d}

def maximum (i : Quantity) (n : ℕ) := sSup (possible i n)

variable {i : Quantity}

theorem bounded (h : d ∈ possible i n) : 0 < d ∧ Bound n d := by
  cases i with
  | denominator =>
    obtain ⟨J,a,m,c⟩ := h
    exact ⟨m.1,by simpa using reduced_bound (minimum_iff_optimal.mp m) c⟩
  | multiplicity =>
    obtain ⟨J,m,l⟩ := h
    obtain ⟨w,hw,lim,_⟩ := least_multiplicity m
    rw [hw.unique l,Fintype.card_fin] at lim
    exact ⟨l.1.1,lim⟩

theorem greatest (h : (possible i n).Nonempty) :
    IsGreatest (possible i n) (maximum i n) := by
  have cap : BddAbove (possible i n) := ⟨(n+1)^(n+1),fun _ hd => (bounded hd).2.capped⟩
  exact ⟨Nat.sSup_mem h cap,fun _ hd => le_csSup cap hd⟩

theorem value_maximum (n : ℕ) :
    IsGreatest (possible .denominator n) (maximum .denominator n) := by
  let J : SimpleGraph (Fin n) := ⊥
  obtain ⟨a,b,c,m⟩ := ColorValue.reduced_minimum (G := J.Adj) (fun v => J.loopless.irrefl v)
  exact greatest ⟨b,J,a,m,c⟩

/-- Nonemptiness already holds at order three. The residue classes
modulo three give a complete tripartite graph with a triangle. -/
theorem period_maximum (hn : 3 ≤ n) :
    IsGreatest (possible .multiplicity n) (maximum .multiplicity n) := by
  let J : SimpleGraph (Fin n) := ⟨fun x y => x.val % 3 ≠ y.val % 3,
    ⟨fun _ _ h => h.symm⟩,⟨fun _ h => h rfl⟩⟩
  have tri : ∃ x y z, J.Adj x y ∧ J.Adj y z ∧ J.Adj x z :=
    ⟨⟨0,by omega⟩,⟨1,by omega⟩,⟨2,by omega⟩,
      (by decide : (0:ℕ) ≠ 1),(by decide : (1:ℕ) ≠ 2),(by decide : (0:ℕ) ≠ 2)⟩
  have color : Colouring J.Adj (3*1) 1 (fun x => {x.val % 3}) := by
    refine ⟨fun v => ?_,fun _ => Finset.card_singleton _,fun v w h => ?_⟩
    · exact Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr (Nat.mod_lt _ (by decide)))
    · exact Finset.disjoint_singleton.mpr h
  have m := ColorValue.old_minimum (by decide) (fun p => ColorPrice.triangle tri p) color
  obtain ⟨d,least,_⟩ := least_multiplicity m
  exact greatest ⟨d,J,m,least⟩

theorem extrema :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ i : Quantity,
      IsGreatest (possible i n) (maximum i n) ∧
      0 < maximum i n ∧ Bound n (maximum i n) ∧
      2^n * maximum i n ^ 2 ≤ n^n ∧ n^n ≤ 2^(C*n) * maximum i n ^ 2 := by
  obtain ⟨n₀,h⟩ := ColorScale.denominators (r := 2) (t := 1) le_rfl le_rfl
  refine ⟨ColorPadding.exponentLoss 2,?_⟩
  filter_upwards [eventually_ge_atTop n₀,eventually_ge_atTop 4] with n hn large
  obtain ⟨V,_,G,u,v,k,q,a,b,card,R,_,_,old,l,c,new,_,Q,B⟩ := h n hn
  intro i
  have ex : ∃ d ∈ possible i n, n^n ≤ 2^(ColorPadding.exponentLoss 2*n) * d^2 := by
    cases i with
    | denominator =>
      obtain ⟨J,m,_⟩ := labeled (G := AddEdge G u v) card R.new_symmetric R.new_loopless new
      exact ⟨b,⟨J,a,m,c⟩,B.1⟩
    | multiplicity =>
      obtain ⟨J,m,hm⟩ := labeled (G := G) card R.symmetric R.loopless old
      exact ⟨q,⟨J,m,hm.symm ▸ l⟩,Q.1⟩
  obtain ⟨d,hd,lo⟩ := ex
  have top := greatest ⟨d,hd⟩
  obtain ⟨pos,bound⟩ := bounded top.1
  exact ⟨top,pos,bound,ColorScale.exponential_upper large bound,
    lo.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (top.2 hd) 2))⟩


/-- Taking logarithms of the two integer estimates keeps both linear terms. -/
theorem take_logs {C : ℕ} (hn : 0 < n) (hd : 0 < d)
    (upper : 2^n*d^2 ≤ n^n) (lower : n^n ≤ 2^(C*n)*d^2) :
    n * log 2 + 2*log d ≤ n * log n ∧
    n * log n ≤ (C:ℝ)*n*log 2 + 2*log d := by
  have up : (2:ℝ)^n*(d:ℝ)^2 ≤ (n:ℝ)^n := by exact_mod_cast upper
  have lo : (n:ℝ)^n ≤ (2:ℝ)^(C*n)*(d:ℝ)^2 := by exact_mod_cast lower
  have h₁ := log_le_log (by positivity) up
  have h₂ := log_le_log (by positivity) lo
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow] at h₁ h₂
  push_cast at h₁ h₂
  exact ⟨h₁,h₂⟩

/-- The bordering argument gives the sharper upper loss
n log 2 − (1 + log (n+1))/2 even before using a reduced denominator. -/
theorem sharp {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (h : Bound n d) :
    2*n*log 2 + 2*log d ≤ n*log n + log ((n:ℝ)+1) + 1 := by
  have up : (2:ℝ)^(2*n)*(d:ℝ)^2 ≤ ((n:ℝ)+1)^(n+1) := by
    unfold Bound at h
    exact_mod_cast h
  have h₁ := log_le_log (by positivity) up
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow] at h₁
  push_cast at h₁
  have pn : (0:ℝ) < n := by positivity
  have x := log_le_sub_one_of_pos (by positivity : 0 < ((n:ℝ)+1)/n)
  rw [log_div (by positivity) pn.ne'] at x
  have y := mul_le_mul_of_nonneg_left x pn.le
  rw [mul_sub,mul_sub,mul_div_cancel₀ _ pn.ne'] at y
  linarith only [h₁,y]

def bits (d : ℕ) : ℝ := log d / log 2

/-- Both maxima grow as n^(n/2) times 2^(-Θ(n)). We include the
explicit one-sided remainder from the determinant argument. -/
theorem corollary :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ i : Quantity,
      IsGreatest (possible i n) (maximum i n) ∧
      n * bits n / 2 - C * (n:ℝ) / 2 ≤ bits (maximum i n) ∧
      bits (maximum i n) ≤ n * bits n / 2 - (n:ℝ) / 2 ∧
      bits (maximum i n) ≤ n * bits n / 2 - n + (bits (n+1) + 1/log 2)/2 := by
  obtain ⟨C,event⟩ := extrema
  refine ⟨C,?_⟩
  filter_upwards [event,eventually_ge_atTop 1] with n hn h
  intro i
  obtain ⟨greatest,hd,bound,up,lo⟩ := hn i
  obtain ⟨hu,hl⟩ := take_logs h hd up lo
  have p := sharp h hd bound
  have lt : 0 < log 2 := log_pos (by norm_num)
  refine ⟨greatest,?_,?_,?_⟩ <;> unfold bits <;> push_cast <;> field_simp
  · linarith only [hl]
  · linarith only [hu]
  · linarith only [p]

/-- In particular both extremal log growth coefficients are 1/2. -/
theorem leading (i : Quantity) :
    Tendsto (fun n : ℕ => log (maximum i n) / ((n:ℝ) * log n))
      atTop (𝓝 (1/2)) := by
  obtain ⟨C,event⟩ := extrema
  have hl : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hz : Tendsto (fun n : ℕ => ((C:ℝ)*log 2/2)/log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hl
  have hb : Tendsto (fun n : ℕ => 1/2 - ((C:ℝ)*log 2/2)/log n) atTop (𝓝 (1/2)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1/2:ℝ))).sub hz
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hb tendsto_const_nhds
  · filter_upwards [event,eventually_ge_atTop 2] with n hn large
    obtain ⟨_,hd,_,up,lo⟩ := hn i
    have pn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have pl : 0 < log n := log_pos (by exact_mod_cast (show 1 < n from large))
    have h := (take_logs (by omega) hd up lo).2
    field_simp
    linarith only [h]
  · filter_upwards [event,eventually_ge_atTop 2] with n hn large
    obtain ⟨_,hd,_,up,lo⟩ := hn i
    have pn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have pl : 0 < log n := log_pos (by exact_mod_cast (show 1 < n from large))
    have h := (take_logs (by omega) hd up lo).1
    have nonneg := mul_nonneg pn.le (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    field_simp
    linarith only [h,nonneg]

end Theory.ColorExtrema
end
end
