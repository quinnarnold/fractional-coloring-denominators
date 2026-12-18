module
public import Theory.ColorBuild
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integer budgets for the graphs at every sufficiently large order

The scale s controls both the number of bits needed for a score and
the degree of the polynomial bound for the control count. The number
of parts per axis is at most 2^(2*s+1). Only one factor of this size
is permitted in the budget. All other factors are bounded by powers
of s with exponents depending on the number r of axes alone.
-/

@[expose] public section
noncomputable section
namespace Theory.ColorScale

open Theory.ColorFamilies Theory.ColorInverse Theory.ColorBuild
  Theory.ColorPadding

variable {r d n s t : ℕ} {A : ℤ} {gs : List (Frame r)}

structure Stage (r : ℕ) where
  n : ℕ
  s : ℕ
  gs : List (Frame r)
  A : ℤ
  large : 4 ≤ s
  low : volume r (2*s) ≤ n
  high : n < volume r (topLevel s)
  levels : Digits r s (topLevel s) (slots s n) (gs.map Frame.height)
  conn : Connected r gs 1 A
  nz : A ≠ 0
  eff : ∀ g ∈ gs, g.Efficient
  steps : mass r (gs.map Frame.height) ≤ 2*count gs ∧ count gs ≤ mass r (gs.map Frame.height)

namespace Stage

variable (x : Stage r)

def H := 2*x.s+1
def m := mass r (x.gs.map Frame.height)
def T := testCount r (x.gs.map Frame.height)
def level := 2^x.H

theorem heights (g : Frame r) (h : g ∈ x.gs) : x.s ≤ g.height ∧ g.height ≤ x.H := by
  have a := x.levels.widths _ (List.mem_map_of_mem h)
  exact ⟨a.1,Nat.le_of_lt_succ a.2⟩

theorem fits : x.m ≤ x.n := x.levels.fits.trans (Nat.sub_le _ _)

theorem top_le : 2^topWidth x.gs ≤ x.m := by
  obtain ⟨g,hg,eq⟩ := x.conn.span
  rw [← eq,← Frame.size,g.size_eq]
  exact List.single_le_sum (fun _ _ => Nat.zero_le _) _
    (List.mem_map_of_mem (List.mem_map_of_mem hg))

theorem top_lt : x.m < base r * 2^topWidth x.gs := by
  obtain ⟨h,hh,lt⟩ := x.levels.top (by simp [x.conn.nonempty])
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hh
  rw [← g.size_eq,Frame.size] at lt
  exact lt.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (width_le hg)))

theorem m_pos : 0 < x.m := lt_of_lt_of_le (Nat.pow_pos (by decide)) x.top_le

theorem range_bits : count x.gs < 2^bits x.gs ∧ 2^bits x.gs ≤ 2*count x.gs := by
  have pos : 1 < count x.gs + 1 := by
    have h : x.m ≤ 2*count x.gs := x.steps.1
    have := x.m_pos
    omega
  have h := Nat.pow_pred_clog_lt_self 2 pos
  have hp := Nat.clog_pos (by decide : 1 < 2) pos
  refine ⟨space _,?_⟩
  rw [ColorInverse.bits,← Nat.pow_sub_mul_pow 2 hp,pow_one,Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.le_of_lt_succ h)

theorem height_bound : topWidth x.gs ≤ x.H*r := by
  obtain ⟨g,hg,eq⟩ := x.conn.span
  rw [← eq,Frame.width]
  exact Nat.mul_le_mul_right _ (x.heights g hg).2

theorem bit_bound : bits x.gs ≤ r * topLevel x.s := by
  have c : count x.gs ≤ x.m := x.steps.2
  have a := (c.trans x.fits).trans_lt x.high
  rw [vol,base,← pow_mul] at a
  exact Nat.clog_le_of_le_pow a

theorem depth_mass (hr : 0 < r) : base r * 2^depth x.gs = 2^topWidth x.gs * 2^bits x.gs := by
  rw [base,← pow_add,← pow_add,x.conn.depth_eq hr]

theorem lower_depth (hr : 0 < r) :
    x.m^2 ≤ 2 * (base r)^2 * 2^depth x.gs := by
  have a : x.m ≤ 2*2^bits x.gs :=
    x.steps.1.trans (Nat.mul_le_mul_left _ x.range_bits.1.le)
  calc
    x.m^2 ≤ (base r * 2^topWidth x.gs) * (2*2^bits x.gs) :=
      (sq x.m).le.trans (Nat.mul_le_mul x.top_lt.le a)
    _ = 2 * base r * (2^topWidth x.gs * 2^bits x.gs) := by ring
    _ = _ := by rw [← x.depth_mass hr]; ring

theorem upper_depth (hr : 0 < r) :
    base r * 2^depth x.gs ≤ 2*x.m^2 := by
  rw [x.depth_mass hr]
  refine (Nat.mul_le_mul x.top_le (x.range_bits.2.trans
    (Nat.mul_le_mul_left 2 x.steps.2))).trans_eq ?_
  unfold m
  ring

end Stage

/-- Bounded by a fixed power of the scale, uniformly over every
admissible list of frames. The exponent may depend on r. -/
def Small (f : Stage r → ℕ) := ∃ d : ℕ, ∀ x, f x ≤ x.s^d

namespace Small

variable {f g : Stage r → ℕ}

theorem mono (h : Small f) (le : ∀ x, g x ≤ f x) : Small g := by
  obtain ⟨d,v⟩ := h
  exact ⟨d,fun x => (le x).trans (v x)⟩

theorem const (a : ℕ) : Small (fun _ : Stage r => a) := by
  refine ⟨a,fun x => (Nat.lt_two_pow_self).le.trans ?_⟩
  exact Nat.pow_le_pow_left (le_trans (by decide) x.large) _

theorem scale : Small (fun x : Stage r => x.s) := ⟨1,fun _ => le_of_eq (pow_one _).symm⟩

theorem add (h : Small f) (k : Small g) : Small (fun x => f x + g x) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  refine ⟨a+b+1,fun x => ?_⟩
  have p := x.large
  have ha' := (ha x).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
  have hb' := (hb x).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
  rw [pow_succ' _ (a+b)]
  exact (Nat.add_le_add ha' hb').trans (by
    rw [← two_mul]; exact Nat.mul_le_mul_right _ (by omega))

theorem mul (h : Small f) (k : Small g) : Small (fun x => f x * g x) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  exact ⟨a+b,fun x => by rw [pow_add]; exact Nat.mul_le_mul (ha x) (hb x)⟩

theorem pow (h : Small f) (k : ℕ) : Small (fun x => f x ^ k) := by
  obtain ⟨a,ha⟩ := h
  exact ⟨a*k,fun x => by rw [pow_mul]; exact Nat.pow_le_pow_left (ha x) _⟩

end Small

namespace Stage

theorem smallH : Small (fun x : Stage r => x.H) :=
  ((Small.const 2).mul Small.scale).add (Small.const 1)

theorem smallTop : Small (fun x : Stage r => topLevel x.s) :=
  ((Small.const 2).mul Small.scale).add (Small.const 2)

theorem smallLength : Small (fun x : Stage r => x.gs.length) :=
  (smallTop.mul (Small.const (base r))).mono fun x => by
    simpa only [List.length_map] using x.levels.len

theorem smallBits : Small (fun x : Stage r => bits x.gs) :=
  ((Small.const r).mul smallTop).mono fun x => x.bit_bound

theorem smallDepth : Small (fun x : Stage r => depth x.gs) :=
  ((smallH.mul (Small.const r)).add smallBits).mono fun x =>
    (Nat.sub_le _ _).trans (Nat.add_le_add x.height_bound le_rfl)

theorem keys_one (x : Stage r) (g : Frame r) (hg : g ∈ x.gs) :
    g.plan.keys.length ≤ x.H^(polyDeg r) := by
  have hh := x.heights g hg
  have hs := x.large
  rw [g.plan.keys_length]
  exact (x.eff g hg).2.2.trans <|
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega : 0 < g.height))).trans <|
      (poly_monomial (by omega : 2 ≤ g.height) r).trans (Nat.pow_le_pow_left hh.2 _)

theorem smallKeys : Small (fun x : Stage r => ColorScores.keyCount x.gs) := by
  apply (smallLength.mul (smallH.pow (polyDeg r))).mono
  intro x
  suffices ∀ l : List (Frame r), (∀ g ∈ l, g ∈ x.gs) →
      ColorScores.keyCount l ≤ l.length * x.H^(polyDeg r) from this x.gs (fun _ h => h)
  intro l
  induction l with
  | nil => simp [ColorScores.keyCount]
  | cons g l ih =>
    intro incl
    rw [List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]
    exact Nat.add_le_add (x.keys_one g (incl g List.mem_cons_self))
      (ih fun d hd => incl d (List.mem_cons_of_mem g hd))

end Stage

/-- At most one factor for the longest list of parts on one axis. -/
def Light (f : Stage r → ℕ) := ∃ g, Small g ∧ ∀ x, f x ≤ g x * x.level

variable {f g : Stage r → ℕ}

theorem Small.light (h : Small f) : Light f :=
  ⟨f,h,fun _ => Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 2))⟩

theorem Small.sub (h : Small f) (g : Stage r → ℕ) :
    Small (fun x => f x - g x) := h.mono (fun _ => Nat.sub_le _ _)

theorem Light.mono (h : Light f) (le : ∀ x, g x ≤ f x) : Light g := by
  obtain ⟨u,k,c⟩ := h
  exact ⟨u,k,fun x => (le x).trans (c x)⟩

theorem Light.add (h : Light f) (k : Light g) : Light (fun x => f x + g x) := by
  obtain ⟨u,a,c⟩ := h
  obtain ⟨v,b,d⟩ := k
  exact ⟨_,a.add b,fun x => by rw [Nat.add_mul]; exact Nat.add_le_add (c x) (d x)⟩

theorem Light.allowance (h : Light f) : ∃ d, ∀ x, f x ≤ ColorPadding.allowance d x.s := by
  obtain ⟨u,⟨d,h⟩,v⟩ := h
  exact ⟨d,fun x => (v x).trans (Nat.mul_le_mul_right _ (h x))⟩

open Stage

theorem axes : Light (fun x : Stage r => x.gs.length * (r * (2^x.H * 13))) := by
  refine ⟨_,smallLength.mul (Small.const (r*13)),fun x => le_of_eq ?_⟩
  unfold level
  ring

theorem scores : Small (fun x : Stage r => ColorScores.Cost r x.gs (bits x.gs)) := by
  have b := smallBits (r := r)
  have adder := (Small.const 399).mul b
  have table : Small (fun x : Stage r => ColorScores.groupCost r (bits x.gs)) :=
    (Small.const (2^(r+1))).mul (((Small.const r).mul
      (((Small.const 4).mul b).add ((Small.const 416).mul (b.pow 2)))).add adder)
  exact (smallLength.mul adder).add (smallKeys.mul (table.add adder))

theorem bridges : Small (fun x : Stage r => ColorEnds.cost r x.gs) :=
  ((smallKeys.sub (fun _ => 1)).mul (Small.const (76*r+42))).add (Small.const (55*r+68))

theorem core : Light (fun x : Stage r => cost r x.H x.gs) := by
  have b := smallBits (r := r)
  have br := b.add (Small.const r)
  have fixed := ((Small.const 34).mul br).add (Small.const (34*(r+2)))
  have circuit := ((Small.const 47).mul b).add ((Small.const 34).mul br)
  have halves := (Small.const (13+34*r)).add ((Small.const 13).mul (smallDepth (r := r)))
  have a := (((Small.const ((r+1)*(34*r+4))).light.add axes).add fixed.light).add bridges.light
  exact (((a.add scores.light).add circuit.light).add (Small.const (21*r)).light).add halves.light

theorem count_eq (eff : ∀ g ∈ gs, g.Efficient) :
    count gs = stepCount r (gs.map Frame.height) := by
  rw [count,stepCount,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro g hg
  have e := eff g hg
  have ht : tailLength r g.height = g.tail := by
    rw [tailLength,← e.1]
    unfold Frame.height
    omega
  simp only [Function.comp_apply,ColorPadding.steps,kept,groups,← e.1,ht]
  exact Nat.eq_sub_of_add_eq g.plan.steps_exact

def Growth (r n q : ℕ) : Prop :=
  (n:ℚ)^n ≤ 2^(exponentLoss r*n)*(q:ℚ)^2

structure Fits (x : Stage r) (n k : ℕ) : Prop where
  order : x.n = n
  tests : x.T + k ≤ n
  cover : ∀ t, 2*t ≤ r → k^t ≤ n
  spare : k*x.s^2 ≤ x.m
  power : Growth r n (q x.gs x.A)
  near : n ≤ 2*x.m

theorem plenty (hr : 2 ≤ r) (hf : Light f) (minimum : ℕ) :
    ∃ n₀, ∀ n ≥ n₀, ∃ (x : Stage r) (k : ℕ),
      minimum ≤ x.s ∧ f x ≤ k ∧ Fits x n k := by
  obtain ⟨d,h⟩ := hf.allowance
  obtain ⟨n₀,ord⟩ := every_order hr d (4+minimum)
  refine ⟨n₀,fun n hn => ?_⟩
  obtain ⟨s,hs,l,A,a⟩ := ord n hn
  obtain ⟨gs,rfl,conn,eff⟩ := frames_of_joined a.rows
  have ct := a.steps_fit
  rw [← count_eq eff] at ct
  let x : Stage r := ⟨n,s,gs,A,by omega,a.low,a.high,a.levels,conn,a.nonzero,eff,ct⟩
  refine ⟨x,allowance d s,show minimum ≤ s by omega,h x,rfl,a.tests_fit,a.cover,a.small,?_,
    a.enough⟩
  have v := abs_le_q gs A
  apply a.exponent.trans
  dsimp [x]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← sq_abs (A:ℚ)]
  exact pow_le_pow_left₀ (abs_nonneg _) v _

/-- Simultaneous bounds for every sufficiently large order. The
cover may be required to have its t-th power at most n, for any
fixed t. The integer q is the exact least multiplicity and the
new reduced denominator is at least 2*q-1. -/
theorem all_orders (hr : 2 ≤ r) (ht : 2*t ≤ r) :
    ∃ n₀, ∀ n ≥ n₀, ∃ k q, k^t ≤ n ∧ Growth r n q ∧ Pair n k q := by
  obtain ⟨n₀,p⟩ := plenty hr (core.add (Small.const 12).light) 0
  refine ⟨n₀,fun n hn => ?_⟩
  obtain ⟨x,k,_,c,h⟩ := p n hn
  exact ⟨k,q x.gs x.A,h.cover t ht,h.power,
    pair hr x.conn x.nz x.eff (fun g hg => (x.heights g hg).2) c h.tests⟩

theorem Growth.nat {p : ℕ} (h : Growth r n p) :
    n^n ≤ 2^(exponentLoss r * n) * p^2 := by
  unfold Growth at h
  exact_mod_cast h

theorem factor (hn : 4 ≤ n) : 2^n * (n+1) ≤ 3^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ 2,pow_succ 3]
    calc
      _ = 2^k * (2*(k+1+1)) := by ring
      _ ≤ 2^k * ((k+1)*3) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ ih

theorem exponential_upper (hn : 4 ≤ n) (h : ColorDeterminant.Bound n d) :
    2^n * d^2 ≤ n^n := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0 < 4) (n := n))
  calc
    _ = 2^n * (2^(2*n)*d^2) := by rw [pow_mul]; ring
    _ ≤ 2^n * (n+1)^(n+1) := Nat.mul_le_mul_left _ h
    _ = (2^n * (n+1)) * (n+1)^n := by rw [pow_succ' (n+1) n, Nat.mul_assoc]
    _ ≤ 3^n * (n+1)^n := Nat.mul_le_mul_right _ (factor hn)
    _ = (3 * (n+1))^n := (mul_pow _ _ _).symm
    _ ≤ (4*n)^n := Nat.pow_le_pow_left (by omega) _
    _ = _ := mul_pow _ _ _

open Theory.ColorLP Theory.ColorValue Theory.GraphEdge

/-- This upper bound applies simultaneously to every reduced LP
denominator and every least attaining multiplicity at that order. -/
theorem universal_upper {V : Type} [Fintype V] {G : V → V → Prop} {a b m : ℕ}
    (hn : 4 ≤ n) (card : Fintype.card V = n)
    (opt : Minimum G a b) (cop : Nat.Coprime a b)
    (least : IsLeast (Multiplicities G a b) m) :
    2^n*b^2 ≤ n^n ∧ 2^n*m^2 ≤ n^n := by
  obtain ⟨s,least',bound,_⟩ := least_multiplicity opt
  have rb := reduced_bound (minimum_iff_optimal.mp opt) cop
  rw [card] at rb
  rw [card,least'.unique least] at bound
  exact ⟨exponential_upper hn rb,exponential_upper hn bound⟩

/-- Integer form of the simultaneous denominator corollary. Both
values are for actual LP minima, with a single new conflict. -/
theorem denominators (hr : 2 ≤ r) (ht : 2*t ≤ r) :
    ∃ n₀, ∀ n ≥ n₀, ∃ (V : Type) (_ : Fintype V) (G : V → V → Prop)
      (u v : V) (k q a b : ℕ),
      Fintype.card V = n ∧ Result G u v q ∧ Covers G u v k ∧ k^t ≤ n ∧
      Minimum G 3 1 ∧ IsLeast (Multiplicities G 3 1) q ∧
      Nat.Coprime a b ∧ Minimum (AddEdge G u v) a b ∧ 2*q-1 ≤ b ∧
      (n^n ≤ 2^(exponentLoss r*n) * q^2 ∧ 2^n * q^2 ≤ n^n) ∧
      (n^n ≤ 2^(exponentLoss r*n) * b^2 ∧ 2^n * b^2 ≤ n^n) := by
  obtain ⟨n₀,ev⟩ := all_orders hr ht
  refine ⟨n₀+4,fun n hn => ?_⟩
  obtain ⟨k,q,cover,power,V,inst,G,u,v,card,h,cut⟩ := ev n (by omega)
  obtain ⟨a,b,val⟩ := h.new_value
  have hd : q ≤ b := by
    have := h.large
    have := val.denominator
    omega
  refine ⟨V,inst,G,u,v,k,q,a,b,card,h,cut,cover,h.old_value,h.old_least,
    val.reduced,val.value,val.denominator,⟨power.nat,exponential_upper (by omega) ?_⟩,
    power.nat.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd 2)),
    exponential_upper (by omega) ?_⟩
  · rw [← card]; exact h.old_bound
  · rw [← card]; exact val.bound

end Theory.ColorScale
end
