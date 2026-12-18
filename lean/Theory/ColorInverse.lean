module
public import Theory.ColorFamilies
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace Theory.ColorInverse

open Finset Theory.ColorOrder Theory.ColorFamilies Theory.ColorPerturb

/-!
# Inverse Walsh coloring and the exact period

This module uses the actual mask lists and perturbed signs from
`ColorFamilies` and `ColorPerturb`. A word and a cell are functions
from the axes to finite sets of bit positions.

* `Connected.allocate` assigns all grids on a common palette of
  whole blocks. `Frame.fraction_total` and `Frame.fraction_bounds`
  concern the inverse transform on a single grid.
* `DiscardTests.vanish` derives the omitted moments from the two
  signed tests by induction on support. `Frame.score_products`
  connects per-color test counts to the directed products.
* `circuit_exists` realizes both individual splits at every averaging
  step. `Circuit.tight` gives the reverse implication.
* `Table` specifies the palette, test and size constraints with no
  assumed moment identities. `Connected.realize` constructs a table.
  `Table.histogram` forces the same counts on every feasible table.
* `table_grids` gives exact periods and growth for all sufficiently
  large height lists. This stops at the color tables. The construction
  of a graph implementing those tables and its vertex count are
  separate arguments.
-/

variable {r h k b ℓ : ℕ} {A : ℤ}

abbrev Tuple (r : ℕ) := Point r Mask
def origin (r : ℕ) : Tuple r := fun _ => ∅

/-- One grid in the concatenation. The first coefficient may differ
from one after a join with a previous grid. -/
structure Frame (r : ℕ) where
  L : ℕ
  tail : ℕ
  plan : Plan (8*L) tail L r
  a : Tuple r → ℚ
  start : ℤ
  finish : ℤ
  first : Tuple r
  last : Tuple r
  head : plan.words.head? = some first
  endPt : plan.words.getLast? = some last
  large : 4*r ≤ 2^(L-2)
  rows : plan.Solves a start
  finalValue : a last = finish

variable {g g' : Frame r} {gs : List (Frame r)} {X Y Z : Tuple r}

theorem cast_abs (u : ℤ) : (u.natAbs:ℚ) = |(u:ℚ)| := by
  rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]

theorem sign_abs (u : ℤ) : (u.sign:ℚ)*u = u.natAbs := by
  rw [← Int.cast_mul, Int.sign_mul_self, Int.cast_natCast]

theorem sign_cases (hn : A ≠ 0) : (A.sign:ℚ) = 1 ∨ (A.sign:ℚ) = -1 := by
  rcases lt_or_gt_of_ne hn with h|h
  · exact .inr (by rw [Int.sign_eq_neg_one_of_neg h,Int.cast_neg,Int.cast_one])
  · exact .inl (by rw [Int.sign_eq_one_of_pos h,Int.cast_one])

theorem sign_norm (hn : A ≠ 0) : |(A.sign:ℚ)| = 1 :=
  (abs_eq (by norm_num)).mpr (sign_cases hn)

theorem sign_times_abs (u : ℤ) : (u.sign:ℚ)*u.natAbs = u := by
  by_cases hn : u = 0
  · simp [hn]
  · rw [← sign_abs,← mul_assoc]
    rcases sign_cases hn with h|h <;> rw [h] <;> ring

namespace Frame

variable (g : Frame r)

def height := 2*(8*g.L)+g.tail
def width := g.height * r
def size := 2^g.width
def points := Plan.cube r g.height
def keep := g.plan.words.toFinset

theorem size_eq : g.size = volume r g.height := by
  rw [size,width,volume,pow_mul]

theorem points_card : g.points.card = g.size := by
  rw [points,Plan.cube_card,g.size_eq]
  rfl

theorem on_cube {Z : Tuple r} : Z ∈ g.points ↔ ∀ i, Z i ⊆ range g.height :=
  Plan.in_cube

theorem keep_sub : g.keep ⊆ g.points := g.plan.words_subset

theorem has_markers (hr : 0 < r) : 0 < g.L := by
  have le := g.large
  by_contra! h
  rw [show g.L-2 = 0 by omega,pow_zero] at le
  omega

theorem height_pos (hr : 0 < r) : 0 < g.height := by
  have := g.has_markers hr
  unfold height
  omega

theorem first_mem : g.first ∈ g.keep :=
  List.mem_toFinset.mpr (List.mem_of_mem_head? g.head)

theorem last_mem : g.last ∈ g.keep := by
  obtain ⟨u,h⟩ := List.getLast?_eq_some_iff.mp g.endPt
  simp [keep,h]

theorem initialValue : g.a g.first = g.start := g.rows.first g.first g.head

theorem omitted {Z : Tuple r} : Z ∉ g.keep ↔ Discarded (8*g.L) g.tail g.L Z := by
  rw [keep,List.mem_toFinset,g.plan.words_mem]
  rfl

theorem zero_out {Z : Tuple r} (h : Z ∉ g.keep) : g.a Z = 0 :=
  g.rows.off Z ((g.omitted).mp h)

theorem full (hr : 0 < r) {Z : Tuple r} (h : Z ∈ g.keep) : support Z = univ :=
  g.plan.full_support (g.has_markers hr) (List.mem_toFinset.mp h)

theorem nonempty_mask (hr : 0 < r) {Z : Tuple r} (h : Z ∈ g.keep) (i : Fin r) :
    (Z i).Nonempty := by
  have hi : i ∈ support Z := by rw [g.full hr h]; exact mem_univ _
  exact nonempty_iff_ne_empty.mpr (mem_filter.mp hi).2

theorem origin_out (hr : 0 < r) : origin r ∉ g.keep :=
  fun h => (g.nonempty_mask hr h ⟨0,hr⟩).ne_empty rfl

theorem represent :
    ∃ a, g.plan.Solves a ∧ g.a = fun Z => a Z * (g.start:ℚ) := by
  obtain ⟨a,ha⟩ := g.plan.solve
  exact ⟨a,ha,g.plan.solution_eq g.rows (g.plan.rescale ha _)⟩

theorem integral (hr : 0 < r) (Z : Tuple r) : ∃ z : ℤ, g.a Z = z := by
  obtain ⟨a,ha,e⟩ := g.represent
  obtain ⟨z,hz⟩ := integer_values hr g.large ha Z
  exact ⟨z*g.start,by simp only [e,hz,Int.cast_mul]⟩

/-- Doubling controls both the total absolute coefficient mass and
the largest individual coefficient of this grid, even after scaling. -/
theorem bounds (hr : 0 < r) :
    (∑ Z ∈ g.keep, |g.a Z|) ≤ 2 * |(g.finish:ℚ)| ∧
    ∀ Z, |g.a Z| ≤ |(g.finish:ℚ)| := by
  obtain ⟨a,ha,e⟩ := g.represent
  obtain ⟨u,hu⟩ := List.getLast?_eq_some_iff.mp g.endPt
  have h := (g.plan.prefix_bounds hr g.large ha u g.last [] hu).2.1
  have h' := mul_le_mul_of_nonneg_right h (abs_nonneg (g.start:ℚ))
  have pre : (∑ Z ∈ u.toFinset, |g.a Z|) ≤ |(g.finish:ℚ)| := by
    rw [← g.finalValue,e]
    simp only [abs_mul]
    simpa only [sum_mul] using h'
  have keep_eq : g.keep = insert g.last u.toFinset := by
    ext
    simp [keep,hu]
  have hn : g.last ∉ u.toFinset := by
    have nd := g.plan.words_nodup
    rw [hu,List.nodup_append] at nd
    exact fun hh => nd.2.2 _ (List.mem_toFinset.mp hh) _ (by simp) rfl
  constructor
  · rw [keep_eq,sum_insert hn,g.finalValue]
    linarith
  · intro Z
    by_cases hz : Z ∈ g.keep
    · rw [keep_eq,mem_insert] at hz
      rcases hz with rfl|hz
      · rw [g.finalValue]
      · exact (single_le_sum (f := fun Y => |g.a Y|) (fun _ _ => abs_nonneg _) hz).trans pre
    · rw [g.zero_out hz,abs_zero]
      exact abs_nonneg _

theorem climb (hr : 0 < r) : |(g.start:ℚ)| ≤ |(g.finish:ℚ)| := by
  rw [← g.initialValue]
  exact (g.bounds hr).2 _

end Frame

/-- Quantitative bounds inherited from the original construction.
These are separate from the table and Fourier arguments. -/
def Frame.Efficient (g : Frame r) : Prop :=
  g.L = markerCount r g.height ∧
  (g.size - g.plan.steps)*g.height^2 ≤ (r+2)*g.size ∧
  Nat.card (Key (8*g.L) g.tail g.L r) ≤ poly r g.height

theorem frame_of_rows {u v : ℤ} (hrows : GridRows r h u v) :
    ∃ g : Frame r, g.height = h ∧ g.start = u ∧ g.finish = v ∧ g.Efficient := by
  obtain ⟨s,S,a,w,large,loss,keys,_,off,first,next,Y,last,val⟩ := hrows
  obtain ⟨t,ht⟩ := List.getLast?_eq_some_iff.mp last
  have ne : S.words ≠ [] := by simp [ht]
  let g : Frame r := ⟨_,s,S,a,u,v,S.words.head ne,Y,List.head?_eq_some_head ne,last,large,
    ⟨off,first,next _ _⟩,val⟩
  refine ⟨g,w,rfl,rfl,?_⟩
  rw [Frame.Efficient,g.size_eq,show g.height = h from w]
  exact ⟨rfl,loss,keys⟩

/-- The actual frames in their order, exposing the integer carried at
each grid join. -/
inductive Connected (r : ℕ) : List (Frame r) → ℤ → ℤ → Prop where
  | last (g : Frame r) : Connected r [g] g.start g.finish
  | join {t u} (g : Frame r) :
      Connected r t (2*g.finish) u → Connected r (g :: t) g.start u

theorem frames_of_joined {hs : List ℕ} {u v : ℤ} (c : Joined r hs u v) :
    ∃ gs : List (Frame r), gs.map Frame.height = hs ∧ Connected r gs u v ∧
      ∀ d ∈ gs, d.Efficient := by
  induction c with
  | last h =>
    obtain ⟨g,e,rfl,rfl,hg⟩ := frame_of_rows h
    exact ⟨[g],by simp [e],.last g,by simp [hg]⟩
  | join h _ ih =>
    obtain ⟨g,e,rfl,rfl,hg⟩ := frame_of_rows h
    obtain ⟨t,rfl,ht,he⟩ := ih
    exact ⟨g::t,by simp [e],.join g ht,by simp [hg]; exact he⟩

def topWidth : List (Frame r) → ℕ
  | [] => 0
  | x :: t => max x.width (topWidth t)

theorem width_le (hg : g ∈ gs) : g.width ≤ topWidth gs := by
  induction gs with
  | nil => contradiction
  | cons x t ih =>
    rw [topWidth]
    rcases List.mem_cons.mp hg with rfl|hin
    · exact le_max_left _ _
    · exact (ih hin).trans (le_max_right _ _)

namespace Connected

variable {u v : ℤ} (c : Connected r gs u v)

include c

theorem nonempty : gs ≠ [] := by cases c <;> simp

theorem begins (e : gs.head? = some g) : g.start = u := by
  cases c <;> simp_all

theorem ends (e : gs.getLast? = some g) : g.finish = v := by
  induction c with
  | last d => simp_all
  | @join t _ d h ih =>
    apply ih
    simpa [List.getLast?_cons_of_ne_nil h.nonempty] using e

theorem link (e : Step gs g g') : g'.start = 2*g.finish := by
  induction c with
  | last d => exact (Step.single e).elim
  | join d h ih =>
    rcases Step.cons.mp e with he|⟨rfl,head⟩
    · exact ih he
    · exact h.begins head

theorem span : ∃ g ∈ gs, g.width = topWidth gs := by
  induction c with
  | last d => exact ⟨d,by simp,by simp [topWidth]⟩
  | @join t _ d _ ih =>
    obtain ⟨x,hx,eq⟩ := ih
    rcases le_total d.width (topWidth t) with le|le
    · exact ⟨x,List.mem_cons_of_mem d hx,by rw [topWidth,max_eq_right le,eq]⟩
    · exact ⟨d,List.mem_cons_self,by rw [topWidth,max_eq_left le]⟩

theorem wide (hr : 0 < r) : r ≤ topWidth gs := by
  obtain ⟨x,hx,_⟩ := c.span
  have l := Nat.mul_le_mul_right r (show 1 ≤ x.height from x.height_pos hr)
  rw [one_mul] at l
  exact l.trans (width_le hx)

theorem bounds (hr : 0 < r) :
    ∀ d ∈ gs, |(u:ℚ)| ≤ |(d.start:ℚ)| ∧ |(d.finish:ℚ)| ≤ |(v:ℚ)| := by
  induction c with
  | last d =>
    intro x hx
    rw [List.mem_singleton.mp hx]
    exact ⟨le_rfl,le_rfl⟩
  | @join t w d h ih =>
    have twice : |((2*d.finish:ℤ):ℚ)| = 2*|(d.finish:ℚ)| := by
      rw [Int.cast_mul,Int.cast_ofNat,abs_mul,abs_of_pos (by norm_num : (0:ℚ)<2)]
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ h.nonempty
      obtain ⟨l,a⟩ := ih y hy
      rw [twice] at l
      exact ⟨le_rfl,by linarith [y.climb hr,abs_nonneg (x.finish:ℚ)]⟩
    · obtain ⟨l,a⟩ := ih x hx
      rw [twice] at l
      exact ⟨by linarith [d.climb hr,abs_nonneg (d.finish:ℚ)],a⟩

/-- Even a repeated width has its own distinct frame when starting
at one, so the grids can be indexed by their frames. -/
theorem distinct (hr : 0 < r) (hu : u ≠ 0) : gs.Nodup := by
  induction c with
  | last => simp
  | @join t w d h ih =>
    have pos : 0 < |(d.start:ℚ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hu)
    have hp := pos.trans_le (d.climb hr)
    have dn : d.finish ≠ 0 := Int.cast_ne_zero.mp (abs_pos.mp hp)
    refine List.nodup_cons.mpr ⟨?_,ih (mul_ne_zero (by decide) dn)⟩
    intro hd
    have le := (h.bounds hr d hd).1
    rw [Int.cast_mul,Int.cast_ofNat,abs_mul,abs_of_pos (by norm_num : (0:ℚ)<2)] at le
    linarith [d.climb hr]

end Connected

/-! Orthogonality on the entire grid. -/

theorem origin_mem (r h : ℕ) : origin r ∈ Plan.cube r h :=
  Plan.in_cube.mpr (fun _ => empty_subset _)

@[simp] theorem parity_origin (z : Tuple r) : parity (origin r) z = 1 := by
  simp [origin,parity,w]

theorem parity_abs (X z : Tuple r) : |parity X z| = 1 := by
  rw [parity,abs_prod]
  exact prod_eq_one (fun i _ => (abs_eq (by norm_num)).mpr (w_sign (X i) (z i)))

theorem parity_sign (X z : Tuple r) : parity X z = 1 ∨ parity X z = -1 :=
  (abs_eq (by norm_num)).mp (parity_abs X z)

theorem ortho (hx : X ∈ Plan.cube r h) (hy : Y ∈ Plan.cube r h) :
    (∑ z ∈ Plan.cube r h, parity X z * parity Y z) =
      if X = Y then (volume r h : ℚ) else 0 := by
  calc
    _ = ∏ i, ∑ u ∈ (range h).powerset, w (X i) u * w (Y i) u := by
      rw [prod_univ_sum]
      simp only [Plan.cube,parity,prod_mul_distrib]
    _ = ∏ i, (if X i = Y i then (2:ℚ)^h else 0) := by
      apply prod_congr rfl
      intro i _
      simpa only [card_range] using orthogonal (Plan.in_cube.mp hx i) (Plan.in_cube.mp hy i)
    _ = _ := by
      split
      next he =>
        subst Y
        simp [volume]
      next he =>
        obtain ⟨i,hi⟩ : ∃ i, X i ≠ Y i := by
          by_contra! h
          exact he (funext h)
        exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem parity_sum (hx : X ∈ Plan.cube r h) :
    (∑ z ∈ Plan.cube r h, parity X z) = if X = origin r then (volume r h : ℚ) else 0 := by
  simpa only [parity_origin,mul_one] using ortho hx (origin_mem r h)

/-- The number of blocks for one copy of the required multiple
coloring. A block will contain exactly `2^b` colors. -/
def blocks (A : ℤ) (ℓ : ℕ) : ℕ := 4*A.natAbs*2^ℓ

def period (A : ℤ) (ℓ b : ℕ) : ℕ := 4*A.natAbs*2^(ℓ+b)

theorem period_blocks (A : ℤ) (ℓ b : ℕ) :
    period A ℓ b = blocks A ℓ * 2^b := by rw [period,pow_add,blocks,← mul_assoc]

theorem period_pos (hn : A ≠ 0) : 0 < period A ℓ b :=
  Nat.mul_pos (Nat.mul_pos (by decide) (Int.natAbs_pos.mpr hn)) (Nat.pow_pos (by decide))

namespace Frame

variable (g : Frame r)

/-- The inverse perturbation, before its common scaling. -/
def perturb (z : Tuple r) := ∑ X ∈ g.keep, g.a X * parity X z

def amplitude (A : ℤ) (z : Tuple r) : ℚ :=
  4*(A.natAbs:ℚ) + (A.sign:ℚ)*g.perturb z

/-- Whole blocks at one cell. The cast below is exact by `load_cast`. -/
def load (A : ℤ) (ℓ : ℕ) (z : Tuple r) : ℕ :=
  2^(ℓ-g.width) * (g.amplitude A z).num.toNat

theorem perturb_bound (hr : 0 < r) (z : Tuple r) : |g.perturb z| ≤ 2 * |(g.finish:ℚ)| := by
  calc
    _ ≤ ∑ X ∈ g.keep, |g.a X * parity X z| := abs_sum_le_sum_abs _ _
    _ = ∑ X ∈ g.keep, |g.a X| := by simp only [abs_mul,parity_abs,mul_one]
    _ ≤ _ := (g.bounds hr).1

theorem amplitude_bounds (hr : 0 < r) (hn : A ≠ 0)
    (hf : |(g.finish:ℚ)| ≤ |(A:ℚ)|) (z : Tuple r) :
    2*(A.natAbs:ℚ) ≤ g.amplitude A z ∧ g.amplitude A z ≤ 6*(A.natAbs:ℚ) := by
  have h : |(A.sign:ℚ)*g.perturb z| ≤ 2*|(A:ℚ)| := by
    rw [abs_mul,sign_norm hn,one_mul]
    exact (g.perturb_bound hr z).trans (mul_le_mul_of_nonneg_left hf (by norm_num))
  rw [amplitude,cast_abs]
  constructor <;> linarith [abs_le.mp h |>.1,abs_le.mp h |>.2]

theorem amplitude_integral (hr : 0 < r) (A : ℤ) (z : Tuple r) :
    ∃ b : ℤ, g.amplitude A z = b := by
  have h (X : Tuple r) : ∃ b : ℤ, g.a X * parity X z = b := by
    obtain ⟨d,h⟩ := g.integral hr X
    rcases parity_sign X z with e|e
    · exact ⟨d,by rw [e,mul_one,h]⟩
    · exact ⟨-d,by rw [e,h,Int.cast_neg]; ring⟩
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice h
  refine ⟨4*(A.natAbs:ℤ) + A.sign * ∑ X ∈ g.keep, f X,?_⟩
  simp only [amplitude,perturb,hf,Int.cast_add,Int.cast_mul,Int.cast_ofNat,
    Int.cast_natCast,Int.cast_sum]

theorem load_cast (hr : 0 < r) (hn : A ≠ 0)
    (hf : |(g.finish:ℚ)| ≤ |(A:ℚ)|) (ℓ : ℕ) (z : Tuple r) :
    (g.load A ℓ z : ℚ) = (2:ℚ)^(ℓ-g.width) * g.amplitude A z := by
  obtain ⟨d,hd⟩ := g.amplitude_integral hr A z
  have le := (g.amplitude_bounds hr hn hf z).1
  rw [hd] at le
  have dn : 0 ≤ d := by
    exact_mod_cast (show (0:ℚ) ≤ d by linarith [Nat.cast_nonneg (α := ℚ) A.natAbs])
  rw [load,hd,Rat.num_intCast,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    ← Int.cast_natCast,Int.toNat_of_nonneg dn]

theorem load_bounds (hr : 0 < r) (hn : A ≠ 0)
    (hf : |(g.finish:ℚ)| ≤ |(A:ℚ)|) (ℓ : ℕ) (z : Tuple r) :
    2^(ℓ-g.width)*(2*A.natAbs) ≤ g.load A ℓ z ∧
      g.load A ℓ z ≤ 2^(ℓ-g.width)*(6*A.natAbs) := by
  obtain ⟨lo,hi⟩ := g.amplitude_bounds hr hn hf z
  have hp := (pow_pos (by norm_num : (0:ℚ)<2) (ℓ-g.width)).le
  have a := mul_le_mul_of_nonneg_left lo hp
  have b := mul_le_mul_of_nonneg_left hi hp
  rw [← g.load_cast hr hn hf] at a b
  exact_mod_cast And.intro a b

theorem load_pos (hr : 0 < r) (hn : A ≠ 0)
    (hf : |(g.finish:ℚ)| ≤ |(A:ℚ)|) (ℓ : ℕ) (z : Tuple r) : 0 < g.load A ℓ z :=
  lt_of_lt_of_le (Nat.mul_pos (Nat.pow_pos (by decide))
    (Nat.mul_pos (by decide) (Int.natAbs_pos.mpr hn))) (g.load_bounds hr hn hf ℓ z).1

theorem perturb_sum (hZ : Z ∈ g.points) :
    (∑ z ∈ g.points, g.perturb z * parity Z z) = g.a Z * g.size := by
  unfold perturb
  simp_rw [sum_mul,mul_assoc]
  rw [sum_comm]
  calc
    _ = ∑ X ∈ g.keep, if X = Z then g.a X * (g.size:ℚ) else 0 := by
      apply sum_congr rfl
      intro X hx
      rw [← mul_sum,points,ortho (g.keep_sub hx) hZ,mul_ite,mul_zero,g.size_eq]
    _ = _ := by
      rw [sum_ite_eq']
      by_cases hk : Z ∈ g.keep
      · rw [ite_eq_left hk]
      · rw [ite_eq_right hk,g.zero_out hk,zero_mul]

/-- The block counts are the inverse Walsh transform with prescribed
nonconstant coefficients multiplied by the global terminal sign. -/
theorem load_transform (hr : 0 < r) (hn : A ≠ 0)
    (hf : |(g.finish:ℚ)| ≤ |(A:ℚ)|) (hw : g.width ≤ ℓ) (hZ : Z ∈ g.points) :
    (∑ z ∈ g.points, (g.load A ℓ z : ℚ) * parity Z z) =
      (if Z = origin r then (blocks A ℓ : ℚ) else 0) + 2^ℓ * A.sign * g.a Z := by
  have scaled : (2:ℚ)^(ℓ-g.width)*(g.size:ℚ) = 2^ℓ := by
    rw [size,Nat.cast_pow,Nat.cast_ofNat,pow_sub_mul_pow 2 hw]
  have ps : (∑ z ∈ g.points, parity Z z) =
      if Z = origin r then (g.size:ℚ) else 0 := by
    rw [g.size_eq]
    exact parity_sum hZ
  simp_rw [g.load_cast hr hn hf ℓ,mul_assoc]
  rw [← mul_sum]
  simp_rw [amplitude,add_mul,mul_assoc (A.sign:ℚ)]
  rw [sum_add_distrib,← mul_sum,← mul_sum,ps,g.perturb_sum hZ]
  unfold blocks
  push_cast
  split <;> rw [← scaled] <;> ring

theorem total_load (hr : 0 < r) (hn : A ≠ 0)
    (hf : |(g.finish:ℚ)| ≤ |(A:ℚ)|) (hw : g.width ≤ ℓ) :
    (∑ z ∈ g.points, g.load A ℓ z) = blocks A ℓ := by
  have h := g.load_transform hr hn hf hw (origin_mem _ _)
  simp only [parity_origin,mul_one,ite_true,g.zero_out (g.origin_out hr),mul_zero,add_zero] at h
  exact_mod_cast h

theorem load_range (hr : 0 < r) (hn : A ≠ 0)
    (hf : |(g.finish:ℚ)| ≤ |(A:ℚ)|) (hw : g.width ≤ ℓ) (z : Tuple r) :
    blocks A ℓ ≤ 2*g.size*g.load A ℓ z ∧
    2*g.size*g.load A ℓ z ≤ 3*blocks A ℓ := by
  obtain ⟨lo,hi⟩ := g.load_bounds hr hn hf ℓ z
  have scaled : 2^(ℓ-g.width)*g.size = 2^ℓ := by
    rw [size,pow_sub_mul_pow 2 hw]
  constructor
  · refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_left (2*g.size) lo)
    unfold blocks
    rw [← scaled]
    ring
  · refine le_trans (Nat.mul_le_mul_left (2*g.size) hi) (le_of_eq ?_)
    unfold blocks
    rw [← scaled]
    ring

end Frame

/-! An actual finite color set with the same block partition on all grids. -/

abbrev Palette (n b : ℕ) := Fin n × Fin (2^b)

def Aligned {n b : ℕ} {α : Type} (u : Palette n b → α) :=
  ∀ i j j', u (i,j) = u (i,j')

theorem palette_card (A : ℤ) (ℓ b k : ℕ) :
    (univ : Finset (Palette (k*blocks A ℓ) b)).card = k*period A ℓ b := by
  rw [card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,period_blocks,mul_assoc]

theorem place {α : Type} {s : Finset α} {n : ℕ} {f : α → ℕ}
    (h : (∑ z ∈ s, f z) = n) :
    ∃ u : Fin n → α, (∀ i, u i ∈ s) ∧
      ∀ H : α → ℚ, (∑ i, H (u i)) = ∑ z ∈ s, (f z:ℚ)*H z := by
  let β := Σ z : ↥s, Fin (f z.val)
  have hc : Fintype.card (Fin n) = Fintype.card β := by
    unfold β
    rw [Fintype.card_fin,Fintype.card_sigma,univ_eq_attach]
    simp only [Fintype.card_fin,sum_attach,h]
  let e := Fintype.equivOfCardEq hc
  refine ⟨fun i => (e i).1.val,fun i => (e i).1.property,?_⟩
  intro H
  rw [e.sum_comp (fun z => H z.1.val),Fintype.sum_sigma,univ_eq_attach]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact sum_attach s (fun z => (f z:ℚ)*H z)

def factor (k : ℕ) (A : ℤ) (ℓ b : ℕ) : ℚ := (k:ℚ)*2^(ℓ+b)*A.sign

/-- The full transform, with a free scalar on the nonconstant coefficients. -/
structure Transform {α : Type} (g : Frame r) (B : Finset α)
    (u : α → Tuple r) (c : ℚ) : Prop where
  cells : ∀ x ∈ B, u x ∈ g.points
  moments : ∀ Z ∈ g.points, Z ≠ origin r → coordinate B u Z = g.a Z * c

theorem Frame.place_blocks (g : Frame r) (hr : 0 < r) (hn : A ≠ 0)
    (hf : |(g.finish:ℚ)| ≤ |(A:ℚ)|) (hw : g.width ≤ ℓ) (k b : ℕ) :
    ∃ u : Palette (k*blocks A ℓ) b → Tuple r, Aligned u ∧
      Transform g univ u (factor k A ℓ b) ∧
      ∀ z ∈ g.points, #{x | u x = z} = k*2^b*g.load A ℓ z := by
  have hsum : (∑ z ∈ g.points, k*g.load A ℓ z) = k*blocks A ℓ := by
    rw [← mul_sum,g.total_load hr hn hf hw]
  obtain ⟨u,hu,hs⟩ := place hsum
  let v : Palette (k*blocks A ℓ) b → Tuple r := fun x => u x.1
  have hv (H : Tuple r → ℚ) :
      (∑ x, H (v x)) = 2^b * (k:ℚ) * ∑ z ∈ g.points, (g.load A ℓ z:ℚ) * H z := by
    rw [Fintype.sum_prod_type]
    simp only [v,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,hs]
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc,← mul_sum]
  refine ⟨v,fun _ _ _ => rfl,⟨fun x _ => hu _,?_⟩,?_⟩
  · intro Z hZ hne
    rw [coordinate,hv (parity Z),g.load_transform hr hn hf hw hZ,ite_eq_right hne,
      zero_add,factor,pow_add]
    ring
  · intro z hz
    have eq := hv (fun w => if w = z then 1 else 0)
    simp only [sum_boole,mul_ite,mul_one,mul_zero,sum_ite_eq',ite_eq_left hz] at eq
    rw [mul_comm (2^b:ℚ)] at eq
    exact_mod_cast eq

/-- All assignments can be made independently on one palette. The index
of a color's block does not change from one grid to another. -/
theorem Connected.allocate (c : Connected r gs 1 A) (hr : 0 < r) (hn : A ≠ 0)
    (k b : ℕ) :
    ∃ U : Frame r → Palette (k*blocks A (topWidth gs)) b → Tuple r,
      ∀ d ∈ gs, Aligned (U d) ∧ Transform d univ (U d) (factor k A (topWidth gs) b) ∧
      ∀ z ∈ d.points, #{x | U d x = z} = k*2^b*d.load A (topWidth gs) z := by
  refine Classical.axiomOfChoice (α := Frame r)
    (β := fun _ => Palette (k*blocks A (topWidth gs)) b → Tuple r)
    (r := fun d u => d ∈ gs → Aligned u ∧ Transform d univ u (factor k A (topWidth gs) b) ∧
      ∀ z ∈ d.points, #{x | u x = z} = k*2^b*d.load A (topWidth gs) z) ?_
  intro d
  by_cases hd : d ∈ gs
  · obtain ⟨v,hv⟩ := d.place_blocks hr hn (c.bounds hr d hd).2 (width_le hd) k b
    exact ⟨v,fun _ => hv⟩
  · exact ⟨fun _ => origin r,fun h => (hd h).elim⟩

variable {α : Type} {B : Finset α} {u : α → Tuple r} {c : ℚ}

@[simp] theorem coordinate_origin (B : Finset α) (u : α → Tuple r) :
    coordinate B u (origin r) = B.card := by simp [coordinate]

theorem Transform.off (t : Transform g B u c) (hz : Z ∈ g.points)
    (hne : Z ≠ origin r) (hk : Z ∉ g.keep) : coordinate B u Z = 0 := by
  rw [t.moments _ hz hne,g.zero_out hk,zero_mul]

def axis (i : Fin r) (D : Mask) : Tuple r := fun j => if j = i then D else ∅

theorem axis_parity (i : Fin r) (D : Mask) (z : Tuple r) :
    parity (axis i D) z = w D (z i) := by
  rw [parity,prod_eq_single i]
  · simp [axis]
  · intro j _ h
    simp [axis,h,w]
  · simp

theorem Transform.axis_sum (t : Transform g B u c) (hr : 2 ≤ r)
    (i : Fin r) {D : Mask} (hd : D ⊆ range g.height) :
    (∑ x ∈ B, w D (u x i)) = if D = ∅ then (B.card:ℚ) else 0 := by
  split
  next he => simp [he,w]
  next he =>
    have hne : axis i D ≠ origin r :=
      fun h => he (by simpa [axis,origin] using congrFun h i)
    have hz : axis i D ∈ g.points := by
      apply g.on_cube.mpr
      intro j
      by_cases eq : j = i <;> simp [axis,eq,hd]
    obtain ⟨j,hj⟩ := Fintype.exists_ne_of_one_lt_card (by rw [Fintype.card_fin]; omega) i
    have hk : axis i D ∉ g.keep := by
      intro hk
      exact (g.nonempty_mask (by omega) hk j).ne_empty (by simp [axis,hj])
    simpa only [coordinate,axis_parity] using t.off hz hne hk

/-- Every one-axis marginal is uniform as an equality of natural counts.
A single-axis character cannot have full support in dimension at least two. -/
theorem Transform.marginal (t : Transform g B u c) (hr : 2 ≤ r)
    (i : Fin r) {v : Mask} (hv : v ⊆ range g.height) :
    2^g.height * #{x ∈ B | u x i = v} = B.card := by
  let S := (range g.height).powerset
  have eq : (∑ D ∈ S, ∑ x ∈ B, w D (u x i)*w D v) = (B.card:ℚ) := by
    have he : ∅ ∈ S := mem_powerset.mpr (empty_subset _)
    calc
      _ = ∑ D ∈ S, if D = ∅ then (B.card:ℚ)*w D v else 0 := by
        apply sum_congr rfl
        intro D hD
        rw [← sum_mul,t.axis_sum hr i (mem_powerset.mp hD),ite_mul,zero_mul]
      _ = _ := by rw [sum_ite_eq',ite_eq_left he]; simp [w]
  have hop (x : α) (hx : x ∈ B) :
      (∑ D ∈ S, w D (u x i)*w D v) =
        (2:ℚ)^g.height*(if u x i = v then 1 else 0) := by
    simp_rw [fun D => w_comm D (u x i),fun D => w_comm D v]
    simpa only [S,card_range,mul_ite,mul_one,mul_zero] using
      orthogonal (g.on_cube.mp (t.cells x hx) i) hv
  rw [sum_comm,sum_congr rfl hop,← mul_sum,sum_boole] at eq
  exact_mod_cast eq

/-! Ordinary positive intersections with an optional sign reversal. -/

def project (X : Tuple r) (K : Finset (Fin r)) : Tuple r :=
  fun j => if j ∈ K then X j else ∅

theorem project_mem {K : Finset (Fin r)} (hx : X ∈ g.points) :
    project X K ∈ g.points := by
  refine g.on_cube.mpr (fun i => ?_)
  by_cases hi : i ∈ K <;> simp [project,hi,g.on_cube.mp hx i]

theorem project_support {K : Finset (Fin r)} (hk : K ⊆ support X) :
    support (project X K) = K := by
  ext i
  by_cases hi : i ∈ K
  · simp [support,project,hi,(mem_filter.mp (hk hi)).2]
  · simp [support,project,hi]

theorem project_full (X : Tuple r) : project X (support X) = X := by
  ext i : 1
  by_cases hi : X i = ∅ <;> simp [project,support,hi]

theorem nonconstant (hx : (support X).Nonempty) : X ≠ origin r := by
  rintro rfl
  simp [origin,support] at hx

theorem Frame.keep_nonconstant (g : Frame r) (hr : 0 < r) (hx : X ∈ g.keep) :
    X ≠ origin r := by
  rintro rfl
  exact g.origin_out hr hx

theorem Frame.fullAxis (g : Frame r) (hr : 0 < r) (hx : X ∈ g.keep) (i : Fin r) :
    i ∈ support X := by rw [g.full hr hx]; exact mem_univ _

theorem Frame.proper_out (g : Frame r) (hr : 0 < r)
    {K : Finset (Fin r)} (hk : K ⊂ support X) : project X K ∉ g.keep := by
  intro hh
  have eq := g.full hr hh
  rw [project_support hk.1] at eq
  exact hk.2 (eq.symm ▸ subset_univ _)

def signAt (X z : Tuple r) (i : Fin r) (σ : ℚ) (j : Fin r) : ℚ :=
  (if j = i then σ else 1)*w (X j) (z j)

def signed (B : Finset α) (u : α → Tuple r) (X : Tuple r) (i : Fin r) (σ : ℚ) : Finset α :=
  B.filter fun x => ∀ j ∈ support X, signAt X (u x) i σ j = 1

def ordinary (B : Finset α) (u : α → Tuple r) (X : Tuple r) : Finset α :=
  B.filter fun x => ∀ j ∈ support X, w (X j) (u x j) = 1

theorem signed_one (i : Fin r) : signed B u X i 1 = ordinary B u X := by
  simp [signed,ordinary,signAt]

theorem signAt_sign (X z : Tuple r) (i j : Fin r) {σ : ℚ} (hσ : σ = 1 ∨ σ = -1) :
    signAt X z i σ j = 1 ∨ signAt X z i σ j = -1 := by
  rcases hσ with h|h <;> rcases w_sign (X j) (z j) with e|e <;>
    rw [signAt,e,h] <;> split <;> norm_num

theorem signAt_product (X z : Tuple r) (i : Fin r) {σ : ℚ} (hσ : σ = 1 ∨ σ = -1) :
    (∏ j ∈ support X, (1+signAt X z i σ j)) =
      (2:ℚ)^(support X).card *
      if ∀ j ∈ support X, signAt X z i σ j = 1 then 1 else 0 := by
  split
  next h =>
    rw [prod_congr rfl (g := fun _ => (2:ℚ)) (fun j hj => by rw [h j hj]; norm_num)]
    simp
  next h =>
    push Not at h
    obtain ⟨j,hj,e⟩ := h
    rw [mul_zero]
    exact prod_eq_zero hj (by simp [(signAt_sign X z i j hσ).resolve_left e])

theorem signs_project (X z : Tuple r) (i : Fin r) (σ : ℚ) (K : Finset (Fin r)) :
    (∏ j ∈ K, signAt X z i σ j) = (if i ∈ K then σ else 1) * parity (project X K) z := by
  rw [parity]
  simp only [signAt,prod_mul_distrib,prod_ite_eq']
  congr 1
  rw [← prod_subset (subset_univ K) (f := fun j => w (project X K j) (z j))
     (fun j _ hj => by simp [project,hj,w])]
  exact prod_congr rfl (fun j hj => by simp [project,hj])

def Lower (B : Finset α) (u : α → Tuple r) (X : Tuple r) : Prop :=
  ∀ K, K.Nonempty → K ⊂ support X → coordinate B u (project X K) = 0

theorem signed_eq {i : Fin r} (hi : i ∈ support X) (lower : Lower B u X)
    {σ : ℚ} (hσ : σ = 1 ∨ σ = -1) :
    (2:ℚ)^(support X).card * (signed B u X i σ).card =
      B.card + σ*coordinate B u X := by
  let p (K : Finset (Fin r)) := ∑ x ∈ B, ∏ j ∈ K, signAt X (u x) i σ j
  let L := (support X).powerset
  have hp (K : Finset (Fin r)) :
      p K = (if i ∈ K then σ else 1)*coordinate B u (project X K) := by
    simp only [p,signs_project,← mul_sum,coordinate]
  have hz : (∑ K ∈ (L.erase ∅).erase (support X), p K) = 0 := by
    apply sum_eq_zero
    intro K hk
    obtain ⟨hne,h⟩ := mem_erase.mp hk
    obtain ⟨hne',h'⟩ := mem_erase.mp h
    rw [hp,lower K (nonempty_iff_ne_empty.mpr hne')
      (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp h',hne⟩),mul_zero]
  have e0 : ∅ ∈ L := mem_powerset.mpr (empty_subset _)
  have e1 : support X ∈ L.erase ∅ := mem_erase.mpr
    ⟨(show (support X).Nonempty from ⟨i,hi⟩).ne_empty,mem_powerset.mpr (subset_refl _)⟩
  calc
    _ = ∑ x ∈ B, ∏ j ∈ support X, (1+signAt X (u x) i σ j) := by
      simp_rw [signAt_product _ _ _ hσ,← mul_sum,sum_boole]
      rfl
    _ = ∑ K ∈ L, p K := by
      simp_rw [prod_one_add]
      rw [sum_comm]
    _ = _ := by
      rw [← add_sum_erase _ _ e0,← add_sum_erase _ _ e1,hz,add_zero,hp (support X),
        ite_eq_left hi,project_full]
      simp [p]

/-- Only the two lower bounds per nonconstant discarded mask, reversing
the least nonempty axis. -/
def DiscardTests (g : Frame r) (B : Finset α) (u : α → Tuple r) : Prop :=
  ∀ X ∈ g.points, X ∉ g.keep → ∀ hn : (support X).Nonempty,
    ∀ σ : ℚ, σ = 1 ∨ σ = -1 →
      B.card ≤ 2^(support X).card * (signed B u X ((support X).min' hn) σ).card

def Off (g : Frame r) (B : Finset α) (u : α → Tuple r) : Prop :=
  ∀ X ∈ g.points, X ∉ g.keep → (support X).Nonempty → coordinate B u X = 0

theorem Transform.vanish (t : Transform g B u c) : Off g B u :=
  fun _ hx hk hn => t.off hx (nonconstant hn) hk

theorem Off.lower (off : Off g B u) (hr : 0 < r) (hx : X ∈ g.points) :
    Lower B u X := by
  intro K hn hk
  exact off (project X K) (project_mem hx) (g.proper_out hr hk)
    (by rw [project_support hk.1]; exact hn)

theorem Off.tests (off : Off g B u) (hr : 0 < r) : DiscardTests g B u := by
  intro X hx hk hn σ hσ
  have h := signed_eq ((support X).min'_mem hn) (off.lower hr hx) hσ
  rw [off X hx hk hn,mul_zero,add_zero] at h
  exact le_of_eq (by exact_mod_cast h.symm)

/-- The reverse implication uses induction on the actual support. -/
theorem DiscardTests.vanish (tests : DiscardTests g B u) (hr : 0 < r) : Off g B u := by
  intro X hx hk hn
  generalize he : support X = J
  induction J using Finset.strongInductionOn generalizing X with
  | _ J ih =>
    subst J
    have lo : Lower B u X := by
      intro K hK hs
      exact ih K hs (project X K) (project_mem hx) (g.proper_out hr hs)
        (by rw [project_support hs.1]; exact hK) (project_support hs.1)
    have e (σ : ℚ) (hσ : σ = 1 ∨ σ = -1) : 0 ≤ σ*coordinate B u X := by
      have h : (B.card:ℚ) ≤
          2^(support X).card * (signed B u X ((support X).min' hn) σ).card := by
        exact_mod_cast tests X hx hk hn σ hσ
      rw [signed_eq ((support X).min'_mem hn) lo hσ] at h
      exact (le_add_iff_nonneg_right _).mp h
    linarith [e 1 (.inl rfl),e (-1) (.inr rfl)]

theorem Off.retained (off : Off g B u) (hr : 0 < r) (hx : X ∈ g.keep) :
    (2:ℚ)^r * (ordinary B u X).card = B.card + coordinate B u X := by
  have h := signed_eq (g.fullAxis hr hx ⟨0,hr⟩) (off.lower hr (g.keep_sub hx))
    (σ := 1) (.inl rfl)
  rwa [g.full hr hx,card_univ,Fintype.card_fin,signed_one,one_mul] at h

theorem Off.adjusted (off : Off g B u) (hr : 0 < r) (hx : X ∈ g.keep) (hn : A ≠ 0) :
    (2:ℚ)^r * (signed B u X ⟨0,hr⟩ A.sign).card =
      B.card + A.sign*coordinate B u X := by
  have h := signed_eq (g.fullAxis hr hx ⟨0,hr⟩) (off.lower hr (g.keep_sub hx))
    (sign_cases hn)
  rwa [g.full hr hx,card_univ,Fintype.card_fin] at h

/-! The perturbed tests, including all lower-support products. -/

theorem Frame.term_mem (g : Frame r) (e : Step g.plan.words X Y)
    {i : Fin r} {D : Mask} (hD : D ∈ terms (X i) (Y i)) : D ⊆ range g.height := by
  rcases term_subset hD with hl|hr
  · exact hl.trans (g.on_cube.mp (g.keep_sub (List.mem_toFinset.mpr e.left)) i)
  · exact hr.trans (g.on_cube.mp (g.keep_sub (List.mem_toFinset.mpr e.right)) i)

theorem Off.lower_terms (off : Off g B u) (hr : 0 < r) (e : Step g.plan.words X Y) :
    LowerZero B u X Y := by
  intro Z hz hn nf
  refine off Z (g.on_cube.mpr ?_) (fun hk => nf (g.full hr hk)) hn
  intro i
  rcases hz i with eq|he
  · rw [eq]
    exact empty_subset _
  · exact g.term_mem e he

theorem Transform.tight (t : Transform g B u c) (hr : 0 < r) (h : g.plan.Inside X Y) :
    2^r * (rectangle B u X Y).card = B.card := by
  have e := g.plan.inside_step h
  have box := g.plan.inside_boxes h
  have ht := (g.rows.next e).1 h
  have hz : (∑ Z ∈ grid X Y, row X Y Z * coordinate B u Z) = 0 := by
    calc
      _ = ∑ Z ∈ grid X Y, row X Y Z * g.a Z * c := by
        apply sum_congr rfl
        intro Z hZ
        have m : Z ∈ g.points :=
          g.on_cube.mpr (fun i => g.term_mem e (Fintype.mem_piFinset.mp hZ i))
        have n : Z ≠ origin r := by
          intro eq
          exact (box.full hZ ⟨0,hr⟩).ne_empty (congrFun eq _)
        rw [t.moments Z m n,mul_assoc]
      _ = _ := by rw [← sum_mul,show (∑ Z ∈ grid X Y, row X Y Z * g.a Z) = 0 from ht,zero_mul]
  have he := rectangle_eq hr box (t.vanish.lower_terms hr e)
  rw [hz,add_zero] at he
  exact_mod_cast he

/-! The list of tests actually used in the count. The same rectangle
can occur more than once. The list preserves every occurrence. -/

def pairs : List α → List (α × α)
  | x :: y :: t => (x,y) :: pairs (y :: t)
  | _ => []

theorem pairs_length (l : List α) : (pairs l).length = l.length-1 := by
  induction l with
  | nil => simp [pairs]
  | cons x t ih =>
    cases t with
    | nil => simp [pairs]
    | cons y t => rw [pairs,List.length_cons,ih]; simp

theorem mem_pairs {l : List α} {x y : α} : (x,y) ∈ pairs l ↔ Step l x y := by
  induction l with
  | nil => simp [pairs]
  | cons a t ih =>
    cases t with
    | nil => simp [pairs]
    | cons b t =>
      rw [pairs,List.mem_cons,ih,Step.cons (a := a)]
      simp [or_comm,eq_comm]

theorem pairs_nodup {l : List α} (h : l.Nodup) : (pairs l).Nodup := by
  induction l with
  | nil => simp [pairs]
  | cons a t ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp h
    cases t with
    | nil => simp [pairs]
    | cons b t =>
      rw [pairs,List.nodup_cons]
      exact ⟨fun he => hn (mem_pairs.mp he).left,ih hd⟩

def Frame.tests (d : Frame r) :=
  d.plan.keys.flatMap (fun i => pairs (d.plan.path i))

theorem Frame.num_tests (d : Frame r) : d.tests.length = d.plan.steps := by
  simp only [tests,List.length_flatMap,pairs_length,Plan.steps]

theorem Frame.in_tests (d : Frame r) : (X,Y) ∈ d.tests ↔ d.plan.Inside X Y := by
  simp only [tests,List.mem_flatMap,d.plan.complete,true_and,mem_pairs,Plan.Inside]

def batch (gs : List (Frame r)) (B : Finset α) (U : Frame r → α → Tuple r) :=
  gs.flatMap (fun d => d.tests.map fun z => rectangle B (U d) z.1 z.2)

def count (gs : List (Frame r)) := (gs.map fun d => d.plan.steps).sum
def bits (gs : List (Frame r)) := Nat.clog 2 (count gs + 1)

theorem space (gs : List (Frame r)) : count gs < 2^bits gs :=
  Nat.le_pow_clog (by decide : 1 < 2) _

variable {U : Frame r → α → Tuple r} {E : List (Finset α)} {D : Finset α}

theorem batch_length (gs : List (Frame r)) (B : Finset α) (U : Frame r → α → Tuple r) :
    (batch gs B U).length = count gs := by
  simp only [batch,List.length_flatMap,List.length_map,Frame.num_tests,count]

theorem in_batch : D ∈ batch gs B U ↔
    ∃ d ∈ gs, ∃ X Y, d.plan.Inside X Y ∧ rectangle B (U d) X Y = D := by
  simp only [batch,List.mem_flatMap,List.mem_map,Prod.exists,Frame.in_tests]

theorem batch_in (h : D ∈ batch gs B U) : D ⊆ B := by
  obtain ⟨_,_,_,_,_,rfl⟩ := in_batch.mp h
  exact filter_subset _ _

section Scores

variable [DecidableEq α]

def score (E : List (Finset α)) (x : α) : ℕ :=
  (E.map fun D => if x ∈ D then 1 else 0).sum

theorem score_le (E : List (Finset α)) (x : α) : score E x ≤ E.length := by
  induction E with
  | nil => simp [score]
  | cons d t ih =>
    simp only [score,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    split <;> omega

theorem score_total (h : ∀ D ∈ E, D ⊆ B) :
    (∑ x ∈ B, score E x) = (E.map card).sum := by
  induction E with
  | nil => simp [score]
  | cons d t ih =>
    have e : B.filter (· ∈ d) = d := by
      ext x
      exact mem_filter.trans (and_iff_right_of_imp (fun hx => h d (by simp) hx))
    simp only [score,List.map_cons,List.sum_cons,sum_add_distrib,sum_boole,Nat.cast_id,e]
    rw [← ih (fun D hD => h D (List.mem_cons_of_mem d hD))]
    rfl

theorem score_aligned {n : ℕ} {V : Frame r → Palette n b → Tuple r}
    (h : ∀ d ∈ gs, Aligned (V d)) :
    Aligned (score (batch gs univ V)) := by
  intro i j j'
  unfold score
  congr 1
  apply List.map_congr_left
  intro D hD
  obtain ⟨d,hd,X,Y,_,rfl⟩ := in_batch.mp hD
  simp [rectangle,h d hd i j j']

theorem score_pairs (l : List (Tuple r)) (hd : l.Nodup) {x : α} (hx : x ∈ B) :
    score ((pairs l).map fun z => rectangle B u z.1 z.2) x =
      Nat.card (Hits l (Plan.passes (u x))) := by
  let f (z : Tuple r × Tuple r) := x ∈ rectangle B u z.1 z.2
  let S := (pairs l).toFinset.filter f
  have hs : (S : Set (Tuple r × Tuple r)) =
      {z | Step l z.1 z.2 ∧ Holds (Plan.passes (u x)) z.1 z.2} := by
    ext ⟨a,b⟩
    simp [S,f,mem_pairs,rectangle,hx,Holds,Plan.passes]
  have he : Nat.card (Hits l (Plan.passes (u x))) = S.card := by
    change Nat.card {z : Tuple r × Tuple r | Step l z.1 z.2 ∧ Holds (Plan.passes (u x)) z.1 z.2} = S.card
    rw [← hs]
    change Nat.card ↥S = S.card
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  rw [he,score,List.map_map]
  unfold S
  rw [card_filter,List.sum_toFinset _ (pairs_nodup hd)]
  rfl

/-- The very same per-color score can be evaluated from the directed
products. This identity works for all assignments. -/
theorem Frame.score_products (d : Frame r) :
    ∀ i, ∃ (I : Type) (f : Fintype I) (R : I → Box r Mask),
      @Fintype.card I f + 1 = 2^(r+1) ∧ Tiles (d.plan.path i) R ∧
      ∀ {α : Type} [DecidableEq α] (B : Finset α) (u : α → Tuple r) (x : α), x ∈ B →
        score ((pairs (d.plan.path i)).map fun z => rectangle B u z.1 z.2) x =
          ∑ k : I, ∏ j, Nat.card (LocalHits R (Plan.passes (u x)) k j) ∧
        ∀ k j, Nat.card (LocalHits R (Plan.passes (u x)) k j) ≤ 2^d.height := by
  intro i
  obtain ⟨I,f,R,hc,ht,h⟩ := d.plan.pass_count i
  refine ⟨I,f,R,hc,ht,?_⟩
  intro α _ B u x hx
  rw [score_pairs _ (d.plan.group i).nodup hx]
  exact h _

/-! Binary signals and the low-bit-first averaging circuit. -/

def signal (B : Finset α) (E : List (Finset α)) (j : ℕ) :=
  B.filter fun x => (score E x).testBit j = true

theorem digits (n b : ℕ) :
    (∑ j ∈ range b, 2^j * (if n.testBit j then 1 else 0)) = n % 2^b := by
  induction b with
  | zero => simp [Nat.mod_one]
  | succ b ih =>
    have h := Nat.mod_add_div (n % (2^b*2)) (2^b)
    rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self] at h
    rw [sum_range_succ,ih,pow_succ,Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (n/2^b) with e|e <;> simpa [e] using h

theorem signal_total (h : E.length < 2^b) (B : Finset α) :
    (∑ j ∈ range b, 2^j*(signal B E j).card) = ∑ x ∈ B, score E x := by
  simp only [signal,card_filter,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun x _ =>
    (digits (score E x) b).trans (Nat.mod_eq_of_lt ((score_le E x).trans_lt h)))

theorem aligned_dvd {n : ℕ} {F : List (Finset (Palette n b))} (ha : Aligned (score F))
    (j : ℕ) : 2^b ∣ (signal univ F j).card := by
  let j0 : Fin (2^b) := ⟨0,Nat.pow_pos (by decide)⟩
  let f (i : Fin n) : ℕ := if (score F (i,j0)).testBit j then 1 else 0
  refine ⟨∑ i, f i,?_⟩
  rw [signal,card_filter,Fintype.sum_prod_type,mul_sum]
  apply sum_congr rfl
  intro i _
  simp_rw [fun y => ha i y j0]
  simp [f]

end Scores

theorem total_tight (E : List (Finset α)) {m t : ℕ}
    (h : ∀ D ∈ E, t ≤ m*D.card) :
    E.length*t ≤ m*(E.map card).sum ∧
    (m*(E.map card).sum = E.length*t ↔ ∀ D ∈ E, m*D.card = t) := by
  induction E with
  | nil => simp
  | cons d E ih =>
    have hd := h d (by simp)
    obtain ⟨le,iff⟩ := ih (fun D hD => h D (List.mem_cons_of_mem _ hD))
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,mul_add]
    refine ⟨by omega,?_,?_⟩
    · intro eq D hin
      rcases List.mem_cons.mp hin with rfl|hin
      · omega
      · exact iff.mp (by omega) D hin
    · intro eq
      rw [eq _ (by simp),iff.mpr (fun D hD => eq D (List.mem_cons_of_mem _ hD)),add_comm]

def Half (V W : Finset α) := W ⊆ V ∧ 2*W.card = V.card

theorem half_exists (V : Finset α) (h : 2 ∣ V.card) : ∃ W, Half V W := by
  obtain ⟨W,hw,e⟩ := exists_subset_card_eq (Nat.div_le_self V.card 2)
  exact ⟨W,hw,by rw [e,Nat.mul_div_cancel' h]⟩

section Averages

variable [DecidableEq α]

/-- Each input separately admits an equal split. The output consists of
disjoint copies of the two child sizes. -/
def Average (V S W : Finset α) : Prop :=
  ∃ P Q D, Half V P ∧ Half S Q ∧ D ⊆ W ∧ D.card = P.card ∧ (W \ D).card = Q.card

theorem Average.exact_size {V S W : Finset α} (h : Average V S W) :
    2*W.card = V.card + S.card := by
  obtain ⟨P,Q,D,⟨_,hp⟩,⟨_,hq⟩,hd,e,f⟩ := h
  rw [card_sdiff_of_subset hd] at f
  have := card_le_card hd
  omega

theorem average_exists {V S W : Finset α}
    (hv : 2 ∣ V.card) (hs : 2 ∣ S.card) (hw : 2*W.card = V.card+S.card) :
    Average V S W := by
  obtain ⟨P,hp⟩ := half_exists V hv
  obtain ⟨Q,hq⟩ := half_exists S hs
  obtain ⟨D,hd,e⟩ := exists_subset_card_eq (show P.card ≤ W.card by
    have := hp.2
    omega)
  refine ⟨P,Q,D,hp,hq,hd,e,?_⟩
  rw [card_sdiff_of_subset hd]
  have := hp.2
  have := hq.2
  omega

def acc (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => (acc f j + f j)/2

theorem acc_le {f : ℕ → ℕ} {t : ℕ} (h : ∀ j, f j ≤ t) (j : ℕ) : acc f j ≤ t := by
  induction j with
  | zero => simp [acc]
  | succ j ih => rw [acc]; have := h j; omega

theorem acc_dvd {f : ℕ → ℕ} (h : ∀ j, 2^b ∣ f j) {j : ℕ} (hj : j ≤ b) :
    2^(b-j) ∣ acc f j := by
  induction j with
  | zero => simp [acc]
  | succ j ih =>
    rw [acc]
    apply Nat.dvd_div_of_mul_dvd
    rw [← pow_succ',show b-(j+1)+1 = b-j by omega]
    exact Nat.dvd_add (ih (by omega))
      ((Nat.pow_dvd_pow 2 (Nat.sub_le b j)).trans (h j))

theorem acc_step {f : ℕ → ℕ} (h : ∀ j, 2^b ∣ f j) {j : ℕ} (hj : j < b) :
    2 ∣ acc f j ∧ 2 ∣ f j ∧ 2*acc f (j+1) = acc f j + f j := by
  have even {n : ℕ} (pos : 0 < n) : 2 ∣ 2^n := by
    simpa using Nat.pow_dvd_pow 2 (show 1 ≤ n from pos)
  have h₁ := (even (show 0 < b-j by omega)).trans (acc_dvd h hj.le)
  have h₂ := (even (show 0 < b by omega)).trans (h j)
  exact ⟨h₁,h₂,by rw [acc,Nat.mul_div_cancel' (Nat.dvd_add h₁ h₂)]⟩

/-- Recursive averages and the final prescribed dyadic fraction. -/
structure Circuit (B : Finset α) (E : List (Finset α)) (b r : ℕ) (V : ℕ → Finset α) :
    Prop where
  sub : ∀ j, V j ⊆ B
  empty : V 0 = ∅
  next : ∀ j < b, Average (V j) (signal B E j) (V (j+1))
  target : 2^(b+r) * (V b).card = E.length * B.card

theorem weighted_sum {V : ℕ → Finset α} (zero : V 0 = ∅)
    (steps : ∀ j < b, Average (V j) (signal B E j) (V (j+1))) :
    2^b * (V b).card = ∑ j ∈ range b, 2^j * (signal B E j).card := by
  induction b with
  | zero => simp [zero]
  | succ b ih =>
    rw [sum_range_succ,pow_succ,mul_assoc,(steps b (by omega)).exact_size,mul_add,
      ih (fun j h => steps j (by omega))]

theorem accumulator_total {V : ℕ → Finset α} (zero : V 0 = ∅)
    (steps : ∀ j < b, Average (V j) (signal B E j) (V (j+1)))
    (size : E.length < 2^b) (sub : ∀ D ∈ E, D ⊆ B) :
    2^(b+r) * (V b).card = 2^r * (E.map card).sum := by
  rw [add_comm,pow_add,mul_assoc,weighted_sum zero steps,signal_total size,score_total sub]

theorem Circuit.tight {V : ℕ → Finset α} (circ : Circuit B E b r V)
    (size : E.length < 2^b) (sub : ∀ D ∈ E, D ⊆ B)
    (tests : ∀ D ∈ E, B.card ≤ 2^r*D.card) :
    ∀ D ∈ E, 2^r*D.card = B.card := by
  apply (total_tight E tests).2.mp
  rw [← accumulator_total circ.empty circ.next size sub,circ.target]

/-- The block divisibility suffices for every intermediate split,
including the two separate halves used in each average. -/
theorem circuit_exists (size : E.length < 2^b) (sub : ∀ D ∈ E, D ⊆ B)
    (tight : ∀ D ∈ E, 2^r*D.card = B.card)
    (dv : ∀ j, 2^b ∣ (signal B E j).card) :
    ∃ V, Circuit B E b r V ∧ ∀ j ≤ b, 2^(b-j) ∣ (V j).card := by
  let f := fun j => (signal B E j).card
  have bound (j : ℕ) : acc f j ≤ B.card :=
    acc_le (fun _ => card_le_card (filter_subset _ _)) j
  obtain ⟨V,hV⟩ := Classical.axiomOfChoice
    (r := fun j (W : Finset α) => W ⊆ B ∧ W.card = acc f j)
    (fun j => exists_subset_card_eq (bound j))
  have empty : V 0 = ∅ := card_eq_zero.mp ((hV 0).2.trans rfl)
  have next (j : ℕ) (hj : j < b) : Average (V j) (signal B E j) (V (j+1)) := by
    obtain ⟨v,s,e⟩ := acc_step dv hj
    apply average_exists _ s
    · rw [(hV (j+1)).2,(hV j).2]
      exact e
    · rw [(hV j).2]
      exact v
  refine ⟨V,⟨fun j => (hV j).1,empty,next,?_⟩,?_⟩
  · rw [accumulator_total empty next size sub]
    exact (total_tight E (fun D hD => (tight D hD).ge)).2.mpr tight
  · intro j hj
    rw [(hV j).2]
    exact acc_dvd dv hj

def StepTests (gs : List (Frame r)) (B : Finset α) (U : Frame r → α → Tuple r) :=
  (∀ D ∈ batch gs B U, B.card ≤ 2^r*D.card) ∧
    ∃ V, Circuit B (batch gs B U) (bits gs) r V

theorem StepTests.tight (h : StepTests gs B U) (hg : g ∈ gs) (hin : g.plan.Inside X Y) :
    2^r*(rectangle B (U g) X Y).card = B.card := by
  obtain ⟨tests,V,hV⟩ := h
  exact hV.tight (by rw [batch_length]; exact space gs) (fun _ h => batch_in h)
    tests _ (in_batch.mpr ⟨g,hg,X,Y,hin,rfl⟩)

theorem step_tests {n : ℕ} {V : Frame r → Palette n (bits gs) → Tuple r}
    (hr : 0 < r)
    (hv : ∀ d ∈ gs, Aligned (V d) ∧ Transform d univ (V d) c) :
    StepTests gs univ V := by
  have ht : ∀ D ∈ batch gs univ V, 2^r*D.card = (univ : Finset (Palette n (bits gs))).card := by
    intro D hD
    obtain ⟨d,hd,X,Y,h,rfl⟩ := in_batch.mp hD
    exact (hv d hd).2.tight hr h
  obtain ⟨W,hW,_⟩ := circuit_exists (by rw [batch_length]; exact space gs)
    (fun _ h => batch_in h) ht (aligned_dvd (score_aligned (fun d hd => (hv d hd).1)))
  exact ⟨fun D hD => (ht D hD).ge,W,hW⟩

end Averages

/-! Size comparisons at joins and at the terminal coordinate. -/

variable {t m n R : ℕ} {v : α → Tuple r}

def depth (gs : List (Frame r)) := topWidth gs + bits gs - r
def q (gs : List (Frame r)) (A : ℤ) := period A (topWidth gs) (bits gs)

theorem Connected.depth_eq (conn : Connected r gs 1 A) (hr : 0 < r) :
    r + depth gs = topWidth gs + bits gs :=
  Nat.add_sub_of_le (by have := conn.wide hr; omega)

theorem Connected.depth_pos (conn : Connected r gs 1 A) (hr : 0 < r) : 0 < depth gs := by
  obtain ⟨d,_,he⟩ := conn.span
  have hw : 1 < d.height := by
    have := d.has_markers hr
    unfold Frame.height
    omega
  have h := Nat.mul_lt_mul_of_pos_right hw hr
  rw [one_mul,show d.height * r = topWidth gs from he] at h
  unfold depth
  omega

/-- Divisibility for prescribed dyadic sizes. -/
def Fixed (r b t : ℕ) := 2^(b+r) ∣ t ∧ 2^(r+2) ∣ t

theorem fixed_period (k : ℕ) (A : ℤ) (b : ℕ) (h : r ≤ ℓ) :
    Fixed r b (k*period A ℓ b) := by
  have e : k*period A ℓ b = k*A.natAbs*2^(ℓ+b+2) := by
    rw [period,pow_add _ _ 2]
    ring
  rw [e]
  constructor
  · exact (Nat.pow_dvd_pow 2 (by omega : b+r ≤ ℓ+b+2)).trans (Nat.dvd_mul_left _ _)
  · exact (Nat.pow_dvd_pow 2 (by omega : r+2 ≤ ℓ+b+2)).trans (Nat.dvd_mul_left _ _)

/-- Old ordinary count `m`, new ordinary count `n`. The common sum
must also fit inside the palette. -/
def Bridge (r t m n : ℕ) := 2^r*n+t = 2^r*(2*m) ∧ 2*m ≤ t

theorem bridge_iff (hx : (2:ℚ)^r*m = t+c) {d : ℚ} (hy : (2:ℚ)^r*n = t+d) :
    Bridge r t m n ↔ d = 2*c ∧ 2*m ≤ t := by
  unfold Bridge
  have h : (2:ℚ)^r*(2*m) = 2*(t+c) := by rw [← hx]; ring
  apply and_congr_left'
  constructor
  · intro e
    have he : (2:ℚ)^r*n+t = 2^r*(2*m) := by exact_mod_cast e
    linarith
  · intro e
    exact_mod_cast (show (2:ℚ)^r*n+t = 2^r*(2*m) by linarith)

def Terminal (r t m : ℕ) := 2^(r+2)*m = 5*t

theorem terminal_iff (hx : (2:ℚ)^r*m = t+c) :
    Terminal r t m ↔ 4*c = t := by
  have h : (2:ℚ)^(r+2)*m = 4*(t+c) := by rw [pow_add,← hx]; ring
  constructor
  · intro e
    unfold Terminal at e
    have he : (2:ℚ)^(r+2)*m = 5*t := by exact_mod_cast e
    linarith
  · intro e
    unfold Terminal
    exact_mod_cast (show (2:ℚ)^(r+2)*m = 5*t by linarith)

theorem fit_double (hr : 2 ≤ r) (hx : (2:ℚ)^r*m = t+c) (hc : 4*c ≤ t) :
    2*m ≤ t := by
  have he : 4*m ≤ 2^r*m :=
    Nat.mul_le_mul_right m (Nat.pow_le_pow_right (by decide : 0 < 2) hr)
  have h : 4*(m:ℚ) ≤ (2:ℚ)^r*m := by exact_mod_cast he
  exact_mod_cast (show 2*(m:ℚ) ≤ (t:ℚ) by linarith [Nat.cast_nonneg (α := ℚ) t])

theorem factor_end (k ℓ b : ℕ) (A : ℤ) :
    4*((A:ℚ)*factor k A ℓ b) = (k*period A ℓ b : ℕ) := by
  unfold factor period
  push_cast
  rw [← sign_abs]
  ring

theorem factor_start (k ℓ b : ℕ) (hn : A ≠ 0) :
    (A.sign:ℚ)*factor k A ℓ b = k*(2:ℚ)^(ℓ+b) := by
  unfold factor
  rcases sign_cases hn with h|h <;> rw [h] <;> ring

theorem Transform.bound (t : Transform g B u (factor k A ℓ b)) (hr : 0 < r)
    (hf : |(g.finish:ℚ)| ≤ |(A:ℚ)|) (ht : B.card = k*period A ℓ b) (hx : X ∈ g.keep) :
    4*|coordinate B u X| ≤ B.card := by
  rw [t.moments _ (g.keep_sub hx) (g.keep_nonconstant hr hx),ht,← factor_end]
  have he : 0 ≤ (A:ℚ)*factor k A ℓ b := by
    linarith [factor_end k ℓ b A,Nat.cast_nonneg (α := ℚ) (k*period A ℓ b)]
  rw [← abs_of_nonneg he,abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (((g.bounds hr).2 _).trans hf) (abs_nonneg _)) (by norm_num)

theorem Transform.bridge (s : Transform g B u (factor k A ℓ b))
    (t : Transform g' B v (factor k A ℓ b)) (hr : 2 ≤ r)
    (hf : |(g.finish:ℚ)| ≤ |(A:ℚ)|) (ht : B.card = k*period A ℓ b)
    (hx : X ∈ g.keep) (hy : Y ∈ g'.keep) (e : g'.a Y = 2*g.a X) :
    Bridge r B.card (ordinary B u X).card (ordinary B v Y).card := by
  have pos : 0 < r := by omega
  rw [bridge_iff (s.vanish.retained pos hx) (t.vanish.retained pos hy)]
  constructor
  · rw [s.moments _ (g.keep_sub hx) (g.keep_nonconstant pos hx),
      t.moments _ (g'.keep_sub hy) (g'.keep_nonconstant pos hy),e,mul_assoc]
  · exact fit_double hr (s.vanish.retained pos hx)
      (le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
        (s.bound pos hf ht hx))

/-! The final halving chain. Each tracked child is a subset of its own
parent, including the first excess signal in the signed intersection. -/

structure Excess (M : Finset α) (t r R k : ℕ) (P : ℕ → Finset α) : Prop where
  sub : P 0 ⊆ M
  split : 2^r * M.card = t + 2^r * (P 0).card
  next : ∀ j < R, Half (P j) (P (j+1))
  overlap : (P R).card = k

variable {M : Finset α} {P : ℕ → Finset α}

theorem chain_sized (next : ∀ j < R, Half (P j) (P (j+1))) :
    (P 0).card = 2^R * (P R).card := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [ih (fun j hj => next j (by omega)),← (next R (by omega)).2,pow_succ,mul_assoc]

theorem chain_exists (M : Finset α) (e : M.card = 2^R*k) :
    ∃ P : ℕ → Finset α, P 0 = M ∧
      (∀ j < R, Half (P j) (P (j+1))) ∧ (P R).card = k := by
  induction R generalizing M with
  | zero => exact ⟨fun _ => M,rfl,fun j h => by omega,by simpa using e⟩
  | succ R ih =>
    rw [pow_succ',mul_assoc] at e
    obtain ⟨W,hw⟩ := half_exists M ⟨_,e⟩
    have he : W.card = 2^R*k :=
      Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (hw.2.trans e)
    obtain ⟨Q,hq,hh,hk⟩ := ih W he
    let P : ℕ → Finset α
      | 0 => M
      | j+1 => Q j
    refine ⟨P,rfl,?_,hk⟩
    intro j hj
    cases j with
    | zero => exact (show Half M (Q 0) by rw [hq]; exact hw)
    | succ j => exact hh j (by omega)

theorem Excess.root_size (e : Excess M t r R k P) : (P 0).card = 2^R*k := by
  rw [chain_sized e.next,e.overlap]

theorem Excess.inside (e : Excess M t r R k P) (j : ℕ) (hj : j ≤ R) : P j ⊆ M := by
  induction j with
  | zero => exact e.sub
  | succ j ih => exact (e.next j hj).1.trans (ih (by omega))

theorem Excess.baseline [DecidableEq α] (e : Excess M t r R k P) :
    2^r * (M \ P 0).card = t := by
  rw [card_sdiff_of_subset e.sub,Nat.mul_sub]
  have := e.split
  omega

theorem excess_iff (hx : (2:ℚ)^r * M.card = t+c) :
    (∃ P, Excess M t r R k P) ↔ c = (k:ℚ)*2^(r+R) := by
  have e : (k:ℚ)*2^(r+R) = 2^r*(2^R*(k:ℚ)) := by rw [pow_add]; ring
  rw [e]
  constructor
  · rintro ⟨P,h⟩
    have h' := h.split
    rw [h.root_size] at h'
    have he : (2:ℚ)^r*M.card = t+2^r*(2^R*(k:ℚ)) := by exact_mod_cast h'
    linarith
  · intro hc
    have h : 2^r*M.card = t+2^r*(2^R*k) := by
      rw [hc] at hx
      exact_mod_cast hx
    have le : 2^R*k ≤ M.card := Nat.le_of_mul_le_mul_left
      (show 2^r*(2^R*k) ≤ 2^r*M.card by omega) (Nat.pow_pos (by decide))
    obtain ⟨W,hw,he⟩ := exists_subset_card_eq le
    obtain ⟨P,hp,hn,hk⟩ := chain_exists W he
    exact ⟨P,by rw [hp]; exact hw,by rw [hp,he]; exact h,hn,hk⟩

theorem adjusted_iff (conn : Connected r gs 1 A) (hn : A ≠ 0) (hr : 0 < r)
    (off : Off g B u) :
    (∃ P, Excess (signed B u g.first ⟨0,hr⟩ A.sign) B.card r (depth gs) k P) ↔
      coordinate B u g.first = factor k A (topWidth gs) (bits gs) := by
  rw [excess_iff (off.adjusted hr g.first_mem hn),conn.depth_eq hr]
  constructor
  · intro e
    unfold factor
    rw [← e]
    rcases sign_cases hn with h|h <;> rw [h] <;> ring
  · intro e
    rw [e,factor_start _ _ _ hn]

/-- The exact table conditions on one finite palette. These conditions
refer only to axis labels, sets of colors and natural-number size
comparisons. No Fourier equations are included as hypotheses. -/
structure Table (hr : 0 < r) (gs : List (Frame r)) (A : ℤ) (k : ℕ) (B : Finset α)
    [DecidableEq α] (U : Frame r → α → Tuple r) : Prop where
  fixed : Fixed r (bits gs) B.card
  cells : ∀ d ∈ gs, ∀ x ∈ B, U d x ∈ d.points
  marginal : ∀ d ∈ gs, ∀ i v, v ⊆ range d.height →
    2^d.height * #{x ∈ B | U d x i = v} = B.card
  omitted : ∀ d ∈ gs, DiscardTests d B (U d)
  interior : StepTests gs B U
  boundary : ∀ d ∈ gs, ∀ X Y, Step d.plan.words X Y → ¬ d.plan.Inside X Y →
    Bridge r B.card (ordinary B (U d) X).card (ordinary B (U d) Y).card
  cross : ∀ d e, Step gs d e →
    Bridge r B.card (ordinary B (U d) d.last).card (ordinary B (U e) e.first).card
  terminal : ∀ d, gs.getLast? = some d →
    Terminal r B.card (ordinary B (U d) d.last).card
  edge : ∀ d, gs.head? = some d →
    ∃ P, Excess (signed B (U d) d.first ⟨0,hr⟩ A.sign) B.card r (depth gs) k P

theorem Connected.table_of_transforms (conn : Connected r gs 1 A) (hr : 2 ≤ r)
    (hn : A ≠ 0)
    {V : Frame r → Palette (k*blocks A (topWidth gs)) (bits gs) → Tuple r}
    (hv : ∀ d ∈ gs, Aligned (V d) ∧ Transform d univ (V d)
      (factor k A (topWidth gs) (bits gs))) :
    Table (by omega) gs A k univ V := by
  have pos : 0 < r := by omega
  have ht := palette_card A (topWidth gs) (bits gs) k
  refine ⟨by rw [ht]; exact fixed_period _ _ _ (conn.wide pos),
    fun d hd => (hv d hd).2.cells,fun d hd i _ he => (hv d hd).2.marginal hr i he,
    fun d hd => (hv d hd).2.vanish.tests pos,step_tests pos hv,?_,?_,?_,?_⟩
  · intro d hd X Y e hi
    have h := (hv d hd).2
    exact h.bridge h hr (conn.bounds pos d hd).2 ht (List.mem_toFinset.mpr e.left)
      (List.mem_toFinset.mpr e.right) ((d.rows.next e).2 hi)
  · intro d e he
    exact (hv d he.left).2.bridge (hv e he.right).2 hr (conn.bounds pos d he.left).2 ht
      d.last_mem e.first_mem (by rw [e.initialValue,d.finalValue,conn.link he,
        Int.cast_mul,Int.cast_ofNat])
  · intro d hd
    have h := (hv d (List.mem_of_mem_getLast? hd)).2
    rw [terminal_iff (h.vanish.retained pos d.last_mem),
      h.moments _ (d.keep_sub d.last_mem) (d.keep_nonconstant pos d.last_mem),
      d.finalValue,conn.ends hd,ht]
    exact factor_end _ _ _ _
  · intro d hd
    have h := (hv d (List.mem_of_mem_head? hd)).2
    rw [adjusted_iff conn hn pos h.vanish,
      h.moments _ (d.keep_sub d.first_mem) (d.keep_nonconstant pos d.first_mem),
      d.initialValue,conn.begins hd,Int.cast_one,one_mul]

/-- Explicit palette type and exact label histogram on every grid.
The same block partition works for all tests. -/
theorem Connected.realize (conn : Connected r gs 1 A) (hr : 2 ≤ r)
    (hn : A ≠ 0) (k : ℕ) :
    ∃ V : Frame r → Palette (k*blocks A (topWidth gs)) (bits gs) → Tuple r,
      Table (by omega) gs A k univ V ∧
      ∀ d ∈ gs, Aligned (V d) ∧ Transform d univ (V d)
        (factor k A (topWidth gs) (bits gs)) ∧
        ∀ z ∈ d.points, #{x | V d x = z} = k*2^(bits gs)*d.load A (topWidth gs) z := by
  obtain ⟨V,hv⟩ := conn.allocate (by omega) hn k (bits gs)
  exact ⟨V,conn.table_of_transforms hr hn (fun d hd => ⟨(hv d hd).1,(hv d hd).2.1⟩),hv⟩

/-! Necessity. Start with arbitrary label assignments satisfying the
tests. The low-bit arithmetic forces tightness before any propagation
of Fourier coordinates. -/

theorem Frame.within (g : Frame r) (hr : 0 < r)
    (off : Off g B u)
    (tight : ∀ X Y, g.plan.Inside X Y → 2^r * (rectangle B u X Y).card = B.card)
    (join : ∀ X Y, Step g.plan.words X Y → ¬ g.plan.Inside X Y →
      Bridge r B.card (ordinary B u X).card (ordinary B u Y).card)
    (first : coordinate B u g.first = g.start*c) :
    ∀ X ∈ g.keep, coordinate B u X = g.a X*c := by
  obtain ⟨a,ha,he⟩ := g.represent
  have hm := g.plan.moments (B := B) (u := u) hr (g.has_markers hr) ha
    (fun Z hz hn h => off Z hz (g.omitted.mpr h) hn)
    (fun X Y hi => by exact_mod_cast tight X Y hi)
    (fun X Y e hi => ((bridge_iff
      (off.retained hr (List.mem_toFinset.mpr e.left))
      (off.retained hr (List.mem_toFinset.mpr e.right))).mp (join X Y e hi)).1) g.head
  intro X hx
  rw [hm X (List.mem_toFinset.mp hx),he,first,mul_assoc]

theorem Connected.carry {a z : ℤ} (conn : Connected r gs a z)
    (localEq : ∀ d ∈ gs, coordinate B (U d) d.first = d.start*c →
      ∀ X ∈ d.keep, coordinate B (U d) X = d.a X*c)
    (cross : ∀ d e, Step gs d e →
      coordinate B (U e) e.first = 2*coordinate B (U d) d.last)
    (first : ∀ d, gs.head? = some d → coordinate B (U d) d.first = a*c) :
    ∀ d ∈ gs, ∀ X ∈ d.keep, coordinate B (U d) X = d.a X*c := by
  induction conn with
  | last d =>
    intro x hx
    rw [List.mem_singleton.mp hx]
    exact localEq d (by simp) (first d rfl)
  | @join t z d h ih =>
    have hd := localEq d (by simp) (first d rfl)
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact hd
    apply ih (fun e he => localEq e (List.mem_cons_of_mem _ he))
      (fun e f hef => cross e f (Step.cons.mpr (.inl hef))) _ x hx
    intro e he
    rw [cross d e (Step.cons.mpr (.inr ⟨rfl,he⟩)),hd _ d.last_mem,d.finalValue,
      Int.cast_mul,Int.cast_ofNat,mul_assoc]

namespace Table

variable [DecidableEq α] {hr : 0 < r} (tab : Table hr gs A k B U)

include tab

theorem off (hd : g ∈ gs) : Off g B (U g) := (tab.omitted g hd).vanish hr

theorem coordinates (conn : Connected r gs 1 A) (hn : A ≠ 0) :
    ∀ d ∈ gs, ∀ X ∈ d.keep,
      coordinate B (U d) X = d.a X * factor k A (topWidth gs) (bits gs) := by
  apply conn.carry
  · intro d hd
    exact d.within hr (tab.off hd) (fun _ _ h => tab.interior.tight hd h) (tab.boundary d hd)
  · intro d e he
    exact ((bridge_iff ((tab.off he.left).retained hr d.last_mem)
      ((tab.off he.right).retained hr e.first_mem)).mp (tab.cross d e he)).1
  · intro d hd
    rw [Int.cast_one,one_mul]
    exact (adjusted_iff conn hn hr (tab.off (List.mem_of_mem_head? hd))).mp (tab.edge d hd)

theorem transform (conn : Connected r gs 1 A) (hn : A ≠ 0) (hd : g ∈ gs) :
    Transform g B (U g) (factor k A (topWidth gs) (bits gs)) := by
  refine ⟨tab.cells g hd,?_⟩
  intro Z hz hnz
  by_cases hk : Z ∈ g.keep
  · exact tab.coordinates conn hn g hd Z hk
  have ne : (support Z).Nonempty := by
    by_contra he
    apply hnz
    ext i : 1
    by_contra hi
    exact he ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  rw [(tab.off hd) Z hz hk ne,g.zero_out hk,zero_mul]

/-- The terminal prescription fixes the palette size exactly.
Here k is the number of colors in the last tracked child. -/
theorem exact_period (conn : Connected r gs 1 A) (hn : A ≠ 0) : B.card = k*q gs A := by
  let d := gs.getLast conn.nonempty
  have hd : gs.getLast? = some d := List.getLast?_eq_some_getLast _
  have hm : d ∈ gs := List.getLast_mem _
  have he := (terminal_iff ((tab.off hm).retained hr d.last_mem)).mp (tab.terminal d hd)
  rw [tab.coordinates conn hn d hm _ d.last_mem,d.finalValue,conn.ends hd,factor_end] at he
  exact_mod_cast he.symm

theorem divisible (conn : Connected r gs 1 A) (hn : A ≠ 0) : q gs A ∣ B.card :=
  ⟨k,(tab.exact_period conn hn).trans (mul_comm _ _)⟩

end Table

/-! Fourier inversion also determines each cell count of **any**
feasible table, even if the colors were not initially grouped. -/

theorem parity_comm (X Y : Tuple r) : parity X Y = parity Y X := by
  unfold parity
  exact prod_congr rfl (fun _ _ => w_comm _ _)

theorem recover_count (hs : ∀ x ∈ B, u x ∈ g.points) (hz : Z ∈ g.points) :
    (∑ X ∈ g.points, coordinate B u X * parity X Z) =
      (g.size:ℚ) * #{x ∈ B | u x = Z} := by
  have h (x : α) (hx : x ∈ B) :
      (∑ X ∈ g.points, parity X (u x)*parity X Z) =
        (g.size:ℚ) * (if u x = Z then 1 else 0) := by
    simp_rw [fun X => parity_comm X (u x),fun X => parity_comm X Z]
    rw [Frame.points,ortho (hs x hx) hz,g.size_eq,mul_ite,mul_one,mul_zero]
  simp_rw [coordinate,sum_mul]
  rw [sum_comm,sum_congr rfl h,← mul_sum,sum_boole]

theorem Transform.invert (t : Transform g B u c) (hr : 0 < r) (hz : Z ∈ g.points) :
    (g.size:ℚ) * #{x ∈ B | u x = Z} = B.card + c*g.perturb Z := by
  have h (X : Tuple r) (hx : X ∈ g.points) :
      coordinate B u X * parity X Z =
        (if X = origin r then (B.card:ℚ) else 0) + c*(g.a X * parity X Z) := by
    by_cases h : X = origin r
    · rw [h,coordinate_origin,parity_origin,g.zero_out (g.origin_out hr)]
      simp
    · rw [t.moments _ hx h,ite_eq_right h]
      ring
  have sub : (∑ X ∈ g.points, g.a X * parity X Z) = g.perturb Z := by
    symm
    exact sum_subset g.keep_sub (fun X _ hk => by rw [g.zero_out hk,zero_mul])
  rw [← recover_count t.cells hz,sum_congr rfl h,sum_add_distrib,← mul_sum,sub,
    sum_ite_eq',ite_eq_left (show origin r ∈ g.points from origin_mem _ _)]

theorem Frame.load_identity (g : Frame r) (hr : 0 < r) (hn : A ≠ 0)
    (hf : |(g.finish:ℚ)| ≤ |(A:ℚ)|) (hw : g.width ≤ ℓ) (k b : ℕ) (z : Tuple r) :
    (g.size:ℚ) * ((k*2^b*g.load A ℓ z : ℕ) : ℚ) =
      ((k*period A ℓ b : ℕ):ℚ) + factor k A ℓ b*g.perturb z := by
  have he : (2:ℚ)^(ℓ-g.width)*(g.size:ℚ) = 2^ℓ := by
    rw [size,Nat.cast_pow,Nat.cast_ofNat,pow_sub_mul_pow 2 hw]
  rw [Nat.cast_mul,g.load_cast hr hn hf]
  unfold amplitude factor period
  push_cast
  rw [pow_add,← he]
  ring

theorem Table.histogram [DecidableEq α] {hr : 0 < r} (tab : Table hr gs A k B U)
    (conn : Connected r gs 1 A) (hn : A ≠ 0) (hd : g ∈ gs) (hz : Z ∈ g.points) :
    #{x ∈ B | U g x = Z} = k*2^(bits gs)*g.load A (topWidth gs) Z := by
  have he := (tab.transform conn hn hd).invert hr hz
  rw [tab.exact_period conn hn,q,
    ← g.load_identity hr hn (conn.bounds hr g hd).2 (width_le hd)] at he
  have pos : (0:ℚ) < (g.size:ℚ) := by
    rw [Frame.size]
    exact_mod_cast (Nat.pow_pos (n := g.width) (by decide : 0<2))
  exact_mod_cast mul_left_cancel₀ pos.ne' he

theorem blocks_pos (hn : A ≠ 0) : 0 < blocks A ℓ :=
  Nat.mul_pos (Nat.mul_pos (by decide) (Int.natAbs_pos.mpr hn)) (Nat.pow_pos (by decide))

theorem q_pos (gs : List (Frame r)) (hn : A ≠ 0) : 0 < q gs A := period_pos hn

namespace Frame

variable (g : Frame r)

/-- The inverse transform with the signed terminal coefficient
in the denominator. -/
def fraction (A : ℤ) (z : Tuple r) : ℚ :=
  (1 + g.perturb z / (4*A)) / g.size

theorem size_pos : (0:ℚ) < g.size :=
  Nat.cast_pos.mpr (Nat.pow_pos (by decide))

theorem fraction_eq (hr : 0 < r) (hn : A ≠ 0) (hf : |(g.finish:ℚ)| ≤ |(A:ℚ)|)
    (hw : g.width ≤ ℓ) (z : Tuple r) :
    g.fraction A z = (g.load A ℓ z:ℚ) / blocks A ℓ := by
  have h := g.load_identity hr hn hf hw 1 0 z
  have e := factor_end 1 ℓ 0 A
  rw [period_blocks] at e h
  simp only [pow_zero,mul_one,one_mul] at h e
  have ne : 4*(A:ℚ) ≠ 0 := mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hn)
  rw [fraction,div_eq_div_iff g.size_pos.ne' (Nat.cast_ne_zero.mpr (blocks_pos hn).ne'),
    mul_comm (g.load A ℓ z : ℚ),h,add_mul,one_mul]
  congr 1
  calc
    _ = (g.perturb z / (4*A) * (4*A)) * factor 1 A ℓ 0 := by rw [← e]; ring
    _ = _ := by rw [div_mul_cancel₀ _ ne,mul_comm]

theorem fraction_total (hr : 0 < r) (hn : A ≠ 0) (hf : |(g.finish:ℚ)| ≤ |(A:ℚ)|) :
    (∑ z ∈ g.points, g.fraction A z) = 1 := by
  simp_rw [g.fraction_eq hr hn hf (le_refl g.width)]
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul,← Nat.cast_sum,g.total_load hr hn hf le_rfl,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (blocks_pos hn).ne')]

theorem fraction_bounds (hr : 0 < r) (hn : A ≠ 0)
    (hf : |(g.finish:ℚ)| ≤ |(A:ℚ)|) (z : Tuple r) :
    1 / (2*(g.size:ℚ)) ≤ g.fraction A z ∧ g.fraction A z ≤ 3 / (2*(g.size:ℚ)) := by
  have hs := mul_pos (by norm_num : (0:ℚ)<2) g.size_pos
  have hb : (0:ℚ) < blocks A g.width := Nat.cast_pos.mpr (blocks_pos hn)
  obtain ⟨lo,hi⟩ := g.load_range hr hn hf (le_refl g.width) z
  rw [g.fraction_eq hr hn hf (le_refl g.width),div_le_div_iff₀ hs hb,div_le_div_iff₀ hb hs,
    one_mul,mul_comm (g.load A g.width z:ℚ)]
  exact_mod_cast And.intro lo hi

end Frame

theorem Table.fraction [DecidableEq α] {hr : 0 < r} (tab : Table hr gs A k B U)
    (conn : Connected r gs 1 A) (hn : A ≠ 0) (hd : g ∈ gs) (hz : Z ∈ g.points)
    (ht : 0 < B.card) :
    (#{x ∈ B | U g x = Z} : ℚ) / B.card = g.fraction A Z := by
  have h := conn.bounds hr g hd
  rw [g.fraction_eq hr hn h.2 (width_le hd),div_eq_div_iff
    (Nat.cast_ne_zero.mpr ht.ne') (Nat.cast_ne_zero.mpr (blocks_pos hn).ne'),
    tab.histogram conn hn hd hz,tab.exact_period conn hn,q,period_blocks]
  push_cast
  ring

/-! Exact period at the level of the color tables. A finite palette may
be a subset of a larger ambient color type. -/

def Feasible (hr : 0 < r) (gs : List (Frame r)) (A : ℤ) (t k : ℕ) : Prop :=
  ∃ (α : Type) (_ : DecidableEq α) (B : Finset α) (U : Frame r → α → Tuple r),
    B.card = t ∧ Table hr gs A k B U

theorem Connected.feasible_iff (conn : Connected r gs 1 A) (hn : A ≠ 0)
    (hr : 2 ≤ r) (t k : ℕ) :
    Feasible (by omega) gs A t k ↔ t = k*q gs A := by
  constructor
  · rintro ⟨α,_,B,U,rfl,tab⟩
    exact tab.exact_period conn hn
  · intro e
    obtain ⟨V,tab,_⟩ := conn.realize hr hn k
    exact ⟨Palette (k*blocks A (topWidth gs)) (bits gs),inferInstance,univ,V,
      (palette_card _ _ _ _).trans e.symm,tab⟩

theorem Connected.spectrum (conn : Connected r gs 1 A) (hn : A ≠ 0)
    (hr : 2 ≤ r) (t : ℕ) :
    (∃ k, Feasible (by omega) gs A t k) ↔ q gs A ∣ t := by
  simp only [conn.feasible_iff hn hr,dvd_def,mul_comm (q gs A)]

theorem Connected.minimum (conn : Connected r gs 1 A) (hn : A ≠ 0) (hr : 2 ≤ r) :
    Feasible (by omega) gs A (q gs A) 1 ∧
    ∀ t k, 0 < t → Feasible (by omega) gs A t k → q gs A ≤ t ∧ 0 < k := by
  refine ⟨(conn.feasible_iff hn hr _ _).mpr (one_mul _).symm,?_⟩
  intro t k ht h
  have e := (conn.feasible_iff hn hr _ _).mp h
  refine ⟨Nat.le_of_dvd ht ((conn.spectrum hn hr t).mp ⟨k,h⟩),?_⟩
  rw [e] at ht
  exact Nat.pos_of_mul_pos_right ht

theorem abs_le_q (gs : List (Frame r)) (A : ℤ) : |(A:ℚ)| ≤ q gs A := by
  rw [← cast_abs]
  exact_mod_cast (show A.natAbs ≤ q gs A from
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 2))))

/-- Every nonempty list of sufficiently large grid heights admits
concrete frame plans with the same step and group bounds as in
`ColorFamilies`. For these plans the color tables have exactly the
claimed period. The last inequality is the denominator lower bound
before accounting for the cost of converting tables to graph vertices. -/
theorem table_grids (hr : 2 ≤ r) :
    ∃ h₀, ∀ hs : List ℕ, hs ≠ [] → (∀ h ∈ hs, h₀ ≤ h) →
      ∃ (gs : List (Frame r)) (A : ℤ),
        gs.map Frame.height = hs ∧ gs.Nodup ∧ (∀ d ∈ gs, d.Efficient) ∧
        Connected r gs 1 A ∧ A ≠ 0 ∧ 0 < depth gs ∧ 0 < q gs A ∧
        (∀ t k, Feasible (by omega) gs A t k ↔ t = k*q gs A) ∧
        (2:ℚ)^(hs.map (halfWeight r)).sum ≤
          2^((2*r+2)*(hs.map (volume r)).sum) * (q gs A:ℚ) := by
  have pos : 0 < r := by omega
  obtain ⟨h₀,h⟩ := joined_grids pos
  refine ⟨h₀,fun hs hn hh => ?_⟩
  obtain ⟨A,c,ne,lower⟩ := h hs hn hh
  obtain ⟨gs,e,conn,eff⟩ := frames_of_joined c
  exact ⟨gs,A,e,conn.distinct pos (by decide),eff,conn,ne,conn.depth_pos pos,q_pos _ ne,
    conn.feasible_iff ne hr,lower.trans (mul_le_mul_of_nonneg_left
      (abs_le_q gs A) (pow_pos (by norm_num) _).le)⟩

end Theory.ColorInverse
