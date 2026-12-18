module
public import Theory.ColorFamilies
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The coloring construction at every order

For a scale s with
(2^r)^(2s) ≤ n < (2^r)^(2s+2), use base 2^r digits and omit those
strictly below s. Reserving 3⌊n/s²⌋ slots leaves room for the extra
tests and any overhead at most s^d 2^(2s+1), for each fixed d.

The object counted here is the triangular system, with its raw masks,
ordered groups and omitted tuples. Tests are charged one per step and
two per nonconstant discarded tuple. A separate overhead budget is
available for controls. The graph implementation and the conversion
from integer growth to the least coloring multiplicity are separate.
-/

@[expose] public section
noncomputable section
namespace Theory.ColorPadding

open Theory.ColorFamilies

variable {r H s n h t : ℕ}

def base (r : ℕ) := 2^r

theorem base_ge (hr : 0 < r) : 2 ≤ base r :=
  (pow_one (2:ℕ)).symm.le.trans (Nat.pow_le_pow_right (by decide) hr)

theorem vol (r h : ℕ) : volume r h = (base r)^h := by
  rw [volume,base,← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm]

theorem vol_pos (r h : ℕ) : 0 < volume r h :=
  Nat.pow_pos (Nat.pow_pos (by decide))

theorem vol_step (r h : ℕ) : volume r (h+1) = base r * volume r h := by
  rw [vol, vol, pow_succ']

theorem vol_mono (r : ℕ) {h i : ℕ} (hhi : h ≤ i) : volume r h ≤ volume r i := by
  rw [vol,vol]
  exact Nat.pow_le_pow_right (Nat.pow_pos (by decide)) hhi

def mass (r : ℕ) (hs : List ℕ) := (hs.map (volume r)).sum

def levelSum (r : ℕ) (hs : List ℕ) := (hs.map fun h => volume r h * h).sum

def weight (r : ℕ) (hs : List ℕ) := (hs.map (halfWeight r)).sum

theorem mass_digit (r h k : ℕ) (l : List ℕ) :
    mass r (List.replicate k h ++ l) = k * volume r h + mass r l := by
  simp [mass,List.sum_replicate]

theorem level_digit (r h k : ℕ) (l : List ℕ) :
    levelSum r (List.replicate k h ++ l) = k * (volume r h * h) + levelSum r l := by
  simp [levelSum,List.sum_replicate]

/-- Volume and weighted volume from a base expansion with bounded digits. -/
structure Digits (r s H n : ℕ) (l : List ℕ) : Prop where
  widths : ∀ h ∈ l, s ≤ h ∧ h < H
  count : ∀ h, l.count h < base r
  len : l.length ≤ H * base r
  fits : mass r l ≤ n
  omitted : n < mass r l + volume r s
  top : l ≠ [] → ∃ h ∈ l, mass r l < base r * volume r h
  loss : mass r l * H ≤ levelSum r l + 2 * volume r H

private theorem empty_digits (hr : 0 < r) (s H : ℕ) (hn : n < volume r s) :
    Digits r s H n [] := by
  have hb := base_ge hr
  constructor
  · simp
  · simpa using (show 0 < base r by omega)
  · simp
  · simp [mass]
  · simpa [mass] using hn
  · simp
  · simp [mass]

theorem digits (hr : 0 < r) (s H : ℕ) (hn : n < volume r H) :
    ∃ l, Digits r s H n l := by
  have hb := base_ge hr
  induction H generalizing n with
  | zero =>
    exact ⟨[], empty_digits hr s 0 (hn.trans_le (vol_mono r (Nat.zero_le s)))⟩
  | succ H ih =>
    by_cases large : s ≤ H
    · let k := n / volume r H
      let a := n % volume r H
      have lt : a < volume r H := Nat.mod_lt _ (vol_pos r H)
      have split : k * volume r H + a = n := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
      have cap : k < base r := by
        apply (Nat.div_lt_iff_lt_mul (vol_pos r H)).mpr
        rwa [vol_step] at hn
      obtain ⟨l,hL⟩ := ih lt
      let z := List.replicate k H ++ l
      have eq : mass r z = k * volume r H + mass r l := mass_digit _ _ _ _
      have fits : mass r z ≤ n := by have := hL.fits; omega
      refine ⟨z,?_,?_,?_,fits,?_,?_,?_⟩
      · intro i hi
        rcases List.mem_append.mp hi with u|u
        · rw [(List.mem_replicate.mp u).2]
          exact ⟨large,Nat.lt_succ_self H⟩
        · have := hL.widths i u; omega
      · intro i
        have := hL.count i
        unfold z
        rw [List.count_append,List.count_replicate]
        by_cases e : H = i
        · have non : H ∉ l := fun h => (Nat.lt_irrefl _ (hL.widths H h).2)
          subst i
          simpa [List.count_eq_zero_of_not_mem non] using cap
        · simpa [e] using this
      · unfold z
        rw [List.length_append,List.length_replicate,Nat.succ_mul]
        have := hL.len; omega
      · have := hL.omitted; omega
      · intro ne
        by_cases kz : k = 0
        · have ez : z = l := by simp [z,kz]
          rw [ez] at ne ⊢
          exact hL.top ne
        · refine ⟨H,List.mem_append.mpr (.inl (List.mem_replicate.mpr ⟨kz,rfl⟩)),?_⟩
          rw [← vol_step]
          exact fits.trans_lt hn
      · have lo := hL.loss
        have enough : 2 * volume r H ≤ volume r (H+1) := by
          rw [vol_step]; exact Nat.mul_le_mul_right _ hb
        have step : mass r z * H ≤ levelSum r z + 2 * volume r H := by
          rw [eq, Nat.add_mul, Nat.mul_assoc]
          change _ ≤ levelSum r (List.replicate k H ++ l) + _
          rw [level_digit]
          omega
        rw [Nat.mul_succ]
        omega
    · exact ⟨[],empty_digits hr s (H+1) (hn.trans_le (vol_mono r (by omega)))⟩

theorem level_le (r : ℕ) (l : List ℕ) :
    r * levelSum r l ≤ 2 * weight r l + mass r l := by
  induction l with
  | nil => simp [levelSum,weight,mass]
  | cons h l ih =>
    have hv := vol_pos r h
    have step : r * (volume r h * h) ≤ 2 * halfWeight r h + volume r h := by
      rw [Nat.mul_left_comm, halfWeight]
      have := Nat.div_add_mod (volume r h * (r * h)) 2
      have := Nat.mod_lt (volume r h * (r * h)) (by decide : 0 < 2)
      omega
    change r * (volume r h * h + levelSum r l) ≤
      2 * (halfWeight r h + weight r l) + (volume r h + mass r l)
    rw [Nat.mul_add, Nat.mul_add]
    omega

def reserve (s n : ℕ) := n / s^2
def slots (s n : ℕ) := n - 3 * reserve s n
def topLevel (s : ℕ) := 2*s + 2
def allowance (d s : ℕ) := s^d * 2^(2*s+1)

/-- A polynomial number of controls times the longest axis fits in
the reserved slots. The same envelope raised to any fixed power t
fits in n if the number of axes is at least 2t. -/
theorem allowance_bound {d : ℕ} (hr : 2 ≤ r)
    (hs : 4 ≤ s) (fit : 2^(2*(d+3)+4) ≤ s) (low : volume r (2*s) ≤ n) :
    2 * allowance d s * s^2 ≤ n ∧
    ∀ t, 2*t ≤ r → (allowance d s)^t ≤ n := by
  have h2 : 0 < s := by omega
  have hs' := powers_fit fit
  have hpoly : 4*s^d*s^2 ≤ 2^s := by
    calc
      _ ≤ s*s^d*s^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hs)
      _ = s^(d+3) := by rw [← pow_succ',← pow_add]
      _ ≤ _ := hs'
  have hexp : 2 * allowance d s * s^2 ≤ 2^(3*s) := by
    calc
      _ = (4*s^d*s^2)*2^(2*s) := by unfold allowance; rw [pow_succ]; ring
      _ ≤ 2^s * 2^(2*s) := Nat.mul_le_mul_right _ hpoly
      _ = _ := by rw [← pow_add]; congr 1; omega
  have hlo : 2^(2*s*r) ≤ n := by rw [pow_mul]; exact low
  constructor
  · have h := Nat.mul_le_mul_left (2*s) hr
    exact hexp.trans ((Nat.pow_le_pow_right (by decide) (by omega : 3*s ≤ 2*s*r)).trans hlo)
  · intro t ht
    have aux := Nat.mul_le_mul_left (2*allowance d s) (show 1 ≤ s^2 from Nat.pow_pos h2)
    have h₁ : allowance d s ≤ 2^(3*s) := by omega
    have h₂ : 3*s*t ≤ 2*s*r := by
      have h := Nat.mul_le_mul_left s ht
      nlinarith
    exact (Nat.pow_le_pow_left h₁ t).trans (by
      rw [← pow_mul]
      exact (Nat.pow_le_pow_right (by decide) h₂).trans hlo)

theorem room {d : ℕ} (hr : 2 ≤ r)
    (hs : 4 ≤ s) (fit : 2^(2*(d+3)+4) ≤ s) (low : volume r (2*s) ≤ n) :
    allowance d s ≤ reserve s n ∧ volume r s ≤ reserve s n ∧
    16 * reserve s n ≤ n := by
  have hp : 0 < s := by omega
  have hsq : 0 < s^2 := Nat.pow_pos hp
  have hsmall : s^2 ≤ volume r s := by
    have step := Nat.pow_le_pow_right hp (by omega : 2 ≤ d+3)
    have up := Nat.pow_le_pow_right (show 0 < 2^s from Nat.pow_pos (by decide)) (by omega : 1 ≤ r)
    rw [pow_one] at up
    exact step.trans ((powers_fit fit).trans up)
  have hd : 16 ≤ s^2 := (show 16 = (4:ℕ)^2 by rfl).le.trans (Nat.pow_le_pow_left hs 2)
  unfold reserve
  refine ⟨(Nat.le_div_iff_mul_le hsq).mpr ?_, (Nat.le_div_iff_mul_le hsq).mpr ?_,
    (Nat.mul_le_mul_right _ hd).trans (Nat.mul_div_le _ _)⟩
  · have h := (allowance_bound hr hs fit low).1
    rw [Nat.mul_assoc] at h
    omega
  · have e : volume r s * volume r s = volume r (2*s) := by
      rw [vol,vol,←pow_add,two_mul]
    exact (Nat.mul_le_mul_left _ hsmall).trans (e.le.trans low)

theorem scale_exists (hr : 2 ≤ r) {s₀ : ℕ} (hn : volume r (2*s₀) ≤ n) :
    ∃ s ≥ s₀, volume r (2*s) ≤ n ∧ n < volume r (topLevel s) := by
  have hb := base_ge (show 0 < r by omega)
  have hn' : 0 < n := (vol_pos r _).trans_le hn
  have pow (i : ℕ) : volume r (2*i) = (base r ^ 2)^i := by rw [vol, pow_mul]
  have hi : 1 < base r ^ 2 := by nlinarith
  rw [pow] at hn
  let s := Nat.log (base r ^ 2) n
  refine ⟨s,Nat.le_log_of_pow_le hi hn,?_,?_⟩
  · rw [pow]; exact Nat.pow_log_le_self _ hn'.ne'
  · rw [show topLevel s = 2 * (s+1) by unfold topLevel; ring,pow]
    exact Nat.lt_pow_succ_log_self hi _

/-- The retained high digits use almost the full volume while leaving
the required slack for all controls and discarded rows. -/
theorem spare {d : ℕ} {l : List ℕ} (hr : 2 ≤ r)
    (hs : 4 ≤ s) (fit : 2^(2*(d+3)+4) ≤ s) (low : volume r (2*s) ≤ n)
    (D : Digits r s (topLevel s) (slots s n) l) :
    l ≠ [] ∧ mass r l + 3 * reserve s n ≤ n ∧ n ≤ 2 * mass r l ∧
    (n - mass r l) * s^2 ≤ 4 * n ∧ allowance d s * s^2 ≤ mass r l := by
  obtain ⟨_,block,unused⟩ := room hr hs fit low
  have fits := D.fits
  have om := D.omitted
  have pos := (vol_pos r _).trans_le low
  unfold slots at fits om
  have half : n ≤ 2 * mass r l := by omega
  refine ⟨?_,by omega, half, ?_, ?_⟩
  · rintro rfl; simp [mass] at half; omega
  · have aux : reserve s n * s^2 ≤ n := by
      rw [Nat.mul_comm]; exact Nat.mul_div_le _ _
    have h := Nat.mul_le_mul_right (s^2) (show n - mass r l ≤ 4 * reserve s n by omega)
    rw [Nat.mul_assoc] at h
    omega
  · have h := (allowance_bound hr hs fit low).1
    rw [Nat.mul_assoc] at h; omega

def widthLoss (r : ℕ) := 1 + 4*r + 2*r*(base r)^2

/-- The contribution of the omitted volume and all digits below the
leading digit to the doubled weight is O(n). -/
theorem weight_cost {l : List ℕ} (hs : 4 ≤ s)
    (low : volume r (2*s) ≤ n)
    (D : Digits r s (topLevel s) (slots s n) l)
    (loss : (n - mass r l) * s^2 ≤ 4 * n) :
    n * (r * topLevel s) ≤ 2 * weight r l + widthLoss r * n := by
  have hi : topLevel s ≤ s^2 := by unfold topLevel; nlinarith
  have missed := (Nat.mul_le_mul_left (n - mass r l) hi).trans loss
  have fits := D.fits.trans (Nat.sub_le _ _)
  have remaining := D.loss
  have full : n * topLevel s ≤ levelSum r l + 2 * volume r (topLevel s) + 4*n := by
    rw [Nat.sub_mul] at missed
    omega
  have v : volume r (topLevel s) ≤ base r^2 * n := by
    calc
      _ = base r^2 * volume r (2*s) := by rw [vol,vol,topLevel,pow_add,Nat.mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ low
  have w := level_le r l
  calc
    _ = r * (n * topLevel s) := by rw [Nat.mul_left_comm]
    _ ≤ r * (levelSum r l + 2 * (base r^2*n) + 4*n) :=
      Nat.mul_le_mul_left _ (by omega)
    _ = r * levelSum r l + 2*r*(base r)^2*n + 4*r*n := by ring
    _ ≤ 2 * weight r l + n + 2*r*(base r)^2*n + 4*r*n := by omega
    _ = _ := by unfold widthLoss; ring

def exponentLoss (r : ℕ) := widthLoss r + 2*(2*r+2)

/-- Power form of log₂ |a_N| ≥ n log₂(n)/2 − O_r(n). -/
theorem price_power {l : List ℕ} {z : ℤ} (hs : 4 ≤ s)
    (low : volume r (2*s) ≤ n) (high : n < volume r (topLevel s))
    (D : Digits r s (topLevel s) (slots s n) l)
    (loss : (n - mass r l) * s^2 ≤ 4 * n)
    (growth : (2:ℚ)^weight r l ≤ 2^((2*r+2)*mass r l)*|(z:ℚ)|) :
    (n:ℚ)^n ≤ 2^(exponentLoss r*n) * (z:ℚ)^2 := by
  have wh := weight_cost hs low D loss
  have m := D.fits.trans (Nat.sub_le _ _)
  have h₁ : (n:ℚ) ≤ 2^(r * topLevel s) := by
    rw [vol,base,← pow_mul] at high
    exact_mod_cast high.le
  have h₂ : (2:ℚ)^weight r l ≤ 2^((2*r+2)*n)*|(z:ℚ)| :=
    growth.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ m)) (abs_nonneg _))
  calc
    _ ≤ ((2:ℚ)^(r * topLevel s))^n := pow_le_pow_left₀ (by positivity) h₁ _
    _ = 2^(n * (r * topLevel s)) := by rw [← pow_mul, Nat.mul_comm]
    _ ≤ 2^(2 * weight r l + widthLoss r * n) := pow_le_pow_right₀ (by norm_num) wh
    _ = (2^weight r l)^2 * 2^(widthLoss r * n) := by
      rw [pow_add,Nat.mul_comm 2, pow_mul]
    _ ≤ (2^((2*r+2)*n)*|(z:ℚ)|)^2 * 2^(widthLoss r * n) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₂ _) (by positivity)
    _ = _ := by
      rw [mul_pow, sq_abs, ← pow_mul, exponentLoss, Nat.add_mul (widthLoss r), pow_add,
        show 2*(2*r+2)*n = (2*r+2)*n*2 by ring]
      ring

/-! ## Counting actual tests -/

def tailLength (r h : ℕ) := h - 2*(8*markerCount r h)

def kept (r h : ℕ) :=
  let L := markerCount r h
  Nat.card (Retained (8*L) (tailLength r h) L r)

def groups (r h : ℕ) :=
  let L := markerCount r h
  Nat.card (Key (8*L) (tailLength r h) L r)

def steps (r h : ℕ) := kept r h - groups r h
def discarded (r h : ℕ) := volume r h - kept r h
def tests (r h : ℕ) := steps r h + 2 * (discarded r h - 1)

def testCount (r : ℕ) (l : List ℕ) := (l.map (tests r)).sum
def stepCount (r : ℕ) (l : List ℕ) := (l.map (steps r)).sum

theorem rows_count {u v : ℤ} (eq : GridRows r h u v) :
    ∃ S : Plan (8*markerCount r h) (tailLength r h) (markerCount r h) r,
      S.steps = steps r h ∧ S.words.length = kept r h ∧
      S.keys.length = groups r h ∧
      (volume r h - S.steps)*h^2 ≤ (r+2)*volume r h := by
  obtain ⟨b,S,_,width,_,loss,_⟩ := eq
  have he : b = tailLength r h := by unfold tailLength; omega
  subst b
  exact ⟨S,(Nat.eq_sub_of_add_eq S.steps_exact),S.words_length,S.keys_length,loss⟩

/-- Every grid on the joined list is an actual solution for some
incoming and outgoing integers. -/
theorem grid_at {l : List ℕ} {u v : ℤ} (j : Joined r l u v)
    (mem : h ∈ l) : ∃ a b, GridRows r h a b := by
  induction j with
  | last row =>
    rw [List.mem_singleton] at mem
    subst h; exact ⟨_,_,row⟩
  | join row _ ih =>
    rcases List.mem_cons.mp mem with e|e
    · subst h; exact ⟨_,_,row⟩
    exact ih e

theorem grid_tests (hr : 0 < r) (hs : 2*(r+2) ≤ s)
    (le : s ≤ h) {a b : ℤ} (row : GridRows r h a b) :
    2 * steps r h ≥ volume r h ∧ steps r h ≤ volume r h ∧
    tests r h * s^2 ≤ volume r h * s^2 + volume r h := by
  obtain ⟨S,count,len,_,loss⟩ := rows_count row
  rw [count] at loss
  have wide : 2*(8*markerCount r h) + tailLength r h = h := by
    obtain ⟨w,_,_,width,_⟩ := row
    unfold tailLength; omega
  have hh : 2 ≤ h := by omega
  have card : kept r h ≤ volume r h := by
    have v := S.words_le
    rw [wide, len] at v
    exact v
  have hcut : discarded r h * h^3 ≤ (r+1)*volume r h :=
    cubic_discards hr hh (marker_scale hh r) wide
  have hs2 : 2*(r+2) ≤ h^2 := by nlinarith
  have step := Nat.mul_le_mul_left (volume r h - steps r h) hs2
  have lo : volume r h ≤ 2 * steps r h := by
    have bound : (volume r h - steps r h)*2*(r+2) ≤ volume r h * (r+2) := by
      rw [Nat.mul_assoc, Nat.mul_comm (volume r h) (r+2)]
      exact step.trans loss
    have := Nat.le_of_mul_le_mul_right bound (by omega)
    omega
  have up : steps r h ≤ kept r h := Nat.sub_le _ _
  refine ⟨lo, up.trans card, ?_⟩
  have small : discarded r h * s^2 ≤ volume r h := by
    have h₁ : (discarded r h * s^2)*h ≤ volume r h * h := by
      rw [Nat.mul_assoc]
      calc
        _ ≤ discarded r h * h^3 := by
          rw [pow_succ h 2]
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left le _))
        _ ≤ _ := hcut.trans (by rw [Nat.mul_comm (r+1)]; exact Nat.mul_le_mul_left _ (by omega))
    exact Nat.le_of_mul_le_mul_right h₁ (by omega)
  have count' : tests r h ≤ volume r h + discarded r h := by
    unfold tests discarded; omega
  exact (Nat.mul_le_mul_right (s^2) count').trans (by rw [Nat.add_mul]; omega)

theorem list_tests (hr : 0 < r) (hs : 2*(r+2) ≤ s) {l : List ℕ}
    (good : ∀ h ∈ l, s ≤ h ∧ ∃ u v, GridRows r h u v) :
    mass r l ≤ 2 * stepCount r l ∧ stepCount r l ≤ mass r l ∧
    testCount r l * s^2 ≤ mass r l * s^2 + mass r l := by
  induction l with
  | nil => simp [stepCount,testCount,mass]
  | cons x xs ih =>
    obtain ⟨hle,_,_,row⟩ := good x List.mem_cons_self
    obtain ⟨a,b,c⟩ := grid_tests hr hs hle row
    obtain ⟨d,e,f⟩ := ih fun i hi => good i (List.mem_cons_of_mem _ hi)
    have V : mass r (x::xs) = volume r x + mass r xs := rfl
    have W : stepCount r (x::xs) = steps r x + stepCount r xs := rfl
    have T : testCount r (x::xs) = tests r x + testCount r xs := rfl
    rw [V,W,T,Nat.add_mul,Nat.add_mul (volume r x)]
    omega

/-- Test and control counts available at order n. The integer d is
any fixed polynomial degree used in the separate control count. -/
structure Account (r d n s : ℕ) (l : List ℕ) (z : ℤ) : Prop where
  low : volume r (2*s) ≤ n
  high : n < volume r (topLevel s)
  nonempty : l ≠ []
  levels : Digits r s (topLevel s) (slots s n) l
  rows : Joined r l 1 z
  enough : n ≤ 2 * mass r l
  near : (n - mass r l) * s^2 ≤ 4 * n
  small : allowance d s * s^2 ≤ mass r l
  cover : ∀ t, 2*t ≤ r → (allowance d s)^t ≤ n
  tests_fit : testCount r l + allowance d s ≤ n
  steps_fit : mass r l ≤ 2 * stepCount r l ∧ stepCount r l ≤ mass r l
  nonzero : z ≠ 0
  exponent : (n:ℚ)^n ≤ 2^(exponentLoss r*n) * (z:ℚ)^2

theorem fit_total {a x m : ℕ} (hs : 0 < s)
    (cap : m + 3 * reserve s n ≤ n) (ha : a ≤ reserve s n)
    (upper : x * s^2 ≤ m * s^2 + m) : x + a ≤ n := by
  have ex : x - m ≤ reserve s n := by
    apply (Nat.le_div_iff_mul_le (Nat.pow_pos hs)).mpr
    rw [Nat.sub_mul]
    omega
  omega

/-- At every sufficiently large integer n there is a sequence of actual
grid systems that fits n including the overhead in Account. The scale s
can be required to exceed any constant. The exponent loss depends only
on the number of axes, even as the fixed overhead degree varies. -/
theorem every_order (hr : 2 ≤ r) (d s₀ : ℕ) :
    ∃ n₀, ∀ n ≥ n₀, ∃ s ≥ s₀, ∃ l z, Account r d n s l z := by
  have hr' : 0 < r := by omega
  obtain ⟨h₀,p⟩ := joined_grids hr'
  let cutoff := s₀+h₀+2*(r+2)+2^(2*(d+3)+4)
  refine ⟨volume r (2*cutoff),fun n hn => ?_⟩
  obtain ⟨s,hs,low,high⟩ := scale_exists hr hn
  have floor : s₀+h₀+2*(r+2) ≤ s :=
    (Nat.le_add_right _ (2^(2*(d+3)+4))).trans hs
  unfold cutoff at hs
  have big : 4 ≤ s := by omega
  have fit : 2^(2*(d+3)+4) ≤ s := by omega
  obtain ⟨l,D⟩ := digits hr' s (topLevel s)
    (lt_of_le_of_lt (Nat.sub_le n (3 * reserve s n)) high)
  obtain ⟨ne,cap,half,near,small⟩ := spare hr big fit low D
  obtain ⟨z,rows,nz,growth⟩ :=
    p l ne (fun i hi => by have := (D.widths i hi).1; omega)
  have good (h : ℕ) (mem : h ∈ l) : s ≤ h ∧ ∃ a b, GridRows r h a b :=
    ⟨(D.widths h mem).1, grid_at rows mem⟩
  obtain ⟨cl,cu,up⟩ := list_tests hr' (by omega) good
  have over := (room hr big fit low).1
  have ct := fit_total (by omega : 0 < s) cap over up
  exact ⟨s,by omega,l,z,low,high,ne,D,rows,half,near,small,
    (allowance_bound hr big fit low).2,ct,⟨cl,cu⟩,nz,price_power big low high D near growth⟩

end Theory.ColorPadding
end
