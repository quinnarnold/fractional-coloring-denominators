module
public import Theory.ColorScale
public import Theory.ColorChain
public import Theory.ColorProgram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The edge price on the same graphs as the denominator lower bounds

The prefix carries the rigid table and a monitored copy of the
halvings. Only its initial signal participates in the fresh chain.
The new edge reaches the last vertex of that chain. The upper bound
needs the freedom to choose its children again at the larger palette.
The lower bound applies to every coloring of the augmented graph.
-/

@[expose] public section
noncomputable section
namespace Theory.ColorPrice

open Finset ColorBuild ColorData ColorInverse ColorFamilies ColorScale
  ColorLP ColorValue GraphEdge

variable {α V : Type} [Fintype α] [DecidableEq α] [Fintype V]
  {r R n k a b m d : ℕ} {gs : List (Frame r)} {A : ℤ}
  {G : V → V → Prop} {u v : V} {D : Book α} {P : Finset α}

/-- Normalization by the old least multiplicity. -/
def value (d a b : ℕ) : ℚ := (d:ℚ) * ((a:ℚ)/b - 3)

structure Band (r R m k : ℕ) (z : ℚ) : Prop where
  low : 1 / ColorStability.cost r R (ColorControls.priceLoss r m k) ≤ z
  high : z ≤ 1 / (3 * (1 - ((2:ℚ)^R)⁻¹))

omit [Fintype V] in
theorem triangle (tri : ∃ x y z, G x y ∧ G y z ∧ G x z)
    {K t : ℕ} {F : V → Finset ℕ} (h : Colouring G K t F) : 3*t ≤ K := by
  obtain ⟨x,y,z,hxy,hyz,hxz⟩ := tri
  have sub : F x ∪ (F y ∪ F z) ⊆ range K :=
    union_subset (h.1 x) (union_subset (h.1 y) (h.1 z))
  have hh := card_le_card sub
  rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨h.2.2 x y hxy,h.2.2 x z hxz⟩),
    card_union_of_disjoint (h.2.2 y z hyz),h.2.1,h.2.1,h.2.1,card_range] at hh
  omega

theorem rigid (H : ColorChain.Built D P R G u v) (large : 1 < Fintype.card α)
    (forced : ∀ (B : Finset ℕ) f, Reads D B f →
      ∃ c, B.card = c * Fintype.card α ∧ (f P).card = 2^R * c) :
    Result G u v (Fintype.card α) := by
  obtain ⟨F,paint,one⟩ := H.paint
  apply of_overlap (G := G) large (fun e => H.symmetric e) H.loopless H.connected H.triangle H.ne H.nonedge
    H.four (fun h => triangle H.triangle h) paint one
  intro t f h
  obtain ⟨g,hg,eq⟩ := H.read h
  obtain ⟨c,size,root⟩ := forced _ _ hg
  have hc := Nat.mul_left_cancel (Nat.pow_pos (by decide : 0 < 2)) (eq.symm.trans root)
  rw [hc,← size,h.2.1]

theorem ratio_eq {K t : ℕ} (hb : 0 < b) (ht : 0 < t) (e : a*t = b*K) :
    (a:ℚ)/b = (K:ℚ)/t := by
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr hb.ne') (Nat.cast_ne_zero.mpr ht.ne'),mul_comm (K:ℚ)]
  exact_mod_cast e

theorem high (H : ColorChain.Built D P R G u v) (hr : 0 < R) (hd : 0 < Fintype.card α)
    (opt : Minimum (AddEdge G u v) a b) :
    value (Fintype.card α) a b ≤ 1 / (3 * (1 - ((2:ℚ)^R)⁻¹)) := by
  obtain ⟨F,c⟩ := H.upper
  have mt := ColorChain.mult_pos hd hr
  have hb : 0 < (b:ℚ) := Nat.cast_pos.mpr opt.1
  have hp : 0 < (Fintype.card α:ℚ) := Nat.cast_pos.mpr hd
  have le : (a:ℚ)/b ≤ ((3*ColorChain.mult (Fintype.card α) R + 2^R : ℕ) : ℚ) /
      ColorChain.mult (Fintype.card α) R := by
    rw [div_le_div_iff₀ hb (Nat.cast_pos.mpr mt),mul_comm _ (b:ℚ)]
    exact_mod_cast opt.lower mt c
  rw [ColorChain.upper_cost hd hr] at le
  unfold value
  refine (mul_le_mul_of_nonneg_left (sub_le_sub_right le 3) hp.le).trans (le_of_eq ?_)
  rw [add_sub_cancel_left, mul_comm 3 (Fintype.card α:ℚ),mul_assoc (Fintype.card α:ℚ)]
  field_simp


/-- This counts both copies of the halvings and all additional
signals for reading a weighted solution. The last two summands
let us use the same allowance as the uniform error budget. -/
def total (x : Stage r) :=
  ColorBuild.cost r x.H x.gs + ColorProgram.cost r x.H x.gs + 12 +
    8*depth x.gs + bits x.gs + 1

open Stage

theorem extra : Light (fun x : Stage r => ColorProgram.cost r x.H x.gs) := by
  have b := smallBits (r := r)
  have prefixCost := (((axes (r := r)).add (Small.const (r*(34*r+4))).light).add scores.light)
  have c := ((Small.const 47).mul b).add
    (((Small.const 34).mul (b.add (Small.const r))).add (Small.const 4))
  have j := ((smallKeys (r := r)).add smallLength).mul (Small.const (76*r+46))
  exact (prefixCost.add c.light).add (j.add (Small.const (110*r+89))).light

theorem total_light : Light (total (r := r)) :=
  ((((core.add extra).add (Small.const 12).light).add
    ((Small.const 8).mul smallDepth).light).add smallBits.light).add (Small.const 1).light


/-- The same graph pair witnesses exact multiplicity, the large
denominator and both finite price inequalities. -/
theorem assemble (x : Stage r) (axes : 2 ≤ r) (paid : total x ≤ k)
    (fit : x.T + k ≤ n) :
    ∃ (V : Type) (_ : Fintype V) (G : V → V → Prop) (u v : V) (a b : ℕ),
      Fintype.card V = n ∧ Result G u v (q x.gs x.A) ∧ Covers G u v k ∧
      Inserted (AddEdge G u v) (q x.gs x.A) a b ∧
      Band r (depth x.gs) x.m k (value (q x.gs x.A) a b) := by
  obtain ⟨S⟩ := source axes x.conn x.nz
  have upper := fun g hg => (x.heights g hg).2
  obtain ⟨D,hD,eq,cap,read⟩ := S.install upper (ColorProgram.price S x.conn axes upper)
  have em := read _ _ (ColorTests.emptyReading D)
  let i : ↥D.names := ⟨S.P 0,em.1.named _ (Nat.zero_le _)⟩
  have ntest : D.tests.card ≤ x.T := by
    rw [eq]
    exact ColorTests.count_padding (by omega) x.eff S.U S.L
  have hr := x.conn.depth_pos (by omega)
  unfold total at paid
  obtain ⟨pad,order,H⟩ := ColorChain.build_at hD i hr S.root (n := n) (by omega)
  have large := gt_one x.gs x.nz
  have result := rigid H (by rw [S.card x.conn x.nz]; exact large)
    (fun B f rd => ⟨_,S.period x.conn x.nz (read B f rd).1 eq.ge⟩)
  rw [S.card x.conn x.nz] at result
  obtain ⟨cover,size,ok⟩ := H.cover
  obtain ⟨a,b,val⟩ := result.new_value
  refine ⟨_,inferInstance,_,_,_,a,b,order,result,⟨cover,by omega,ok⟩,val,?_,?_⟩
  · obtain ⟨K,t,F,ht,_,c,ratio⟩ := val.value.attain
    obtain ⟨χ,delta,e,_⟩ := ColorChain.weighted_of_colouring ht c
    obtain ⟨P,same,halves,empty⟩ := ColorChain.chain e
    unfold value
    rw [ratio_eq val.value.1 ht ratio, ← delta]
    exact em.2 eq (ColorChain.image e).lamp k (by omega)
      ((ColorChain.image e).lamp.budget.trans (by omega)) (by omega) P same halves empty
  · rw [← S.card x.conn x.nz]
    exact high H hr (by rw [S.card x.conn x.nz]; omega) val.value

end Theory.ColorPrice
end
end
