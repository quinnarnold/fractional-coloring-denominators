module
public import Theory.ColorInverse
public import Theory.ColorCert

@[expose] public section
namespace Theory.ColorSignals

open Finset Theory.ColorData Theory.ColorInverse

/-!
# Preserving exact sizes on a decoded palette

The source subsets are chosen once. A target reading can have a
different number of colors. All size relations below are homogeneous,
including the relation for the last tracked child.
-/

variable {j b r n m t k R : ℕ}
variable {α : Type} [DecidableEq α] [Fintype α]
variable {X Y Z L : Finset α} {V P : ℕ → Finset α} {E : List (Finset α)}

/-! A dyadic prescription needs only one recursive call per bit.
When the desired fraction exceeds one half we first take the complement.
In either case the smaller side has a double that fits in the palette. -/

private theorem fits_twice (he : 2^(j+1)*m = n*t) (hn : n ≤ 2^j) : 2*m ≤ t := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<2) (n := j))
  rw [← mul_assoc,← pow_succ,he]
  exact Nat.mul_le_mul_right _ hn

private theorem remove_complement {q x y : ℕ}
    (hn : n ≤ q) (he : t = x+y) (hy : q*y = (q-n)*t) : q*x = n*t := by
  have h := congrArg (q*·) he
  rw [mul_add,hy,Nat.sub_mul] at h
  have := Nat.mul_le_mul_right t hn
  omega

private theorem relation_bound {q : ℕ} (he : q*m = n*t) (hm : m ≤ t) (ht : t ≠ 0) :
    n ≤ q := by
  exact Nat.le_of_mul_le_mul_right (he.symm.le.trans (Nat.mul_le_mul_left q hm))
    (Nat.pos_of_ne_zero ht)

private theorem bridge_sources (h : Bridge r (univ : Finset α).card X.card Y.card) :
    ∃ Z L : Finset α, Z.card = X.card + X.card ∧
      Z.card = Y.card + L.card ∧ 2^r * L.card = (univ : Finset α).card := by
  obtain ⟨Z,_,hz⟩ := exists_subset_card_eq h.2
  have he := h.1
  rw [← hz] at he
  have le : Y.card ≤ Z.card := Nat.le_of_mul_le_mul_left
    (show 2^r*Y.card ≤ 2^r*Z.card by omega) (Nat.pow_pos (by decide))
  obtain ⟨D,hd,eq⟩ := exists_subset_card_eq le
  refine ⟨Z,Z \ D,by rw [hz,two_mul],?_,?_⟩
  · rw [card_sdiff_of_subset hd,eq]
    omega
  · rw [card_sdiff_of_subset hd,eq,Nat.mul_sub]
    omega

private theorem bridge_target {z w : ℕ}
    (hz : z = m+m) (he : z = n+w) (hw : 2^r*w = t) (h : z ≤ t) :
    Bridge r t m n := by
  rw [Bridge,two_mul,← hz]
  exact ⟨by rw [he,mul_add,hw],h⟩

omit [Fintype α] in
private theorem average_sizes (h : Average X Y Z) :
    ∃ P Q, Half X P ∧ Half Y Q ∧ Z.card = P.card + Q.card := by
  obtain ⟨P,Q,D,hp,hq,hd,h₁,h₂⟩ := h
  rw [card_sdiff_of_subset hd] at h₂
  have := card_le_card hd
  exact ⟨P,Q,hp,hq,by omega⟩

/-- Record one actual split. The union and both parts are named.
The target decomposition includes the subset relation and both sizes. -/
theorem part (h : X ⊆ Y) :
    Cert 13 (fun D _ f => X ∈ D.names ∧ Y ∈ D.names ∧ Y \ X ∈ D.names ∧
      f X ⊆ f Y ∧ (f Y).card = (f X).card + (f (Y \ X)).card) := by
  apply (Cert.split (show Disjoint X (Y \ X) from disjoint_sdiff)).imp
  intro D B f rd h'
  obtain ⟨hx,hy,hu,hd,he⟩ := h'
  rw [union_sdiff_of_subset h] at hu he
  exact ⟨hx,hu,hy,rd.incl _ hx _ hu h,by rw [← he,card_union_of_disjoint hd]⟩

/-- Arbitrary summands may overlap in the source. A separate partition
of the prescribed total realizes two copies of their sizes. -/
theorem add_sizes (h : Z.card = X.card + Y.card) :
    Cert 21 (fun D _ f => X ∈ D.names ∧ Y ∈ D.names ∧ Z ∈ D.names ∧
      (f Z).card = (f X).card + (f Y).card) := by
  obtain ⟨L,hl,e⟩ := exists_subset_card_eq (show X.card ≤ Z.card by omega)
  have e' : (Z \ L).card = Y.card := by rw [card_sdiff_of_subset hl]; omega
  apply ((part hl).and ((Cert.name X).and (Cert.name Y))).imp
  intro D B f rd h'
  obtain ⟨⟨l,z,l',_,he⟩,x,y⟩ := h'
  exact ⟨x,y,z,by rw [he,rd.eq_size l x e,rd.eq_size l' y e']⟩

theorem half (h : Half X Y) :
    Cert 13 (fun D _ f => X ∈ D.names ∧ Y ∈ D.names ∧ Half (f X) (f Y)) := by
  have hs : (X \ Y).card = Y.card := by
    rw [card_sdiff_of_subset h.1,← h.2]
    omega
  apply (part h.1).imp
  intro D B f rd h'
  obtain ⟨y,x,w,sub,e⟩ := h'
  exact ⟨x,y,sub,by rw [e,rd.eq_size w y hs,two_mul]⟩

theorem average (h : Average X Y Z) :
    Cert 47 (fun D _ f => X ∈ D.names ∧ Y ∈ D.names ∧ Z ∈ D.names ∧
      Average (f X) (f Y) (f Z)) := by
  obtain ⟨P,Q,hp,hq,he⟩ := average_sizes h
  apply (((half hp).and (half hq)).and (add_sizes he)).imp
  intro D B f rd h'
  obtain ⟨⟨⟨x,_,hx⟩,y,_,hy⟩,_,_,z,hz⟩ := h'
  refine ⟨x,y,z,average_exists ⟨_,hx.2.symm⟩ ⟨_,hy.2.symm⟩ ?_⟩
  rw [hz,mul_add,hx.2,hy.2]

private theorem dyadic_bound (he : 2^j*X.card = n*(univ : Finset α).card) (hn : n ≤ 2^j) :
    Cert (34*j) (fun _ B f => 2^j*(f X).card = n*B.card) := by
  induction j generalizing n X with
  | zero =>
    apply Cert.free
    intro D B f rd
    rw [pow_zero,one_mul] at he ⊢
    rw [pow_zero] at hn
    rcases (show n = 0 ∨ n = 1 by omega) with rfl|rfl
    · rw [zero_mul] at he
      rw [card_eq_zero.mp he,rd.zero,card_empty,zero_mul]
    · rw [one_mul] at he
      rw [eq_of_subset_of_card_le (subset_univ X) he.ge,rd.full,one_mul]
  | succ j ih =>
    have small (p : ℕ) (Y : Finset α) (hp : p ≤ 2^j)
        (e : 2^(j+1)*Y.card = p*(univ : Finset α).card) :
        Cert (21+34*j) (fun _ B f => 2^(j+1)*(f Y).card = p*B.card) := by
      obtain ⟨Z,_,hz⟩ := exists_subset_card_eq (fits_twice e hp)
      have h : 2^j*Z.card = p*(univ : Finset α).card := by
        rw [hz,← mul_assoc,← pow_succ,e]
      rw [two_mul] at hz
      apply ((add_sizes hz).and (ih h hp)).imp
      intro D B f rd h'
      obtain ⟨⟨_,_,_,e'⟩,eq⟩ := h'
      rw [pow_succ,mul_assoc,two_mul (f Y).card,← e',eq]
    by_cases low : n ≤ 2^j
    · exact (small n X low he).mono (by omega)
    have le : 2^(j+1)-n ≤ 2^j := by rw [pow_succ]; omega
    have he' : 2^(j+1)*((univ : Finset α) \ X).card =
        (2^(j+1)-n)*(univ : Finset α).card := by
      rw [card_sdiff_of_subset (subset_univ _),Nat.mul_sub,he,Nat.sub_mul]
    apply (((part (subset_univ X)).and (small _ _ le he')).mono (by
      show 13+(21+34*j) ≤ 34*(j+1)
      omega)).imp
    intro D B f rd h'
    obtain ⟨⟨_,_,_,_,e⟩,eq⟩ := h'
    rw [rd.full] at e
    exact remove_complement hn e eq

/-- Exact dyadic sizes cost at most 34 vertices per denominator bit,
independent of the numerator. The argument doubles the smaller side
and reuses the same source palette throughout. -/
theorem dyadic (he : 2^j*X.card = n*(univ : Finset α).card) :
    Cert (34*j) (fun _ B f => 2^j*(f X).card = n*B.card) := by
  by_cases ht : (univ : Finset α).card = 0
  · have hX : X.card = 0 := Nat.eq_zero_of_le_zero (by
      rw [← ht]
      exact card_le_card (subset_univ _))
    apply Cert.mono (n := 0) _ (Nat.zero_le _)
    apply Cert.free
    intro D B f rd
    have e : B = ∅ := by rw [← rd.full,card_eq_zero.mp ht,rd.zero]
    rw [card_eq_zero.mp hX,rd.zero,e,card_empty,mul_zero,mul_zero]
  exact dyadic_bound he (relation_bound he (card_le_card (subset_univ _)) ht)

theorem unit_dyadic (he : 2^j*L.card = (univ : Finset α).card) :
    Cert (34*j) (fun _ B f => 2^j*(f L).card = B.card) := by
  have h := dyadic (he.trans (one_mul _).symm)
  exact h.imp (fun _ _ _ _ e => e.trans (one_mul _))

theorem threshold (he : 2^j*L.card = (univ : Finset α).card) :
    Cert (34*j+4) (fun D B f => L ∈ D.names ∧ 2^j*(f L).card = B.card) :=
  ((unit_dyadic he).and (Cert.name L)).imp (fun _ _ _ _ e => e.symm)

omit [DecidableEq α] in
private theorem unit_exists (h : 2^j ∣ (univ : Finset α).card) :
    ∃ L : Finset α, 2^j*L.card = (univ : Finset α).card := by
  obtain ⟨L,_,he⟩ := exists_subset_card_eq (Nat.div_le_self (univ : Finset α).card (2^j))
  exact ⟨L,by rw [he,Nat.mul_div_cancel' h]⟩

theorem threshold_exists (h : 2^j ∣ (univ : Finset α).card) :
    ∃ L : Finset α, 2^j*L.card = (univ : Finset α).card ∧
      Cert (34*j+4) (fun D B f => L ∈ D.names ∧ 2^j*(f L).card = B.card) := by
  obtain ⟨L,he⟩ := unit_exists h
  exact ⟨L,he,threshold he⟩

theorem preserve_div (h : 2^j ∣ (univ : Finset α).card) :
    Cert (34*j) (fun (_ : Book α) B _ => 2^j ∣ B.card) := by
  obtain ⟨L,he⟩ := unit_exists h
  exact (unit_dyadic he).imp (fun _ _ _ _ e => ⟨_,e.symm⟩)

theorem fixed (h : Fixed r b (univ : Finset α).card) :
    Cert (34*(b+r)+34*(r+2)) (fun (_ : Book α) B _ => Fixed r b B.card) :=
  (preserve_div h.1).and (preserve_div h.2)

theorem indexed {p : ℕ → Goal α} (b : ℕ) (h : ∀ j < b, Cert n (p j)) :
    Cert (n*b) (fun D B f => ∀ j < b, p j D B f) := by
  have a := Cert.all (range b) (p := p) (n := n) (fun j hj => h j (mem_range.mp hj))
  rw [card_range,mul_comm] at a
  exact a.imp (fun _ _ _ _ e j hj => e j (mem_range.mpr hj))

/-- One threshold per arity can serve all tests of that arity. -/
theorem thresholds (h : 2^r ∣ (univ : Finset α).card) :
    ∃ L : ℕ → Finset α, (∀ j ≤ r, 2^j*(L j).card = (univ : Finset α).card) ∧
      Cert ((r+1)*(34*r+4)) (fun D B f =>
        ∀ j ≤ r, L j ∈ D.names ∧ 2^j*(f (L j)).card = B.card) := by
  have existsL (j : ℕ) : ∃ L : Finset α, j ≤ r → 2^j*L.card = (univ : Finset α).card := by
    by_cases hj : j ≤ r
    · obtain ⟨L,he⟩ := unit_exists ((Nat.pow_dvd_pow 2 hj).trans h)
      exact ⟨L,fun _ => he⟩
    · exact ⟨∅,fun he => (hj he).elim⟩
  obtain ⟨L,hl⟩ := Classical.axiomOfChoice existsL
  refine ⟨L,hl,?_⟩
  rw [mul_comm]
  refine (indexed (r+1) (n := 34*r+4)
    (p := fun j D B f => L j ∈ D.names ∧ 2^j*(f (L j)).card = B.card)
    (fun j hj => (threshold (hl j (by omega))).mono (by omega))).imp ?_
  exact fun _ _ _ _ e j hj => e j (by omega)

theorem fixed_thresholds (h : Fixed r b (univ : Finset α).card) :
    ∃ L : ℕ → Finset α, (∀ j ≤ r, 2^j*(L j).card = (univ : Finset α).card) ∧
      Cert ((r+1)*(34*r+4)) (fun D B f =>
        ∀ j ≤ r, L j ∈ D.names ∧ 2^j*(f (L j)).card = B.card) :=
  thresholds ((Nat.pow_dvd_pow 2 (show r ≤ b+r by omega)).trans h.1)

/-- At each join the two comparisons use fresh partitions of the
same total. The bound on that total therefore transfers as well. -/
theorem bridge (h : Bridge r (univ : Finset α).card X.card Y.card) :
    Cert (42+34*r) (fun _ B f => Bridge r B.card (f X).card (f Y).card) := by
  obtain ⟨Z,L,hz,hl,he⟩ := bridge_sources h
  apply (((add_sizes hz).and (add_sizes hl)).and (unit_dyadic he)).imp
  intro D B f rd h'
  obtain ⟨⟨⟨_,_,z,eq⟩,_,_,_,eq'⟩,hL⟩ := h'
  exact bridge_target eq eq' hL (card_le_card (rd.sub Z z))

theorem terminal (h : Terminal r (univ : Finset α).card X.card) :
    Cert (34*(r+2)) (fun _ B f => Terminal r B.card (f X).card) :=
  dyadic (j := r+2) (n := 5) (X := X) h

theorem chain (h : ∀ j < R, Half (P j) (P (j+1))) :
    Cert (13*R) (fun D _ f => ∀ j < R, P j ∈ D.names ∧ P (j+1) ∈ D.names ∧
      Half (f (P j)) (f (P (j+1)))) :=
  indexed R (p := fun j D _ f => P j ∈ D.names ∧ P (j+1) ∈ D.names ∧
    Half (f (P j)) (f (P (j+1)))) (fun j hj => half (h j hj))

/-- Every tracked child is named, including the prospective endpoint.
The overlap in the reading is the size of the last decoded child. -/
theorem excess_named (h : Excess X (univ : Finset α).card r R k P) :
    Cert (13+34*r+13*R) (fun D B f =>
      X ∈ D.names ∧ (∀ j ≤ R, P j ∈ D.names) ∧
      Excess (f X) B.card r R (f (P R)).card (fun j => f (P j))) := by
  apply (((part h.sub).and (unit_dyadic h.baseline)).and (chain h.next)).imp
  intro D B f rd h'
  obtain ⟨⟨⟨p,x,_,sub,e⟩,size⟩,next⟩ := h'
  refine ⟨x,?_,sub,?_,fun j hj => (next j hj).2.2,rfl⟩
  · intro j hj
    cases j with
    | zero => exact p
    | succ j => exact (next j hj).2.1
  · rw [e,mul_add,size,add_comm]

theorem excess (h : Excess X (univ : Finset α).card r R k P) :
    Cert (13+34*r+13*R) (fun D B f =>
      P R ∈ D.names ∧ Excess (f X) B.card r R (f (P R)).card (fun j => f (P j))) :=
  (excess_named h).imp (fun _ _ _ _ a => ⟨a.2.1 R le_rfl,a.2.2⟩)

/-- Decode all averages. The target list can differ from the source
list in its individual events. Only the length and the per-color bit
signals enter the conclusion. -/
theorem circuit_named (h : Circuit univ E b r V) :
    Cert (47*b+34*(b+r)) (fun D B f =>
      (∀ j < b, signal univ E j ∈ D.names) ∧
      ∀ E' : List (Finset ℕ), E'.length = E.length →
        (∀ j < b, f (signal univ E j) = signal B E' j) →
        ∃ W, Circuit B E' b r W) := by
  have av := indexed b (n := 47)
    (p := fun j D _ f => V j ∈ D.names ∧ signal univ E j ∈ D.names ∧
      V (j+1) ∈ D.names ∧ Average (f (V j)) (f (signal univ E j)) (f (V (j+1))))
    (fun j hj => average (h.next j hj))
  apply (av.and (dyadic h.target)).imp
  intro D B f rd h'
  obtain ⟨next,final⟩ := h'
  refine ⟨fun j hj => (next j hj).2.1,?_⟩
  intro E' len sig
  let W (j : ℕ) := if j ≤ b then f (V j) else ∅
  have atW (j : ℕ) (hj : j ≤ b) : W j = f (V j) := ite_eq_left hj
  have zero : W 0 = ∅ := by rw [atW _ (Nat.zero_le _),h.empty,rd.zero]
  refine ⟨W,⟨?_,zero,?_,?_⟩⟩
  · intro j
    cases j with
    | zero => rw [zero]; exact empty_subset _
    | succ j =>
      by_cases hj : j+1 ≤ b
      · rw [atW _ hj]
        exact rd.sub _ (next j hj).2.2.1
      · rw [show W (j+1) = ∅ from ite_eq_right hj]
        exact empty_subset _
  · intro j hj
    rw [atW _ hj.le,atW _ hj,← sig j hj]
    exact (next j hj).2.2.2
  · rw [atW _ le_rfl,len,final]

theorem circuit (h : Circuit univ E b r V) :
    Cert (47*b+34*(b+r)) (fun _ B f =>
      ∀ E' : List (Finset ℕ), E'.length = E.length →
        (∀ j < b, f (signal univ E j) = signal B E' j) →
        ∃ W, Circuit B E' b r W) :=
  (circuit_named h).imp (fun _ _ _ _ a => a.2)

end Theory.ColorSignals
end
