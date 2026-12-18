module
public import Theory.ColorLamp
public import Theory.ColorSignals
import Mathlib.Tactic.NormNum

/-!
# Signal gates for the stability argument

A finite certificate on the source palette records actual splits and
the names which permit comparisons. Every lamp on that dictionary has
the resulting gates, including when its palette is larger. No exact
size identity on the target signals is assumed.
-/

@[expose] public section
namespace Theory.ColorGates

open Finset Theory.ColorData Theory.ColorLamp Theory.ColorControls Theory.ColorInverse

variable {α : Type} [Fintype α] [DecidableEq α]
variable {X Y Z : Finset α} {P acc : ℕ → Finset α} {E : List (Finset α)}
variable {r p n m l k R : ℕ}

/-- Name the complementary child of the given subset and record
both incidences of an actual split. -/
theorem part (h : X ⊆ Y) :
    Cert 13 (fun D _ _ => X ∈ D.names ∧ Y ∈ D.names ∧ Y \ X ∈ D.names ∧
      ∀ {V β : Type} [Fintype β] [DecidableEq β] {χ : Coloring V β ℚ}
        {b : Triangle χ} {hD : D.Good} (e : Lamp hD b),
      Nonempty (Split (e.s Y) (e.s X) (e.s (Y \ X)))) := by
  apply (Cert.pair (show Disjoint X (Y \ X) from disjoint_sdiff)).imp
  intro D B f rd h'
  obtain ⟨x,w,y,g⟩ := h'
  rw [union_sdiff_of_subset h] at y
  refine ⟨x,y,w,?_⟩
  intro V β _ _ χ b hD e
  have a := e.split _ _ g
  rwa [union_sdiff_of_subset h] at a

theorem half (h : Half X Y) :
    Cert 13 (fun D _ _ => X ∈ D.names ∧ Y ∈ D.names ∧
      ∀ {V β : Type} [Fintype β] [DecidableEq β] {χ : Coloring V β ℚ}
        {b : Triangle χ} {hD : D.Good} (e : Lamp hD b),
      (e.s X).Half (e.s Y)) := by
  have eq : Y.card = (X \ Y).card := by
    rw [card_sdiff_of_subset h.1,← h.2]
    omega
  apply (part h.1).imp
  intro D B f rd h'
  obtain ⟨y,x,z,g⟩ := h'
  refine ⟨x,y,?_⟩
  intro V β _ _ χ b hD e
  exact ⟨_,g e,e.copy _ y _ z eq⟩

/-- The source summands can overlap, even coincide. Partition a
separate total and copy each size by a pair of comparisons. -/
theorem add (h : Z.card = X.card + Y.card) :
    Cert 21 (fun D _ _ => X ∈ D.names ∧ Y ∈ D.names ∧ Z ∈ D.names ∧
      ∀ {V β : Type} [Fintype β] [DecidableEq β] {χ : Coloring V β ℚ}
        {b : Triangle χ} {hD : D.Good} (e : Lamp hD b),
      (e.s Z).Add (e.s X) (e.s Y)) := by
  obtain ⟨W,hw,hw'⟩ := exists_subset_card_eq (show X.card ≤ Z.card by omega)
  have eq : (Z \ W).card = Y.card := by rw [card_sdiff_of_subset hw]; omega
  apply ((part hw).and ((Cert.name X).and (Cert.name Y))).imp
  intro D B f rd h'
  obtain ⟨⟨w,z,u,g⟩,x,y⟩ := h'
  refine ⟨x,y,z,?_⟩
  intro V β _ _ χ b hD e
  exact ⟨_,_,g e,e.copy _ w _ x hw',e.copy _ u _ y eq⟩

theorem average (h : Average X Y Z) :
    Cert 47 (fun D _ _ => X ∈ D.names ∧ Y ∈ D.names ∧ Z ∈ D.names ∧
      ∀ {V β : Type} [Fintype β] [DecidableEq β] {χ : Coloring V β ℚ}
        {b : Triangle χ} {hD : D.Good} (e : Lamp hD b),
      (e.s Z).Average (e.s X) (e.s Y)) := by
  obtain ⟨U,W,L,hu,hw,hl,he,hf⟩ := h
  rw [card_sdiff_of_subset hl] at hf
  have := card_le_card hl
  have hz : Z.card = U.card + W.card := by omega
  apply (((half hu).and (half hw)).and (add hz)).imp
  intro D B f rd h'
  obtain ⟨⟨⟨x,_,a⟩,y,_,c⟩,_,_,z,g⟩ := h'
  refine ⟨x,y,z,?_⟩
  intro V β _ _ χ b hD e
  exact ⟨_,_,a e,c e,g e⟩

theorem chain (h : ∀ j < R, Half (P j) (P (j+1))) :
    Cert (13*R) (fun D _ _ => ∀ j < R,
      P j ∈ D.names ∧ P (j+1) ∈ D.names ∧
      ∀ {V β : Type} [Fintype β] [DecidableEq β] {χ : Coloring V β ℚ}
        {b : Triangle χ} {hD : D.Good} (e : Lamp hD b),
      (e.s (P j)).Half (e.s (P (j+1)))) :=
  ColorSignals.indexed R
    (p := fun j D _ _ => P j ∈ D.names ∧ P (j+1) ∈ D.names ∧
      ∀ {V β : Type} [Fintype β] [DecidableEq β] {χ : Coloring V β ℚ}
        {b : Triangle χ} {hD : D.Good} (e : Lamp hD b),
      (e.s (P j)).Half (e.s (P (j+1))))
    (fun j hj => half (h j hj))

/-! All binary summands use a single nested sequence of halves. The
induction on the numerator visits only the shorter binary prefix. -/

omit [DecidableEq α] in
private theorem digit_split (he : 2^(p+1)*X.card = (2*m+1)*(univ : Finset α).card)
    (hz : 2^(p+1)*Z.card = (univ : Finset α).card) :
    ∃ Y : Finset α, X.card = Y.card + Z.card ∧
      2^p*Y.card = m*(univ : Finset α).card := by
  rw [add_mul,one_mul] at he
  have le : Z.card ≤ X.card :=
    Nat.le_of_mul_le_mul_left (by rw [hz,he]; omega)
      (Nat.pow_pos (n := p+1) (by decide : 0 < 2))
  obtain ⟨Y,_,hy⟩ := exists_subset_card_eq (Nat.sub_le X.card Z.card)
  refine ⟨Y,by omega,Nat.mul_left_cancel (by decide : 0 < 2) ?_⟩
  rw [← mul_assoc,← pow_succ',hy,Nat.mul_sub,he,hz,← mul_assoc]
  omega

private theorem expansion (sizes : ∀ j ≤ p, 2^j*(P j).card = (univ : Finset α).card)
    (hn : n < 2^p) (he : 2^p*X.card = n*(univ : Finset α).card) :
    Cert (21*p+4) (fun D _ _ => X ∈ D.names ∧
      ∀ {V β : Type} [Fintype β] [DecidableEq β] {χ : Coloring V β ℚ}
        {b : Triangle χ} {hD : D.Good} (e : Lamp hD b),
      (∀ j ≤ p, (e.s (P j)).Piece j) → (e.s X).Dyadic n p) := by
  induction p generalizing X n with
  | zero =>
    rw [pow_zero] at hn
    have e : n = 0 := by omega
    rw [e,pow_zero,one_mul,zero_mul] at he
    rw [e,card_eq_zero.mp he]
    apply (Cert.name (∅ : Finset α)).imp
    intro D B f rd named
    refine ⟨named,?_⟩
    intro V β _ _ χ b hD e _
    exact Signal.Dyadic.start e.empty
  | succ p ih =>
    have hs (j : ℕ) (hj : j ≤ p) := sizes j (by omega)
    obtain ⟨m,eq⟩ : ∃ m, n = 2*m ∨ n = 2*m+1 := ⟨n/2,by omega⟩
    rw [pow_succ] at hn
    have hm : m < 2^p := by omega
    rcases eq with rfl|rfl
    · have e : 2^p*X.card = m*(univ : Finset α).card := by
        apply Nat.mul_left_cancel (by decide : 0 < 2)
        rw [← mul_assoc,← pow_succ',← mul_assoc,he]
      apply ((ih hs hm e).mono (show 21*p+4 ≤ 21*(p+1)+4 by omega)).imp
      intro D B f rd h
      refine ⟨h.1,?_⟩
      intro V β _ _ χ b hD e pieces
      exact Signal.Dyadic.skip (h.2 e (fun j hj => pieces j (by omega)))
    · obtain ⟨Y,eq,e⟩ := digit_split he (sizes _ le_rfl)
      apply (((ih hs hm e).and (add eq)).mono
        (show 21*p+4+21 ≤ 21*(p+1)+4 by omega)).imp
      intro D B f rd h
      obtain ⟨⟨_,pre⟩,_,_,x,sum⟩ := h
      refine ⟨x,?_⟩
      intro V β _ _ χ b hD e pieces
      exact Signal.Dyadic.take (pre e (fun j hj => pieces j (by omega)))
        (pieces _ le_rfl) (sum e)

/-- A strict dyadic fraction implements the binary syntax used by
`Indexed.Wiring`. All p pieces together need only p equal splits. -/
theorem built (hn : n < 2^p) (hd : 2^p ∣ (univ : Finset α).card)
    (he : 2^p*X.card = n*(univ : Finset α).card) :
    Cert (34*p+4) (fun D _ _ => X ∈ D.names ∧
      ∀ {V β : Type} [Fintype β] [DecidableEq β] {χ : Coloring V β ℚ}
        {b : Triangle χ} {hD : D.Good} (e : Lamp hD b),
      (e.s X).Dyadic n p) := by
  obtain ⟨k,hk⟩ := hd
  obtain ⟨P,hP,next,_⟩ := chain_exists _ hk
  have sizes (j : ℕ) (hj : j ≤ p) : 2^j*(P j).card = (univ : Finset α).card := by
    have h := chain_sized (P := P) (R := j) (fun i hi => next i (by omega))
    rwa [hP,eq_comm] at h
  apply (((chain next).and (expansion sizes hn he)).mono
    (show 13*p+(21*p+4) ≤ 34*p+4 by omega)).imp
  intro D B f rd h
  obtain ⟨ph,x,g⟩ := h
  refine ⟨x,?_⟩
  intro V β _ _ χ b hD e
  apply g e
  intro j hj
  induction j with
  | zero =>
    rw [hP]
    exact Signal.Piece.top e.one
  | succ j ih =>
    exact Signal.Piece.half (ih (by omega)) ((ph j hj).2.2 e)

/-- The numerator may include the endpoint 2^p. That endpoint
uses the full signal as a single piece. -/
theorem dyadic (hp : 0 < p) (hn : n ≤ 2^p) (hd : 2^p ∣ (univ : Finset α).card)
    (he : 2^p*X.card = n*(univ : Finset α).card) :
    Cert (34*p+4) (fun D _ _ => X ∈ D.names ∧
      ∀ {V β : Type} [Fintype β] [DecidableEq β] {χ : Coloring V β ℚ}
        {b : Triangle χ} {hD : D.Good} (e : Lamp hD b),
      (e.s X).Prescribed p ((n:ℚ)/2^p)) := by
  rcases hn.eq_or_lt with rfl | lt
  · have all := eq_of_subset_of_card_le (subset_univ X)
      (Nat.mul_left_cancel (Nat.pow_pos (by decide)) he).ge
    rw [all]
    apply ((Cert.name (univ : Finset α)).mono (show 4 ≤ 34*p+4 by omega)).imp
    intro D B f rd named
    refine ⟨named,?_⟩
    intro V β _ _ χ b hD e
    have one := Signal.Pieces.more (Signal.Pieces.singleton (Signal.Piece.top e.one)) hp
    simpa only [Nat.cast_pow,Nat.cast_ofNat,div_self (pow_ne_zero p (by norm_num : (2:ℚ) ≠ 0)),
      pow_zero,div_one] using one.prescribed
  · apply (built lt hd he).imp
    intro D B f rd h
    refine ⟨h.1,?_⟩
    intro V β _ _ χ b hD e
    exact (h.2 e).pieces.prescribed

theorem unit (hp : 0 < p) (he : 2^p*X.card = (univ : Finset α).card) :
    Cert (34*p+4) (fun D _ _ => X ∈ D.names ∧
      ∀ {V β : Type} [Fintype β] [DecidableEq β] {χ : Coloring V β ℚ}
        {b : Triangle χ} {hD : D.Good} (e : Lamp hD b),
      (e.s X).Prescribed p (1/2^p)) := by
  simpa only [Nat.cast_one] using dyadic hp
    (show 1 ≤ 2^p from Nat.pow_pos (by decide)) ⟨_,he.symm⟩ (he.trans (one_mul _).symm)

/-! The two sums at a group boundary and the first signed excess. -/

/-- Both sides have the same size on the source, so they can use
the same total name. Their partitions are registered separately. -/
theorem bridge (hr : 0 < r) (h : Bridge r (univ : Finset α).card X.card Y.card) :
    Cert (46+34*r) (fun D _ _ => ∀ {V β : Type} [Fintype β] [DecidableEq β] {χ : Coloring V β ℚ}
        {b : Triangle χ} {hD : D.Good} (e : Lamp hD b),
      ∃ fixed left right : Signal b, fixed.Prescribed r (1/2^r) ∧
        left.Add (e.s Y) fixed ∧ right.Add (e.s X) (e.s X) ∧ left.Copy right) := by
  obtain ⟨Z,_,hz⟩ := exists_subset_card_eq h.2
  have he := h.1
  rw [← hz] at he
  have le : Y.card ≤ Z.card := Nat.le_of_mul_le_mul_left
    (show 2^r*Y.card ≤ 2^r*Z.card by omega) (Nat.pow_pos (by decide))
  obtain ⟨W,hw,eq⟩ := exists_subset_card_eq le
  have hl : 2^r*(Z \ W).card = (univ : Finset α).card := by
    rw [card_sdiff_of_subset hw,eq,Nat.mul_sub]
    omega
  have sub : Z.card = Y.card + (Z \ W).card := by
    rw [card_sdiff_of_subset hw,eq]
    omega
  rw [two_mul] at hz
  apply ((((add sub).and (add hz)).and (unit hr hl)).mono
    (show 21+21+(34*r+4) ≤ 46+34*r by omega)).imp
  intro D B f rd h'
  obtain ⟨⟨⟨_,_,_,left⟩,_,_,_,right⟩,_,fixed⟩ := h'
  intro V β _ _ χ b hD e
  exact ⟨_,_,_,fixed e,left e,right e,Signal.self_copy _⟩

theorem initial (hr : 0 < r) (h : Excess X (univ : Finset α).card r R k P) :
    Cert (17+34*r) (fun D _ _ => P 0 ∈ D.names ∧
      ∀ {V β : Type} [Fintype β] [DecidableEq β] {χ : Coloring V β ℚ}
        {b : Triangle χ} {hD : D.Good} (e : Lamp hD b),
      ∃ fixed : Signal b, fixed.Prescribed r (1/2^r) ∧
        Nonempty (Split (e.s X) (e.s (P 0)) fixed)) := by
  apply (((part h.sub).and (unit hr h.baseline)).mono
    (show 13+(34*r+4) ≤ 17+34*r by omega)).imp
  intro D B f rd h'
  obtain ⟨⟨p,_,_,split⟩,_,fixed⟩ := h'
  refine ⟨p,?_⟩
  intro V β _ _ χ b hD e
  exact ⟨_,fixed e,split e⟩

/-! A low-bit counter uses one averaging gate per bit. Naming and
reading the bits themselves is a separate Boolean circuit. -/

theorem circuit_built (hr : 0 < r) (fit : E.length < 2^l)
    (hd : 2^(l+r) ∣ (univ : Finset α).card) (h : Circuit univ E l r acc) :
    Cert (47*l+(34*(l+r)+4)) (fun D _ _ => ∀ {V β : Type} [Fintype β] [DecidableEq β] {χ : Coloring V β ℚ}
        {b : Triangle χ} {hD : D.Good} (e : Lamp hD b),
      (e.s (acc 0)).Empty ∧
      (∀ j < l, (e.s (acc (j+1))).Average (e.s (acc j)) (e.s (signal univ E j))) ∧
      (e.s (acc l)).Dyadic E.length (l+r)) := by
  have av := ColorSignals.indexed l (n := 47)
    (p := fun j D _ _ => acc j ∈ D.names ∧ signal univ E j ∈ D.names ∧
      acc (j+1) ∈ D.names ∧
      ∀ {V β : Type} [Fintype β] [DecidableEq β] {χ : Coloring V β ℚ}
        {b : Triangle χ} {hD : D.Good} (e : Lamp hD b),
      (e.s (acc (j+1))).Average (e.s (acc j)) (e.s (signal univ E j)))
    (fun j hj => average (h.next j hj))
  have le : l < l+r := by omega
  have fit' := fit.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) le.le)
  apply (av.and (built fit' hd h.target)).imp
  intro D B f rd h'
  obtain ⟨steps,_,target⟩ := h'
  intro V β _ _ χ b hD e
  exact ⟨by rw [h.empty]; exact e.empty,fun j hj => (steps j hj).2.2.2 e,target e⟩

theorem circuit (hr : 0 < r) (fit : E.length < 2^l)
    (hd : 2^(l+r) ∣ (univ : Finset α).card) (h : Circuit univ E l r acc) :
    Cert (47*l+(34*(l+r)+4)) (fun D _ _ => ∀ {V β : Type} [Fintype β] [DecidableEq β] {χ : Coloring V β ℚ}
        {b : Triangle χ} {hD : D.Good} (e : Lamp hD b),
      (e.s (acc 0)).Empty ∧
      (∀ j < l, (e.s (acc (j+1))).Average (e.s (acc j)) (e.s (signal univ E j))) ∧
      (e.s (acc l)).Prescribed (l+r) ((E.length:ℚ)/2^r/2^l)) := by
  apply (circuit_built hr fit hd h).imp
  intro D B f rd act V β _ _ χ b hD e
  obtain ⟨empty,steps,target⟩ := act e
  refine ⟨empty,steps,?_⟩
  rw [div_div,mul_comm,← pow_add]
  exact target.pieces.prescribed

end Theory.ColorGates
end
