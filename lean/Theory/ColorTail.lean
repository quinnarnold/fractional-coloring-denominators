module
public import Theory.ColorGraph
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Finite palettes for a fresh chain of equal splits

The same
construction with no fresh colors also implements exact halving. All
sizes are integer counts. For a row the eight positions are the first
child's X,W,D, the second child's X,W,D, its mirror, and Z.
-/
@[expose] public section
noncomputable section
namespace Theory.ColorTail

open Finset GraphSignals

abbrev Row := Fin 8 → Finset ℕ

/-- The required adjacencies of one split. There are no comparisons
between the new children and signals elsewhere in the dictionary. -/
structure Block (t : ℕ) (a b c x d : Finset ℕ) (v : Row) : Prop where
  first : Signal t a b c (v 0) (v 1) (v 2)
  second : Signal t a b c (v 3) (v 4) (v 5)
  mirror : Tri t c (v 5) (v 6)
  split : Tri t (v 0) (v 6) (v 7)
  left : Disjoint (v 0) d
  right : Disjoint (v 3) d
  parent : Disjoint (v 7) x
  le : Disjoint (v 1) (v 3)
  ge : Disjoint (v 4) (v 0)

/-- The reference triangle and the additional colors. -/
structure Frame (t : ℕ) (a b c J : Finset ℕ) : Prop where
  base : Tri t a b c
  aj : Disjoint a J
  bj : Disjoint b J
  cj : Disjoint c J

/-- Only the two parent positions used in the next split appear here. -/
structure Ready (t : ℕ) (a c J x d : Finset ℕ) : Prop where
  size : x.card = t
  xa : Disjoint x a
  xd : Disjoint x d
  dc : Disjoint d c
  dj : Disjoint d J

variable {t m n r : ℕ} {a b c J x d : Finset ℕ}

/-- m colors at the endpoint require this many at an ancestor r steps
earlier, when each split can use the same e additional colors. -/
def need (r m e : ℕ) := 2^r * m + 3 * (2^r - 1) * e

theorem need_zero (m e : ℕ) : need 0 m e = m := by simp [need]

theorem need_succ (r m e : ℕ) : need (r+1) m e = 2 * need r m e + 3*e := by
  have h : 0 < (2:ℕ)^r := Nat.pow_pos (by decide)
  have he : (2:ℕ)^(r+1)-1 = 2*(2^r-1)+1 := by rw [pow_succ]; omega
  unfold need
  rw [he,pow_succ]
  ring

private theorem pieces (P : Finset ℕ) (m e : ℕ) (h : P.card = 2*m + 3*e) :
    ∃ U V F : Finset ℕ, U ⊆ P ∧ V ⊆ P ∧ F ⊆ P ∧ Disjoint U V ∧
      Disjoint U F ∧ Disjoint V F ∧ U.card = m ∧ V.card = m+e ∧ F.card = e := by
  obtain ⟨U,hu,cu⟩ := exists_subset_card_eq (show m ≤ P.card by omega)
  have h₁ := card_sdiff_of_subset hu
  obtain ⟨V,hv,cv⟩ := exists_subset_card_eq (show m+e ≤ (P \ U).card by omega)
  have h₂ := card_sdiff_of_subset hv
  obtain ⟨F,hf,cf⟩ := exists_subset_card_eq (show e ≤ ((P \ U) \ V).card by omega)
  exact ⟨U,V,F,hu,hv.trans sdiff_subset,(hf.trans sdiff_subset).trans sdiff_subset,
    disjoint_sdiff.mono_right hv,disjoint_sdiff.mono_right (hf.trans sdiff_subset),
    disjoint_sdiff.mono_right hf,cu,cv,cf⟩

private theorem Ready.room (f : Frame t a b c J) (h : Ready t a c J x d) :
    (x ∩ b).card ≤ (c \ x).card := by
  have hd : Disjoint (x ∩ b) (c ∩ x) :=
    (f.base.2.2.2.2.1.mono_left inter_subset_right).mono_right inter_subset_left
  have h₁ := card_le_card (show (x ∩ b) ∪ (c ∩ x) ⊆ x from
    union_subset inter_subset_left inter_subset_right)
  rw [card_union_of_disjoint hd,h.size] at h₁
  have h₂ := card_sdiff_add_card_inter c x
  rw [f.base.2.2.1] at h₂
  omega

/-- The two children use disjoint pieces U and V. The third piece F
is omitted in both D sets and appears on the mirror. The C-prefix K
can be any sufficiently large part outside the parent's X. -/
private structure Parts (t m : ℕ) (a b c J x d : Finset ℕ) where
  frame : Frame t a b c J
  ready : Ready t a c J x d
  parent : (x ∩ b).card = 2*m + 3*J.card
  U : Finset ℕ
  V : Finset ℕ
  F : Finset ℕ
  E : Finset ℕ
  E' : Finset ℕ
  K : Finset ℕ
  su : U ⊆ x ∩ b
  sv : V ⊆ x ∩ b
  sf : F ⊆ x ∩ b
  se : E ⊆ E'
  se' : E' ⊆ a
  sk : K ⊆ c \ x
  uv : Disjoint U V
  uf : Disjoint U F
  vf : Disjoint V F
  cu : U.card = m
  cv : V.card = m+J.card
  cf : F.card = J.card
  ce : E.card = m+J.card
  ce' : E'.card = m+2*J.card
  ck : K.card = m+J.card

private theorem parts (f : Frame t a b c J) (h : Ready t a c J x d)
    (hp : (x ∩ b).card = 2*m + 3*J.card) : Nonempty (Parts t m a b c J x d) := by
  obtain ⟨u,v,w,hu,hv,hw,duv,duw,dvw,cu,cv,cw⟩ := pieces _ _ _ hp
  have hb := card_le_card (inter_subset_right : x ∩ b ⊆ b)
  have ha := f.base.1
  have htb := f.base.2.1
  obtain ⟨ep,hep,cep⟩ := exists_subset_card_eq (show m+2*J.card ≤ a.card by omega)
  obtain ⟨e,he,ce⟩ := exists_subset_card_eq (show m+J.card ≤ ep.card by omega)
  have avail := h.room f
  obtain ⟨k,hk,ck⟩ := exists_subset_card_eq (show m+J.card ≤ (c \ x).card by omega)
  exact ⟨⟨f,h,hp,u,v,w,e,ep,k,hu,hv,hw,he,hep,hk,duv,duw,dvw,cu,cv,cw,ce,cep,ck⟩⟩

namespace Parts

private def colors (p : Parts t m a b c J x d) : Fin 8 → Finset ℕ
  | 0 => p.U ∪ (c \ p.K) ∪ J
  | 1 => p.K ∪ (a \ p.E)
  | 2 => p.E ∪ (b \ (p.U ∪ p.F))
  | 3 => p.V ∪ (c \ p.K)
  | 4 => p.K ∪ (a \ p.E)
  | 5 => p.E ∪ (b \ (p.V ∪ p.F)) ∪ J
  | 6 => p.V ∪ p.F ∪ (a \ p.E')
  | 7 => b \ (x ∩ b) ∪ p.E' ∪ p.K

private theorem tracked (p : Parts t m a b c J x d) : p.colors 0 ∩ b = p.U := by
  have h := p.su
  have d₁ := p.frame.base.2.2.2.2.1
  have d₂ := p.frame.bj
  ext z
  simp only [colors,subset_iff,disjoint_left,mem_union,mem_inter,mem_sdiff] at *
  grind

private theorem size (p : Parts t m a b c J x d) (i : Fin 8) :
    (p.colors i).card = t := by
  obtain ⟨⟨ha,hb,hc,dab,dbc,dac⟩,daj,dbj,dcj⟩ := p.frame
  have u := p.su.trans inter_subset_right
  have v := p.sv.trans inter_subset_right
  have f := p.sf.trans inter_subset_right
  have e := p.se.trans p.se'
  have k := p.sk.trans sdiff_subset
  have hu := p.cu
  have hv := p.cv
  have hf := p.cf
  have he := p.ce
  have he' := p.ce'
  have hk := p.ck
  have hp := p.parent
  have hmt : 2*m + 3*J.card ≤ t := hp.ge.trans
    ((card_le_card (inter_subset_right : x ∩ b ⊆ b)).trans hb.le)
  have hj : Disjoint (p.U ∪ (c \ p.K)) J := disjoint_union_left.mpr
    ⟨dbj.mono_left u,dcj.mono_left sdiff_subset⟩
  have hj' : Disjoint (p.E ∪ (b \ (p.V ∪ p.F))) J := disjoint_union_left.mpr
    ⟨daj.mono_left e,dbj.mono_left sdiff_subset⟩
  have d₁ : Disjoint p.K (a \ p.E) :=
    (dac.symm.mono_left k).mono_right sdiff_subset
  have d₂ : Disjoint (b \ (x ∩ b) ∪ p.E') p.K := disjoint_union_left.mpr
    ⟨(dbc.mono_left sdiff_subset).mono_right k,(dac.mono_left p.se').mono_right k⟩
  have hw : (p.K ∪ (a \ p.E)).card = t := by
    rw [card_union_of_disjoint d₁,card_sdiff_of_subset e]
    omega
  fin_cases i <;> simp only [colors]
  · rw [card_union_of_disjoint hj,
      card_union_of_disjoint ((dbc.mono_left u).mono_right sdiff_subset),
      card_sdiff_of_subset k]
    omega
  · exact hw
  · rw [card_union_of_disjoint ((dab.mono_left e).mono_right sdiff_subset),
      card_sdiff_of_subset (union_subset u f),card_union_of_disjoint p.uf]
    omega
  · rw [card_union_of_disjoint ((dbc.mono_left v).mono_right sdiff_subset),
      card_sdiff_of_subset k]
    omega
  · exact hw
  · rw [card_union_of_disjoint hj',
      card_union_of_disjoint ((dab.mono_left e).mono_right sdiff_subset),
      card_sdiff_of_subset (union_subset v f),card_union_of_disjoint p.vf]
    omega
  · rw [
      card_union_of_disjoint ((dab.symm.mono_left (union_subset v f)).mono_right sdiff_subset),
      card_union_of_disjoint p.vf,card_sdiff_of_subset p.se']
    omega
  · rw [card_union_of_disjoint d₂,
      card_union_of_disjoint ((dab.symm.mono_left sdiff_subset).mono_right p.se'),
      card_sdiff_of_subset inter_subset_right]
    omega

private theorem inside (p : Parts t m a b c J x d) (i : Fin 8) :
    p.colors i ⊆ a ∪ b ∪ c ∪ J := by
  have hu := p.su
  have hv := p.sv
  have hf := p.sf
  have he := p.se
  have he' := p.se'
  have hk := p.sk
  simp only [subset_iff,mem_inter,mem_sdiff] at hu hv hf he he' hk
  fin_cases i <;> simp only [colors,subset_iff,mem_union,mem_sdiff] <;> grind

private theorem fresh (p : Parts t m a b c J x d) : Disjoint (p.colors 2) J := by
  exact disjoint_union_left.mpr
    ⟨p.frame.aj.mono_left (p.se.trans p.se'),p.frame.bj.mono_left sdiff_subset⟩

private theorem block (p : Parts t m a b c J x d) : Block t a b c x d p.colors := by
  obtain ⟨⟨_,_,_,dab,dbc,dac⟩,daj,dbj,dcj⟩ := p.frame
  obtain ⟨_,dxa,dxd,ddc,ddj⟩ := p.ready
  have hu := p.su
  have hv := p.sv
  have hf := p.sf
  have he := p.se
  have he' := p.se'
  have hk := p.sk
  have uv := p.uv
  have uf := p.uf
  have vf := p.vf
  simp only [disjoint_left] at dab dbc dac daj dbj dcj dxa dxd ddc ddj uv uf vf
  simp only [subset_iff,mem_inter,mem_sdiff] at hu hv hf he he' hk
  refine ⟨⟨⟨p.size _,p.size _,p.size _,?_,?_,?_⟩,?_,?_,?_⟩,
    ⟨⟨p.size _,p.size _,p.size _,?_,?_,?_⟩,?_,?_,?_⟩,
    ⟨p.frame.base.2.2.1,p.size _,p.size _,?_,?_,?_⟩,
    ⟨p.size _,p.size _,p.size _,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩
  all_goals
    simp only [colors,disjoint_left,mem_union,mem_inter,mem_sdiff]
    grind

end Parts

/-- Before row zero the parent is an original vertex. Each later row
reads the corresponding position of its immediate predecessor. -/
def prev (initial : Finset ℕ) (v : ℕ → Row) (k : Fin 8) : ℕ → Finset ℕ
  | 0 => initial
  | j+1 => v j k

theorem fill (f : Frame t a b c J) (h : Ready t a c J x d)
    (hp : (x ∩ b).card = need r m J.card) :
    ∃ v : ℕ → Row, (∀ j < r,
      Block t a b c (prev x v 0 j) (prev d v 2 j) (v j) ∧
      ∀ k, v j k ⊆ a ∪ b ∪ c ∪ J) ∧ (prev x v 0 r ∩ b).card = m := by
  induction r generalizing x d with
  | zero =>
    rw [need_zero] at hp
    exact ⟨fun _ _ => ∅,fun j hj => by omega,hp⟩
  | succ r ih =>
    rw [need_succ] at hp
    obtain ⟨p⟩ := parts f h hp
    have next : Ready t a c J (p.colors 0) (p.colors 2) :=
      ⟨p.size _,p.block.first.2.1,p.block.first.1.2.2.2.2.2,p.block.first.2.2.2,p.fresh⟩
    obtain ⟨w,hw,he⟩ := ih next (by rw [p.tracked,p.cu])
    let v : ℕ → Row := fun j => Nat.casesOn j p.colors w
    have shift (u : Finset ℕ) (k : Fin 8) (j : ℕ) :
        prev u v k (j+1) = prev (p.colors k) w k j := by cases j <;> rfl
    refine ⟨v,?_,by rw [shift,he]⟩
    intro j hj
    cases j with
    | zero => exact ⟨p.block,p.inside⟩
    | succ j =>
      rw [shift,shift]
      exact hw j (by omega)

theorem Block.size {v : Row} (h : Block t a b c x d v) (i : Fin 8) : (v i).card = t := by
  fin_cases i
  · exact h.first.1.1
  · exact h.first.1.2.1
  · exact h.first.1.2.2.1
  · exact h.second.1.1
  · exact h.second.1.2.1
  · exact h.second.1.2.2.1
  · exact h.mirror.2.2.1
  · exact h.split.2.2.1

private theorem band {i j : ℕ} (h : i < j) (k : Fin m) : i*m + k.val < j*m :=
  calc
    _ < (i+1)*m := by rw [Nat.succ_mul]; omega
    _ ≤ _ := Nat.mul_le_mul_right m h

private def code (m : ℕ) : ℕ × Fin m ↪ ℕ where
  toFun z := z.1*m + z.2.val
  inj' := by
    rintro ⟨i,k⟩ ⟨j,l⟩ e
    change i*m + k.val = j*m + l.val at e
    have hij : i = j := by
      rcases lt_trichotomy i j with h|h|h
      · have := band h k
        omega
      · exact h
      · have := band h l
        omega
    subst j
    have hkl : k = l := Fin.ext (by omega)
    rw [hkl]

/-- Repeat the old colors without losing the exact overlap on the
initial signal. -/
theorem repeat_overlap {V : Type} {G : V → V → Prop} {F : V → Finset ℕ}
    (h : GraphEdge.Colouring G n t F) (m : ℕ) (u v : V) :
    ∃ H, GraphEdge.Colouring G (n*m) (t*m) H ∧
      (H u ∩ H v).card = (F u ∩ F v).card * m := by
  let H (i : V) := (F i ×ˢ (univ : Finset (Fin m))).map (code m)
  refine ⟨H,⟨?_,?_,?_⟩,?_⟩
  · intro i z hz
    obtain ⟨⟨j,k⟩,hj,rfl⟩ := mem_map.mp hz
    exact mem_range.mpr (band (mem_range.mp (h.1 i (mem_product.mp hj).1)) k)
  · intro i
    simp [H,h.2.1]
  · intro i j e
    apply (disjoint_map _).mpr
    exact disjoint_left.mpr fun _ hi hj => disjoint_left.mp (h.2.2 _ _ e)
      (mem_product.mp hi).1 (mem_product.mp hj).1
  · unfold H
    rw [← map_inter,← inter_product]
    simp

end Theory.ColorTail
end
end
