module
public import Theory.ColorLamp

/-!
# Boolean calculations on every good color
-/

@[expose] public section
namespace Theory.ColorData

open Finset
variable {α : Type} [DecidableEq α] [Fintype α]

theorem Reads.logical {D : Book α} {B : Finset ℕ} {f : Finset α → Finset ℕ}
    (h : Reads D B f) : Logical D B f :=
  ⟨h.zero,h.full,h.sub,h.incl,h.disj,h.split⟩

def LogicCert (n : ℕ) (P : Goal α) : Prop :=
  Cert n fun D _ _ => ∀ B f, Logical D B f → P D B f

variable {n m : ℕ} {P Q : Goal α}

namespace LogicCert

theorem cert (h : LogicCert n P) : Cert n P :=
  Cert.imp h fun _ B f rd k => k B f rd.logical

theorem mono (h : LogicCert n P) (le : n ≤ m) : LogicCert m P := Cert.mono h le

theorem imp (h : LogicCert n P)
    (step : ∀ D B f, Logical D B f → P D B f → Q D B f) : LogicCert n Q :=
  Cert.imp h fun D _ _ _ k B f r => step D B f r (k B f r)

theorem free (h : ∀ D B f, Logical D B f → P D B f) : LogicCert 0 P :=
  Cert.free fun D _ _ _ => h D

theorem and (h : LogicCert n P) (k : LogicCert m Q) :
    LogicCert (n+m) (fun D B f => P D B f ∧ Q D B f) :=
  Cert.imp (Cert.and h k) fun _ _ _ _ t B f r => ⟨t.1 B f r,t.2 B f r⟩

theorem all {ι : Type} (I : Finset ι) {p : ι → Goal α}
    (each : ∀ i ∈ I, LogicCert n (p i)) :
    LogicCert (I.card*n) (fun D B f => ∀ i ∈ I, p i D B f) := by
  unfold LogicCert at *
  apply (Cert.all I each).imp
  exact fun _ _ _ _ a B f r i hi => a i hi B f r

theorem name (X : Finset α) : LogicCert 4 (fun D _ _ => X ∈ D.names) :=
  Cert.imp (Cert.name X) fun _ _ _ _ a _ _ _ => a

theorem split {X Y : Finset α} (hd : Disjoint X Y) :
    LogicCert 13 (fun D _ f => X ∈ D.names ∧ Y ∈ D.names ∧ X ∪ Y ∈ D.names ∧
      Disjoint (f X) (f Y) ∧ f X ∪ f Y = f (X ∪ Y)) := by
  unfold LogicCert
  apply (Cert.pair hd).imp
  rintro _ _ _ _ ⟨x,y,xy,k⟩ B f r
  exact ⟨x,y,xy,r.disj _ x _ y hd,r.split _ _ k⟩

theorem inter (X Y : Finset α) :
    LogicCert 17 (fun D _ f => X ∈ D.names ∧ Y ∈ D.names ∧ X ∩ Y ∈ D.names ∧
      f (X ∩ Y) = f X ∩ f Y) := by
  have hd : Disjoint (X ∩ Y) (X \ Y) :=
    disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 (mem_inter.mp h).2
  apply ((split hd).and (name Y)).imp
  intro D B f r h
  obtain ⟨⟨i,j,x,_,e⟩,y⟩ := h
  have eq : (X ∩ Y) ∪ (X \ Y) = X := by ext; simp
  rw [eq] at e x
  refine ⟨x,y,i,?_⟩
  have le := r.incl _ i _ y inter_subset_right
  have no := r.disj _ j _ y sdiff_disjoint
  rw [← e]
  ext z
  simp only [mem_inter,mem_union]
  exact ⟨fun k => ⟨.inl k,le k⟩,fun k => k.1.resolve_right
    (fun t => disjoint_left.mp no t k.2)⟩

theorem neg (X : Finset α) :
    LogicCert 13 (fun D B f => X ∈ D.names ∧ univ \ X ∈ D.names ∧
      f (univ \ X) = B \ f X) := by
  apply (split (X := X) (Y := univ \ X) sdiff_disjoint.symm).imp
  intro D B f r h
  obtain ⟨i,j,_,no,e⟩ := h
  have eq : X ∪ (univ \ X) = univ := by ext; simp
  rw [eq,r.full] at e
  refine ⟨i,j,?_⟩
  rw [← e]
  ext z
  simp only [mem_union,mem_sdiff]
  exact ⟨fun k => ⟨.inr k,fun q => disjoint_left.mp no q k⟩,fun k => k.1.resolve_left k.2⟩

end LogicCert
end Theory.ColorData
end
