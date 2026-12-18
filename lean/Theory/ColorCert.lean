module
public import Theory.ColorData
import Mathlib.Tactic.Linarith

/-!
# Assembling finite certificates of subset calculations

The source is a fixed palette α. Names are actual subsets of α.
The cost of a certificate counts four vertices per named subset and
one per disjoint union. Tests each cost one further vertex and are
listed after the names have been chosen.
-/

@[expose] public section
namespace Theory.ColorData

open Finset
variable {α : Type} [DecidableEq α] [Fintype α]

abbrev Goal (α : Type) := Book α → Finset ℕ → (Finset α → Finset ℕ) → Prop

def Cert (n : ℕ) (P : Goal α) : Prop :=
  ∃ (N : Finset (Finset α)) (S : Finset (Finset α × Finset α)),
    4 * N.card + S.card ≤ n ∧
    (∀ U V, (U,V) ∈ S → U ∈ N ∧ V ∈ N ∧ U ∪ V ∈ N ∧ Disjoint U V) ∧
    ∀ (D : Book α) (B : Finset ℕ) (f : Finset α → Finset ℕ),
      Reads D B f → N ⊆ D.names → S ⊆ D.splits → P D B f

variable {n m : ℕ} {P Q : Goal α}

namespace Cert

theorem mono (h : Cert n P) (le : n ≤ m) : Cert m P := by
  obtain ⟨N,S,c,d,g⟩ := h
  exact ⟨N,S,c.trans le,d,g⟩

theorem imp (h : Cert n P)
    (step : ∀ D B f, Reads D B f → P D B f → Q D B f) : Cert n Q := by
  obtain ⟨N,S,c,d,g⟩ := h
  exact ⟨N,S,c,d,fun D B f r a b => step D B f r (g D B f r a b)⟩

theorem free (h : ∀ D B f, Reads D B f → P D B f) : Cert 0 P := by
  exact ⟨∅,∅,by simp,by simp,fun D B f r _ _ => h D B f r⟩

theorem and (h : Cert n P) (k : Cert m Q) :
    Cert (n+m) (fun D B f => P D B f ∧ Q D B f) := by
  obtain ⟨N,S,c,d,g⟩ := h
  obtain ⟨M,T,b,e,j⟩ := k
  refine ⟨N ∪ M, S ∪ T,?_,?_,?_⟩
  · have h₁ := card_union_le N M
    have h₂ := card_union_le S T
    omega
  · intro U V w
    rcases mem_union.mp w with left | right
    · obtain ⟨x,y,z,v⟩ := d U V left
      exact ⟨mem_union_left _ x,mem_union_left _ y,mem_union_left _ z,v⟩
    · obtain ⟨x,y,z,v⟩ := e U V right
      exact ⟨mem_union_right _ x,mem_union_right _ y,mem_union_right _ z,v⟩
  · intro D B f r a w
    exact ⟨g D B f r (subset_union_left.trans a) (subset_union_left.trans w),
      j D B f r (subset_union_right.trans a) (subset_union_right.trans w)⟩

theorem all {ι : Type} (I : Finset ι) {p : ι → Goal α}
    (each : ∀ i ∈ I, Cert n (p i)) :
    Cert (I.card*n) (fun D B f => ∀ i ∈ I, p i D B f) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp; exact free (by simp)
  | @insert i I hi ih =>
    rw [card_insert_of_notMem hi, Nat.add_mul, Nat.one_mul]
    apply ((ih (fun j h => each j (mem_insert_of_mem h))).and (each i (mem_insert_self i I))).imp
    intro D B f _ h j hj
    rcases mem_insert.mp hj with rfl | h'
    · exact h.2
    · exact h.1 j h'

theorem name (X : Finset α) : Cert 4 (fun D _ _ => X ∈ D.names) := by
  exact ⟨{X},∅,by simp,by simp,fun _ _ _ _ sub _ => sub (mem_singleton_self X)⟩

theorem split {X Y : Finset α} (hd : Disjoint X Y) :
    Cert 13 (fun D _ f => X ∈ D.names ∧ Y ∈ D.names ∧ X ∪ Y ∈ D.names ∧
      Disjoint (f X) (f Y) ∧ f X ∪ f Y = f (X ∪ Y)) := by
  refine ⟨{X,Y,X ∪ Y},{(X,Y)},?_,?_,?_⟩
  · have e := card_insert_le X ({Y,X ∪ Y} : Finset (Finset α))
    have a := card_insert_le Y ({X ∪ Y} : Finset (Finset α))
    rw [card_singleton] at a
    rw [card_singleton]
    omega
  · simp [hd]
  · intro D B f r a b
    have i := a (show X ∈ ({X,Y,X ∪ Y} : Finset (Finset α)) by simp)
    have j := a (show Y ∈ ({X,Y,X ∪ Y} : Finset (Finset α)) by simp)
    exact ⟨i,j,a (by simp),r.disj _ i _ j hd,r.split _ _ (b (by simp))⟩

end Cert

variable {D : Book α} {B : Finset ℕ} {f : Finset α → Finset ℕ}

theorem Reads.eq_size (r : Reads D B f) {X Y : Finset α} (hx : X ∈ D.names)
    (hy : Y ∈ D.names) (e : X.card = Y.card) : (f X).card = (f Y).card :=
  le_antisymm (r.size X hx Y hy e.le) (r.size Y hy X hx e.ge)

/-- A certificate can also remember the incidence of the split itself. -/
theorem Cert.pair {X Y : Finset α} (hd : Disjoint X Y) :
    Cert 13 (fun D _ _ => X ∈ D.names ∧ Y ∈ D.names ∧ X ∪ Y ∈ D.names ∧
      (X,Y) ∈ D.splits) := by
  refine ⟨{X,Y,X ∪ Y},{(X,Y)},?_,?_,?_⟩
  · have e := card_insert_le X ({Y,X ∪ Y} : Finset (Finset α))
    have a := card_insert_le Y ({X ∪ Y} : Finset (Finset α))
    rw [card_singleton] at a
    rw [card_singleton]
    omega
  · simp [hd]
  · exact fun _ _ _ _ a b => ⟨a (by simp),a (by simp),a (by simp),b (by simp)⟩

end Theory.ColorData
end
