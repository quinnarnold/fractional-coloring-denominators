module
public import Theory.ColorCert
public import Theory.ColorControls

/-!
# Reading the subset dictionary on a larger palette

The logical conditions are exact on the good colors. Size comparisons
are kept as graph incidences, since their numeric consequences have
an error controlled by the enlarged palette.
-/

@[expose] public section

namespace Theory.ColorData

open Finset
variable {α : Type} [Fintype α] [DecidableEq α]

structure Logical (D : Book α) (B : Finset ℕ) (f : Finset α → Finset ℕ) : Prop where
  zero : f ∅ = ∅
  full : f univ = B
  sub : ∀ U ∈ D.names, f U ⊆ B
  incl : ∀ U ∈ D.names, ∀ V ∈ D.names, U ⊆ V → f U ⊆ f V
  disj : ∀ U ∈ D.names, ∀ V ∈ D.names, Disjoint U V → Disjoint (f U) (f V)
  split : ∀ U V, (U,V) ∈ D.splits → f U ∪ f V = f (U ∪ V)

end Theory.ColorData

namespace Theory.ColorLamp

open Finset Theory.ColorData Theory.ColorControls

variable {α : Type} [Fintype α] [DecidableEq α] {D : Book α}
  {V β : Type} [Fintype β] [DecidableEq β] {χ : Coloring V β ℚ}

def flag {b : Triangle χ} (s : Finset α → Signal b) (x : β) (X : Finset α) : Finset ℕ :=
  if x ∈ (s X).U then {0} else ∅

structure Lamp {α : Type} [Fintype α] [DecidableEq α] {D : Book α} (hD : D.Good)
    {V β : Type} [Fintype β] [DecidableEq β] {χ : Coloring V β ℚ} (b : Triangle χ) where
  C : Controls b
  s : Finset α → Signal b
  budget : C.count ≤ 2 * D.names.card + D.splits.card
  empty : (s ∅).Empty
  one : (s univ).One
  copy : ∀ X ∈ D.names, ∀ Y ∈ D.names, X.card = Y.card → (s X).Copy (s Y)
  split : ∀ X Y, (X,Y) ∈ D.splits → Nonempty (Split (s (X ∪ Y)) (s X) (s Y))
  test : ∀ L F, (L,F) ∈ D.tests →
    ∃ v, C.Test v (s L) (allowed b.B (fun X => (s X).U) F)
  good : ∀ x, C.Good x → Logical D {0} (flag s x)

end Theory.ColorLamp
end
