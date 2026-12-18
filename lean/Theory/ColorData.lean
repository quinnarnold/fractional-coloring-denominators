module
public import Theory.GraphThreshold
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Powerset

/-!
# Dictionaries of subsets for the coloring construction

A dictionary is designed on one known palette. Equalities of names
mean equality of actual subsets. A reading on another palette preserves
all true inclusions, disjoint pairs and size comparisons on these names.
Each listed split requires preservation of a disjoint union. Each test
has one named threshold and a finite family of forbidden names.
-/

@[expose] public section
namespace Theory.ColorData

open Finset
variable {α β : Type} [DecidableEq α] [Fintype α] [DecidableEq β]

abbrev Test (α : Type) := Finset α × Finset (Finset α)

structure Book (α : Type) where
  names : Finset (Finset α)
  splits : Finset (Finset α × Finset α)
  tests : Finset (Test α)

def allowed (B : Finset β) (f : Finset α → Finset β) (F : Finset (Finset α)) : Finset β :=
  B \ F.biUnion f

structure Book.Good (D : Book α) : Prop where
  root : (univ, ∅) ∈ D.splits
  pair : ∀ U V, (U,V) ∈ D.splits →
    U ∈ D.names ∧ V ∈ D.names ∧ U ∪ V ∈ D.names ∧ Disjoint U V
  test : ∀ L F, (L,F) ∈ D.tests →
    L ∈ D.names ∧ F ⊆ D.names ∧ L.card ≤ (allowed univ id F).card

structure Reads (D : Book α) (B : Finset β) (f : Finset α → Finset β) : Prop where
  zero : f ∅ = ∅
  full : f univ = B
  sub : ∀ U ∈ D.names, f U ⊆ B
  incl : ∀ U ∈ D.names, ∀ V ∈ D.names, U ⊆ V → f U ⊆ f V
  disj : ∀ U ∈ D.names, ∀ V ∈ D.names, Disjoint U V → Disjoint (f U) (f V)
  size : ∀ U ∈ D.names, ∀ V ∈ D.names, U.card ≤ V.card → (f U).card ≤ (f V).card
  split : ∀ U V, (U,V) ∈ D.splits → f U ∪ f V = f (U ∪ V)
  test : ∀ L F, (L,F) ∈ D.tests → (f L).card ≤ (allowed B f F).card

end Theory.ColorData
end
