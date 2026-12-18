module
public import Theory.ColorAxis
public import Theory.ColorSignals
import Mathlib.Tactic.Linarith

/-!
# Transferring group and grid boundaries

A signed or ordinary positive intersection uses one lookup and at
most one intersection per axis. The pairs requiring a size bridge
are the consecutive pairs left over after removing all internal
steps. There is one such bridge per change of group, counting changes
of grid too. Only the last group has a terminal constraint.
-/

@[expose] public section
namespace Theory.ColorEnds

open Finset Theory.ColorData Theory.ColorAxis Theory.ColorInverse Theory.ColorFamilies
  Theory.ColorOrder Theory.ColorPerturb

variable {α : Type} [DecidableEq α] [Fintype α] {r : ℕ} {gs : List (Frame r)}

/-! ## One named intersection -/

private def together {β : Type} (B : Finset β) (v : β → Tuple r)
    (p : Fin r → Mask → Prop) [∀ i, DecidablePred (p i)] (I : Finset (Fin r)) :=
  B.filter fun x => ∀ i ∈ I, p i (v x i)

private theorem insert_axis {β : Type} [DecidableEq β] (B : Finset β) (v : β → Tuple r)
    (p : Fin r → Mask → Prop) [∀ i, DecidablePred (p i)] (i : Fin r) (I : Finset (Fin r)) :
    together B v p (insert i I) = together B v p I ∩ B.filter (fun x => p i (v x i)) := by
  ext x
  simp [together,and_assoc,and_left_comm,and_comm]

private theorem axes (g : Frame r) (u : α → Tuple r) (p : Fin r → Mask → Prop)
    [∀ i, DecidablePred (p i)] (I : Finset (Fin r)) :
    LogicCert (21*I.card) (fun D B f => ∀ v, Labels g u D B f v →
      f (together univ u p I) = together B v p I) := by
  induction I using Finset.induction_on with
  | empty =>
    rw [card_empty,mul_zero]
    apply LogicCert.free
    intro D B f rd v hv
    simp [together,rd.full]
  | @insert i I hi ih =>
    rw [card_insert_of_notMem hi, Nat.mul_add, Nat.mul_one]
    apply (ih.and ((lookup g u i (p i)).and
      (LogicCert.inter (together univ u p I) (univ.filter (fun x => p i (u x i)))))).imp
    intro D B f _ h v hv
    rw [insert_axis,insert_axis,h.2.2.2.2.2,h.1 v hv,h.2.1 v hv]

/-- Transfer the positive intersection with one sign adjusted.
No support, size or sign condition on the mask is required. -/
theorem adjusted (g : Frame r) (u : α → Tuple r) (X : Tuple r) (i : Fin r) (σ : ℚ) :
    LogicCert (21*r) (fun D B f => ∀ v, Labels g u D B f v →
      f (signed univ u X i σ) = signed B v X i σ) := by
  apply (axes g u (fun j z => (if j = i then σ else 1)*w (X j) z = 1) (support X)).mono
  exact Nat.mul_le_mul_left _ (by simpa using card_le_univ (support X))

/-- Transfer an ordinary intersection. -/
theorem ordinary_read (g : Frame r) (u : α → Tuple r) (X : Tuple r) :
    LogicCert (21*r) (fun D B f => ∀ v, Labels g u D B f v →
      f (ordinary univ u X) = ordinary B v X) := by
  apply (axes g u (fun j z => w (X j) z = 1) (support X)).mono
  exact Nat.mul_le_mul_left _ (by simpa using card_le_univ (support X))

theorem plain (g : Frame r) (u : α → Tuple r) (X : Tuple r) :
    Cert (21*r) (fun D B f => ∀ v, Match g u D B f v →
      f (ordinary univ u X) = ordinary B v X) :=
  (ordinary_read g u X).cert.imp fun _ _ _ _ read v e => read v e.toLabels

/-! ## Counting the pairs that change groups -/

/-- Remove all within-group pairs, irrespective of how many ordinary
rectangle tests the groups contain. -/
def gaps (d : Frame r) := (pairs d.plan.words).toFinset \ d.tests.toFinset

theorem mem_gaps {d : Frame r} {X Y : Tuple r} :
    (X,Y) ∈ gaps d ↔ Step d.plan.words X Y ∧ ¬ d.plan.Inside X Y := by
  rw [gaps,mem_sdiff,List.mem_toFinset,List.mem_toFinset,mem_pairs,d.in_tests]

private theorem tests_nodup (d : Frame r) : d.tests.Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun i _ => pairs_nodup (d.plan.group i).nodup,?_⟩
  apply (List.nodup_flatMap.mp d.plan.words_nodup).2.imp
  intro a b disj
  apply List.disjoint_iff_ne.mpr
  rintro ⟨X,Y⟩ h₁ _ h₂ rfl
  exact List.disjoint_iff_ne.mp disj X (mem_pairs.mp h₁).left X (mem_pairs.mp h₂).left rfl

theorem gap_count (d : Frame r) : (gaps d).card = d.plan.keys.length-1 := by
  have sub : d.tests.toFinset ⊆ (pairs d.plan.words).toFinset := by
    rintro ⟨X,Y⟩ h
    exact List.mem_toFinset.mpr (mem_pairs.mpr
      (d.plan.inside_step (d.in_tests.mp (List.mem_toFinset.mp h))))
  rw [gaps,card_sdiff_of_subset sub,List.toFinset_card_of_nodup (pairs_nodup d.plan.words_nodup),
    List.toFinset_card_of_nodup (tests_nodup d),pairs_length,d.num_tests]
  have h := d.plan.steps_exact
  rw [← d.plan.words_length,← d.plan.keys_length] at h
  omega


/-! ## The cost of a whole list of grids -/

private def internal (gs : List (Frame r)) :=
  (gs.map fun d => d.plan.keys.length - 1).sum

/-- Sum over the nonempty groups of each grid, then add one link
for each change of grid. -/
private theorem link_count (gs : List (Frame r)) :
    internal gs + (gs.length-1) = (gs.map fun d => d.plan.keys.length).sum - 1 := by
  have eq : internal gs + gs.length = (gs.map fun d => d.plan.keys.length).sum := by
    induction gs with
    | nil => rfl
    | cons d gs ih =>
      have nonempty : d.plan.keys ≠ [] := by
        intro h
        have e := d.head
        simp [Plan.words,h] at e
      have pos := List.length_pos_of_ne_nil nonempty
      simp only [internal,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
      omega
  cases gs with
  | nil => rfl
  | cons d gs => rw [List.length_cons] at eq ⊢; omega

/-- Each link uses two intersections and one size bridge. The last
intersection and its dyadic prescription occur only once. -/
def cost (r : ℕ) (gs : List (Frame r)) :=
  ((gs.map fun d => d.plan.keys.length).sum - 1)*(76*r+42) + (55*r+68)

theorem cost_le (r : ℕ) (gs : List (Frame r)) :
    cost r gs ≤ (gs.map fun d => d.plan.keys.length).sum*(76*r+42) + (55*r+68) :=
  Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _

private theorem link (d e : Frame r) (u v : α → Tuple r) (X Y : Tuple r)
    (h : Bridge r (univ : Finset α).card (ordinary univ u X).card (ordinary univ v Y).card) :
    Cert (76*r+42) (fun D B f => ∀ z w, Match d u D B f z → Match e v D B f w →
      Bridge r B.card (ordinary B z X).card (ordinary B w Y).card) := by
  rw [show 76*r+42 = (21*r+21*r)+(42+34*r) by omega]
  apply (((plain d u X).and (plain e v Y)).and (ColorSignals.bridge h)).imp
  intro D B f _ H z w hz hw
  rw [← H.1.1 z hz,← H.1.2 w hw]
  exact H.2

private def PerGrid (d : Frame r) (u : α → Tuple r) : Goal α := fun D B f =>
  ∀ v, Match d u D B f v → ∀ X Y, Step d.plan.words X Y → ¬ d.plan.Inside X Y →
    Bridge r B.card (ordinary B v X).card (ordinary B v Y).card

private theorem grid (d : Frame r) (u : α → Tuple r)
    (h : ∀ X Y, Step d.plan.words X Y → ¬ d.plan.Inside X Y →
      Bridge r (univ : Finset α).card (ordinary univ u X).card (ordinary univ u Y).card) :
    Cert ((d.plan.keys.length-1)*(76*r+42)) (PerGrid d u) := by
  rw [← gap_count]
  have parts := Cert.all (gaps d) (n:=76*r+42)
    (p:=fun xy D B f => ∀ v, Match d u D B f v → Bridge r B.card
      (ordinary B v xy.1).card (ordinary B v xy.2).card) (by
        rintro ⟨X,Y⟩ hxy
        obtain ⟨s,b⟩ := mem_gaps.mp hxy
        apply (link d d u u X Y (h X Y s b)).imp
        exact fun _ _ _ _ H v hv => H v v hv hv)
  apply parts.imp
  intro D B f _ H v hv X Y s b
  exact H (X,Y) (mem_gaps.mpr ⟨s,b⟩) v hv

variable {U : Frame r → α → Tuple r}

private theorem boundary (h : ∀ d ∈ gs, ∀ X Y,
    Step d.plan.words X Y → ¬ d.plan.Inside X Y →
      Bridge r (univ : Finset α).card (ordinary univ (U d) X).card (ordinary univ (U d) Y).card) :
    Cert (internal gs * (76*r+42)) (fun D B f => ∀ d ∈ gs, PerGrid d (U d) D B f) := by
  induction gs with
  | nil =>
    rw [show internal ([] : List (Frame r)) = 0 from rfl,zero_mul]
    exact Cert.free (by simp)
  | cons d gs ih =>
    rw [show internal (d :: gs) = (d.plan.keys.length-1) + internal gs from rfl, Nat.add_mul]
    apply ((grid d (U d) (h d List.mem_cons_self)).and
      (ih (fun e he => h e (List.mem_cons_of_mem _ he)))).imp
    intro D B f _ H e he
    rcases List.mem_cons.mp he with rfl|he
    · exact H.1
    exact H.2 e he


private theorem cross (h : ∀ d e, Step gs d e →
    Bridge r (univ : Finset α).card (ordinary univ (U d) d.last).card
      (ordinary univ (U e) e.first).card) :
    Cert ((gs.length-1)*(76*r+42)) (fun D B f =>
      ∀ V : Frame r → ℕ → Tuple r, (∀ d ∈ gs, Match d (U d) D B f (V d)) →
      ∀ d e, Step gs d e → Bridge r B.card (ordinary B (V d) d.last).card
        (ordinary B (V e) e.first).card) := by
  classical
  have parts := Cert.all (pairs gs).toFinset (n:=76*r+42)
    (p:=fun de D B f => ∀ z w, Match de.1 (U de.1) D B f z → Match de.2 (U de.2) D B f w →
      Bridge r B.card (ordinary B z de.1.last).card (ordinary B w de.2.first).card) (by
        rintro ⟨d,e⟩ m
        exact link d e (U d) (U e) d.last e.first (h d e (mem_pairs.mp (List.mem_toFinset.mp m))))
  have le := (List.toFinset_card_le (pairs gs)).trans_eq (pairs_length gs)
  apply (parts.mono (Nat.mul_le_mul_right _ le)).imp
  intro D B f _ H V hv d e s
  exact H (d,e) (List.mem_toFinset.mpr (mem_pairs.mpr s)) (V d) (V e) (hv d s.left) (hv e s.right)

private theorem terminal (h : ∀ d, gs.getLast? = some d →
    Terminal r (univ : Finset α).card (ordinary univ (U d) d.last).card) :
    Cert (55*r+68) (fun D B f =>
      ∀ V : Frame r → ℕ → Tuple r, (∀ d ∈ gs, Match d (U d) D B f (V d)) →
      ∀ d, gs.getLast? = some d → Terminal r B.card (ordinary B (V d) d.last).card) := by
  cases last : gs.getLast? with
  | none =>
    apply Cert.mono (n:=0) _ (Nat.zero_le _)
    exact Cert.free (by simp)
  | some d =>
    rw [show 55*r+68 = 21*r + 34*(r+2) by omega]
    apply ((plain d (U d) d.last).and (ColorSignals.terminal (h d last))).imp
    intro D B f _ H V hv e he
    rw [← Option.some.inj he,← H.1 (V d) (hv d (List.mem_of_getLast? last))]
    exact H.2

/-- Transfer the three conditions on the edges between groups and
on the end of the last grid. Every reading and every compatible
choice of decoded grid labels obeys the same conditions. -/
theorem transfer {hr : 0 < r} {A : ℤ} {k : ℕ} (tab : Table hr gs A k univ U) :
    Cert (cost r gs) (fun D B f =>
      ∀ V : Frame r → ℕ → Tuple r, (∀ d ∈ gs, Match d (U d) D B f (V d)) →
      (∀ d ∈ gs, ∀ X Y, Step d.plan.words X Y → ¬ d.plan.Inside X Y →
        Bridge r B.card (ordinary B (V d) X).card (ordinary B (V d) Y).card) ∧
      (∀ d e, Step gs d e →
        Bridge r B.card (ordinary B (V d) d.last).card (ordinary B (V e) e.first).card) ∧
      (∀ d, gs.getLast? = some d →
        Terminal r B.card (ordinary B (V d) d.last).card)) := by
  rw [cost,← link_count,Nat.add_mul]
  apply (((boundary tab.boundary).and (cross tab.cross)).and (terminal tab.terminal)).imp
  intro D B f _ H V hv
  exact ⟨fun d hd => H.1.1 d hd (V d) (hv d hd),H.1.2 V hv,H.2 V hv⟩

end Theory.ColorEnds
end
