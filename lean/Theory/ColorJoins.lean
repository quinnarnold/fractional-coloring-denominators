module
public import Theory.ColorBuild
public import Theory.ColorGates
public import Theory.ColorDecoded
public import Theory.ColorLayout

/-!
# Boundary and endpoint gates for the stability argument

Only the changing groups and the endpoints need additional ordinary
intersections. Every certificate works with any common choice of the
decoded labels. The omitted-moment hypotheses are supplied later by
the pair tests on the same labels.
-/

@[expose] public section
noncomputable section
namespace Theory.ColorJoins

open Finset Theory.ColorData Theory.ColorLamp Theory.ColorInverse Theory.ColorOrder
  Theory.ColorBuild Theory.ColorDecoded Theory.ColorLayout Theory.ColorControls
  Theory.ColorControls.Indexed Theory.ColorStability

variable {α β W : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {r n : ℕ} {hr : 0 < r} {gs : List (Frame r)} {A : ℤ} {S : Source α hr gs A}
  {D : Book α} {hD : D.Good} {χ : Coloring W β ℚ} {b : Triangle χ} {e : Lamp hD b}
  {V : Frame r → β → Tuple r} {d d' : Frame r} {X Y : Tuple r}

def cost (r : ℕ) (gs : List (Frame r)) :=
  (ColorScores.keyCount gs + gs.length)*(76*r+46) + (110*r+89)

/-- All four kinds of size control on actual frame moments. -/
structure Ready (S : Source α hr gs A) (e : Lamp hD b) (V : Frame r → β → Tuple r) : Prop where
  within : ∀ d ∈ gs, ∀ X Y, Step d.plan.words X Y → ¬ d.plan.Inside X Y →
    Moments.Boundary e.C r (Moments.moment b (V d) Y - 2*Moments.moment b (V d) X)
  cross : ∀ d d', Step gs d d' →
    Moments.Boundary e.C r
      (Moments.moment b (V d') d'.first - 2*Moments.moment b (V d) d.last)
  initial : Moments.Initial e.C r (e.s (S.P 0))
    (A.sign * Moments.moment b (V S.start) S.start.first)
  terminal : ∀ d, gs.getLast? = some d →
    Moments.Terminal e.C r (Moments.moment b (V d) d.last)

private theorem positive_reading {u : β → Tuple r} {s : Signal b}
    (ord : Moments.Ordinary e.C u X)
    (reads : e.C.Reads s (Moments.ordinary b u X (fun _ => 1))) :
    Moments.Reading e.C r s (Moments.moment b u X) :=
  ⟨u,X,fun _ => 1,ord,fun _ => Or.inl rfl,reads,by simp⟩

private theorem signed_reading {u : β → Tuple r} {s : Signal b} {i : Fin r}
    (hn : A ≠ 0) (ord : Moments.Ordinary e.C u X)
    (reads : e.C.Reads s
      (Moments.ordinary b u X (fun j => if j = i then (A.sign:ℚ) else 1))) :
    Moments.Reading e.C r s (A.sign * Moments.moment b u X) := by
  refine ⟨u,X,fun j => if j = i then (A.sign:ℚ) else 1,ord,?_,reads,?_⟩
  · intro j
    dsimp only
    split
    · exact sign_cases hn
    · exact Or.inl rfl
  · rw [prod_ite_eq',ite_eq_left (mem_univ _)]

/-- The very first tracked subset is nonempty on the source, so
the sign used to define it cannot be zero. -/
theorem nonzero (S : Source α hr gs A) : A ≠ 0 := by
  intro h
  have pos : 0 < (S.P 0).card := by rw [S.root]; exact Nat.pow_pos (by decide)
  obtain ⟨x,hx⟩ := card_pos.mp pos
  have hi := S.start.fullAxis hr S.start.first_mem ⟨0,hr⟩
  have e := (mem_filter.mp (S.excess.sub hx)).2 _ hi
  simp [h,signAt] at e

private def Link (S : Source α hr gs A) (d d' : Frame r) (X Y : Tuple r) : Goal α :=
  fun D _ _ => ∀ {W β : Type} [Fintype β] [DecidableEq β] {χ : Coloring W β ℚ}
      {b : Triangle χ} {hD : D.Good} (e : Lamp hD b) (V : Frame r → β → Tuple r),
    Decoded e gs S.U V →
    (∀ g ∈ gs, ∀ Z ∈ g.keep, Moments.Ordinary e.C (V g) Z) →
    Moments.Boundary e.C r (Moments.moment b (V d') Y - 2*Moments.moment b (V d) X)

private theorem link (S : Source α hr gs A) (hd : d ∈ gs) (hd' : d' ∈ gs)
    (hx : X ∈ d.keep) (hy : Y ∈ d'.keep)
    (h : Bridge r (univ : Finset α).card (ordinary univ (S.U d) X).card
      (ordinary univ (S.U d') Y).card) :
    Cert (76*r+46) (Link S d d' X Y) := by
  rw [show 76*r+46 = (21*r+21*r)+(46+34*r) by omega]
  apply (((ordinary_cert S.U d X).and (ordinary_cert S.U d' Y)).and
    (ColorGates.bridge hr h)).imp
  intro D B f rd h' W β _ _ χ b hD e V dec ord
  obtain ⟨⟨x,y⟩,gate⟩ := h'
  obtain ⟨fixed,left,right,level,lhs,rhs,copy⟩ := gate e
  exact ⟨_,_,fixed,left,right,_,_,
    positive_reading (ord _ hd _ hx) (x dec hd),
    positive_reading (ord _ hd' _ hy) (y dec hd'),level,lhs,rhs,copy,rfl⟩

/-- Enumerate just the within-grid changes of group. -/
private def changes (gs : List (Frame r)) :=
  gs.flatMap fun d => (ColorEnds.gaps d).toList.map (fun xy => (d,xy))

private theorem mem_changes : (d,X,Y) ∈ changes gs ↔
    d ∈ gs ∧ Step d.plan.words X Y ∧ ¬ d.plan.Inside X Y := by
  simp [changes,ColorEnds.mem_gaps]

private theorem changes_length (gs : List (Frame r)) :
    (changes gs).length ≤ ColorScores.keyCount gs := by
  induction gs with
  | nil => simp [changes,ColorScores.keyCount]
  | cons d gs ih =>
    simp only [changes,List.flatMap_cons,List.length_append,List.length_map,length_toList,
      ColorEnds.gap_count,ColorScores.keyCount,List.map_cons,List.sum_cons] at ih ⊢
    omega

private theorem links (S : Source α hr gs A) :
    Cert ((ColorScores.keyCount gs + gs.length)*(76*r+46)) (fun D _ _ =>
      ∀ {W β : Type} [Fintype β] [DecidableEq β] {χ : Coloring W β ℚ}
      {b : Triangle χ} {hD : D.Good} (e : Lamp hD b) (V : Frame r → β → Tuple r),
      Decoded e gs S.U V →
      (∀ g ∈ gs, ∀ Z ∈ g.keep, Moments.Ordinary e.C (V g) Z) →
      (∀ d ∈ gs, ∀ X Y, Step d.plan.words X Y → ¬ d.plan.Inside X Y →
        Moments.Boundary e.C r (Moments.moment b (V d) Y - 2*Moments.moment b (V d) X)) ∧
      (∀ d d', Step gs d d' →
        Moments.Boundary e.C r
          (Moments.moment b (V d') d'.first - 2*Moments.moment b (V d) d.last))) := by
  classical
  have mid := Cert.all (changes gs).toFinset (n := 76*r+46)
    (p := fun z => Link S z.1 z.1 z.2.1 z.2.2) (by
      rintro ⟨d,X,Y⟩ h
      obtain ⟨hd,st,miss⟩ := mem_changes.mp (List.mem_toFinset.mp h)
      exact link S hd hd (List.mem_toFinset.mpr st.left) (List.mem_toFinset.mpr st.right)
        (S.tab.boundary d hd X Y st miss))
  have cross := Cert.all (pairs gs).toFinset (n := 76*r+46)
    (p := fun z => Link S z.1 z.2 z.1.last z.2.first) (by
      rintro ⟨d,d'⟩ h
      have st := mem_pairs.mp (List.mem_toFinset.mp h)
      exact link S st.left st.right d.last_mem d'.first_mem (S.tab.cross d d' st))
  have bound₁ := (List.toFinset_card_le (changes gs)).trans (changes_length gs)
  have bound₂ := (List.toFinset_card_le (pairs gs)).trans
    ((pairs_length gs).le.trans (Nat.sub_le _ _))
  rw [Nat.add_mul]
  apply ((mid.mono (Nat.mul_le_mul_right _ bound₁)).and
    (cross.mono (Nat.mul_le_mul_right _ bound₂))).imp
  intro D B f rd h W β _ _ χ b hD e V dec ord
  constructor
  · intro d hd X Y st miss
    exact h.1 (d,X,Y) (List.mem_toFinset.mpr (mem_changes.mpr ⟨hd,st,miss⟩)) e V dec ord
  · intro d d' st
    exact h.2 (d,d') (List.mem_toFinset.mpr (mem_pairs.mpr st)) e V dec ord

/-- The first positive event carries the sign of the integer terminal
coefficient on axis zero. The tracked subset is the same source name
as in the exact period calculation. -/
private theorem first (S : Source α hr gs A) :
    Cert (55*r+17) (fun D _ _ => ∀ {W β : Type} [Fintype β] [DecidableEq β] {χ : Coloring W β ℚ}
      {b : Triangle χ} {hD : D.Good} (e : Lamp hD b) (V : Frame r → β → Tuple r),
      Decoded e gs S.U V →
      (∀ g ∈ gs, ∀ Z ∈ g.keep, Moments.Ordinary e.C (V g) Z) →
      Moments.Initial e.C r (e.s (S.P 0))
        (A.sign * Moments.moment b (V S.start) S.start.first)) := by
  rw [show 55*r+17 = 21*r+(17+34*r) by omega]
  apply ((adjusted_cert S.U S.start S.start.first ⟨0,hr⟩ A.sign).and
    (ColorGates.initial hr S.excess)).imp
  intro D B f rd h W β _ _ χ b hD e V dec ord
  obtain ⟨read,_,start⟩ := h
  have hd : S.start ∈ gs := List.mem_of_mem_head? S.head
  obtain ⟨fixed,pres,split⟩ := start e
  exact ⟨_,fixed,signed_reading (nonzero S) (ord _ hd _ S.start.first_mem)
    (read dec hd),pres,Or.inr split⟩

private theorem last (S : Source α hr gs A) :
    Cert (55*r+72) (fun D _ _ => ∀ {W β : Type} [Fintype β] [DecidableEq β] {χ : Coloring W β ℚ}
      {b : Triangle χ} {hD : D.Good} (e : Lamp hD b) (V : Frame r → β → Tuple r),
      Decoded e gs S.U V →
      (∀ g ∈ gs, ∀ Z ∈ g.keep, Moments.Ordinary e.C (V g) Z) →
      ∀ d, gs.getLast? = some d →
        Moments.Terminal e.C r (Moments.moment b (V d) d.last)) := by
  have ne : gs ≠ [] := by
    intro he
    have eq := S.head
    simp [he] at eq
  let d := gs.getLast ne
  have hd : d ∈ gs := List.getLast_mem _
  have hlast : gs.getLast? = some d := List.getLast?_eq_some_getLast _
  have five : 5 ≤ 2^(r+2) :=
    (show 5 ≤ 2^3 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have cert := ColorGates.dyadic (by omega : 0 < r+2) five S.tab.fixed.2
    (X := ordinary univ (S.U d) d.last) (S.tab.terminal d hlast)
  rw [show 55*r+72 = 21*r+(34*(r+2)+4) by omega]
  apply ((ordinary_cert S.U d d.last).and cert).imp
  intro D B f rd h W β _ _ χ b hD e V dec ord g hg
  have eq : g = d := Option.some.inj (hg.symm.trans hlast)
  rw [eq]
  refine ⟨_,positive_reading (ord _ hd _ d.last_mem) (h.1 dec hd),?_⟩
  simpa only [Nat.cast_ofNat] using h.2.2 e

/-- All boundary and endpoint readings work simultaneously for every
decoded assignment satisfying the ordinary intersection hypotheses. -/
theorem transfer (S : Source α hr gs A) :
    Cert (cost r gs) (fun D _ _ => ∀ {W β : Type} [Fintype β] [DecidableEq β] {χ : Coloring W β ℚ}
      {b : Triangle χ} {hD : D.Good} (e : Lamp hD b) (V : Frame r → β → Tuple r),
      Decoded e gs S.U V →
      (∀ g ∈ gs, ∀ Z ∈ g.keep, Moments.Ordinary e.C (V g) Z) →
      Ready S e V) := by
  rw [cost,show 110*r+89 = (55*r+17)+(55*r+72) by omega]
  apply ((links S).and ((first S).and (last S))).imp
  intro D B f rd h W β _ _ χ b hD e V dec ord
  obtain ⟨within,cross⟩ := h.1 e V dec ord
  exact ⟨within,cross,h.2.1 e V dec ord,h.2.2 e V dec ord⟩

/-! Matching the flattened layout, including the matrix sign convention. -/

variable {M : Layout (Grid gs) r n}

/-- The pair tests supply even the ordinary readings at boundaries.
No additional tests are introduced on retained masks. -/
theorem ordinary_of_pairs (layout : Identifies M)
    (pairs : PairsTested M e.C (fun d => V d.val)) :
    ∀ d ∈ gs, ∀ X ∈ d.keep, Moments.Ordinary e.C (V d) X := by
  intro d hd X hx
  obtain ⟨i,hi,eq,hz⟩ := (layout.retained_iff d X).mpr ⟨hd,hx⟩
  rw [← eq,← hz]
  exact pairs.ordinary_at hi

/-- The three inputs required by the indexed stability estimate. -/
structure Anchored (S : Source α hr gs A) (e : Lamp hD b) (V : Frame r → β → Tuple r)
    (M : Layout (Grid gs) r n) [DecidableEq (Grid gs)] : Prop where
  between : ∀ i < n, i ∉ M.T → Moments.Boundary e.C r
    (residual M.matrix (M.coordinates b (fun d => V d.val)) i)
  first : Moments.Initial e.C r (e.s (S.P 0))
    (A.sign * M.coordinates b (fun d => V d.val) 0)
  last : Moments.Terminal e.C r (M.coordinates b (fun d => V d.val) n)

theorem Ready.anchored [DecidableEq (Grid gs)] (h : Ready S e V) (layout : Identifies M) :
    Anchored S e V M := by
  constructor
  · intro i hi miss
    rw [M.join miss]
    simp only [Layout.coordinates]
    rcases layout.gap i hi miss with ⟨eq,st,no⟩|⟨st,hx,hy⟩
    · rw [eq]
      exact h.within _ (M.g i).property _ _ st no
    · rw [hx,hy]
      exact h.cross _ _ st
  · have eq : (M.g 0).val = S.start := Option.some.inj (layout.first.1.symm.trans S.head)
    simp only [Layout.coordinates,layout.first.2,eq]
    exact h.initial
  · simp only [Layout.coordinates,layout.last.2]
    exact h.terminal _ layout.last.1

theorem program (S : Source α hr gs A) :
    Cert (cost r gs) (fun D _ _ => ∀ {W β : Type} [Fintype β] [DecidableEq β] {χ : Coloring W β ℚ}
      {b : Triangle χ} {hD : D.Good} (e : Lamp hD b) (V : Frame r → β → Tuple r),
      Decoded e gs S.U V →
      ∀ {n : ℕ} {M : Layout (Grid gs) r n} [DecidableEq (Grid gs)],
        Identifies M → PairsTested M e.C (fun d => V d.val) → Anchored S e V M) := by
  apply (transfer S).imp
  intro D B f rd h W β _ _ χ b hD e V dec n M _ layout pairs
  exact (h e V dec (ordinary_of_pairs layout pairs)).anchored layout

end Theory.ColorJoins
end
