module
public import Theory.ColorScores
public import Theory.ColorEnds
public import Theory.ColorTests

/-!
# From singleton readings to events on a larger palette

Each good color supplies a Boolean
reading of the dictionary on the singleton {0}. Its grid labels
determine the actual tests and each bit of their count. We extend
the labels to every other color before forming the list of events.
This preserves the pointwise binary expansion even at exceptional
colors. Only the agreement with the graph signals needs goodness.
-/

@[expose] public section
noncomputable section
namespace Theory.ColorDecoded

open Finset ColorData ColorControls ColorLamp ColorAxis ColorInverse
  ColorOrder ColorPerturb ColorTests

variable {α β W : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {D : Book α} {hD : D.Good} {χ : Coloring W β ℚ} {b : Triangle χ} {e : Lamp hD b}
  {r l : ℕ} {gs : List (Frame r)} {d : Frame r}
  {U : Frame r → α → Tuple r} {V : Frame r → β → Tuple r}

/-- One tuple per frame and per palette color. Only the tuple of a
good color has to agree with the signals of the axis partition. -/
structure Decoded (e : Lamp hD b) (gs : List (Frame r))
    (U : Frame r → α → Tuple r) (V : Frame r → β → Tuple r) : Prop where
  labels : ∀ x, e.C.Good x → ∀ d ∈ gs,
    Labels d (U d) D {0} (flag e.s x) (fun _ => V d x)

namespace Decoded

omit [DecidableEq α] in
theorem singleton {u : α → Tuple r} {f : Finset α → Finset ℕ} {v : ℕ → Tuple r}
    (hv : Labels d u D {0} f v) : Labels d u D {0} f (fun _ => v 0) := by
  refine ⟨fun _ _ => hv.cells 0 (mem_singleton_self _),?_⟩
  intro i z hz
  obtain ⟨a,h⟩ := hv.part i z hz
  refine ⟨a,?_⟩
  rw [h]
  exact filter_congr fun y hy => by rw [mem_singleton.mp hy]

/-- Apply the conclusion of ColorAxis.choices to the singleton
logical readings. An arbitrary fallback works on exceptional colors. -/
theorem extend (e : Lamp hD b) (h : ∀ B f, Logical D B f →
    ∃ v : Frame r → ℕ → Tuple r, ∀ d ∈ gs, Choice d (U d) D B f (v d))
    (fallback : Frame r → β → Tuple r) :
    ∃ V, Decoded e gs U V ∧ ∀ x, ¬ e.C.Good x → ∀ d, V d x = fallback d x := by
  classical
  have sel (x : β) (hx : e.C.Good x) := h _ _ (e.good x hx)
  let V (d : Frame r) (x : β) :=
    if hx : e.C.Good x then (sel x hx).choose d 0 else fallback d x
  refine ⟨V,⟨?_⟩,fun x hx d => dite_eq_right hx⟩
  intro x hx d hd
  unfold V
  rw [dite_eq_left hx]
  exact singleton ((sel x hx).choose_spec d hd).1

theorem choose (e : Lamp hD b) (h : ∀ B f, Logical D B f →
    ∃ v : Frame r → ℕ → Tuple r, ∀ d ∈ gs, Choice d (U d) D B f (v d)) :
    ∃ V, Decoded e gs U V := by
  obtain ⟨V,dec,_⟩ := extend e h (fun _ _ => origin r)
  exact ⟨V,dec⟩

theorem mem_flag (x : β) (X : Finset α) : 0 ∈ flag e.s x X ↔ x ∈ (e.s X).U := by
  by_cases hx : x ∈ (e.s X).U <;> simp [flag,hx]

omit [Fintype β] in
/-- The list sum retains repetitions. Each occurrence gives the
same summand in the singleton decoding and on the full palette. -/
theorem score_at (gs : List (Frame r)) (B : Finset β) (V : Frame r → β → Tuple r)
    {x : β} (hx : x ∈ B) :
    score (batch gs {0} (fun d (_ : ℕ) => V d x)) 0 = score (batch gs B V) x := by
  rw [ColorScores.score_batch,ColorScores.score_batch]
  apply congrArg List.sum
  apply List.map_congr_left
  intro g _
  rw [ColorScores.frameTests,ColorScores.frameTests,score,score,List.map_map,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro z _
  simp only [Function.comp_apply,rectangle,mem_filter,mem_singleton,hx,true_and]

variable (a : Decoded e gs U V)

include a

theorem scores (h : ∀ B f, Logical D B f → ∀ v : Frame r → ℕ → Tuple r,
    (∀ d ∈ gs, Labels d (U d) D B f (v d)) →
    ∀ j < l, f (signal univ (batch gs univ U) j) = signal B (batch gs B v) j)
    (j : ℕ) (hj : j < l) :
    e.C.Reads (e.s (signal univ (batch gs univ U) j)) (signal b.B (batch gs b.B V) j) := by
  refine ⟨filter_subset _ _,?_⟩
  intro x good
  have t := h _ _ (e.good x good) (fun d _ => V d x) (a.labels x good) j hj
  rw [← mem_flag,t]
  simp [signal,good.1,score_at gs b.B V good.1]


theorem ordinary_read (hd : d ∈ gs) (X : Tuple r)
    (h : ∀ B f, Logical D B f → ∀ v, Labels d (U d) D B f v →
      f (ordinary univ (U d) X) = ordinary B v X) :
    e.C.Reads (e.s (ordinary univ (U d) X)) (ordinary b.B (V d) X) := by
  refine ⟨filter_subset _ _,?_⟩
  intro x good
  have t := h _ _ (e.good x good) _ (a.labels x good d hd)
  rw [← mem_flag,t]
  simp only [ordinary,mem_filter,mem_singleton,good.1,true_and]

theorem adjusted (hd : d ∈ gs) (X : Tuple r) (i : Fin r) (σ : ℚ)
    (h : ∀ B f, Logical D B f → ∀ v, Labels d (U d) D B f v →
      f (signed univ (U d) X i σ) = signed B v X i σ) :
    e.C.Reads (e.s (signed univ (U d) X i σ)) (signed b.B (V d) X i σ) := by
  refine ⟨filter_subset _ _,?_⟩
  intro x good
  have t := h _ _ (e.good x good) _ (a.labels x good d hd)
  rw [← mem_flag,t]
  simp only [signed,mem_filter,mem_singleton,good.1,true_and]

omit a [Fintype β] [DecidableEq β] in
theorem ordinary_eq (b : Triangle χ) (v : β → Tuple r) (X : Tuple r) :
    ordinary b.B v X = Moments.ordinary b v X (fun _ => 1) := by
  simp [ordinary,Moments.ordinary,Moments.event,Moments.signed]

theorem normal (hd : d ∈ gs) (X : Tuple r)
    (h : ∀ B f, Logical D B f → ∀ v, Labels d (U d) D B f v →
      f (ordinary univ (U d) X) = ordinary B v X) :
    e.C.Reads (e.s (ordinary univ (U d) X)) (Moments.ordinary b (V d) X (fun _ => 1)) := by
  rw [← ordinary_eq]
  exact a.ordinary_read hd X h

theorem signed (hd : d ∈ gs) (X : Tuple r) (i : Fin r) (σ : ℚ)
    (h : ∀ B f, Logical D B f → ∀ v, Labels d (U d) D B f v →
      f (ColorInverse.signed univ (U d) X i σ) = ColorInverse.signed B v X i σ) :
    e.C.Reads (e.s (ColorInverse.signed univ (U d) X i σ))
      (Moments.ordinary b (V d) X (fun j => if j = i then σ else 1)) :=
  a.adjusted hd X i σ h

/-! ## Passing tests on the enlarged palette -/

/-- The forbidden names determine a test exactly on good colors,
even though their union may be inaccurate on the exceptional set. -/
theorem hits (hd : d ∈ gs) (p : Pattern r) {x : β} (good : e.C.Good x) :
    x ∈ allowed b.B (fun Z => (e.s Z).U) (p.banned d (U d)) ↔
      x ∈ p.hits b.B (V d) := by
  have labels := a.labels x good d hd
  have read := p.decode labels.cells (f := flag e.s x)
    (u := U d) (fun i z hz => (labels.part i z hz).2)
  have equivalence (F : Finset (Finset α)) :
      x ∈ allowed b.B (fun Z => (e.s Z).U) F ↔ 0 ∈ allowed {0} (flag e.s x) F := by
    simp only [allowed,mem_sdiff,good.1,mem_singleton,true_and,mem_biUnion,mem_flag]
  rw [equivalence,read]
  simp only [Pattern.hits,mem_filter,good.1,mem_singleton,true_and]

variable {L : ℕ → Finset α}

theorem tested (hd : d ∈ gs) (p : Pattern r) (ht : p.entry d (U d) L ∈ D.tests)
    (level : (e.s (L p.axes.card)).Prescribed p.axes.card (1/2^p.axes.card)) :
    e.C.Tested p.axes.card (p.hits b.B (V d)) := by
  obtain ⟨v,t⟩ := e.test _ _ ht
  refine ⟨v,e.s (L p.axes.card),⟨t.1,t.2.1,?_⟩,level⟩
  intro x good miss
  exact t.2.2 x good ((a.hits hd p good).not.mpr miss)

variable (incl : tests gs U L ⊆ D.tests)
  (levels : ∀ j, 1 ≤ j → j ≤ r → (e.s (L j)).Prescribed j (1/2^j))

include incl levels

theorem pair (hd : d ∈ gs) (X : Tuple r) (hx : X ∈ d.points)
    (hn : (support X).Nonempty) (hk : X ∉ d.keep) :
    ∃ i ∈ support X,
      e.C.Tested (support X).card (Moments.ordinary b (V d) X (fun _ => 1)) ∧
      e.C.Tested (support X).card (Moments.ordinary b (V d) X (Moments.flipAt i)) := by
  have signedTest (σ : ℚ) (hs : σ = 1 ∨ σ = -1) :
      e.C.Tested (support X).card
        (ColorInverse.signed b.B (V d) X ((support X).min' hn) σ) := by
    have t := a.tested hd (Pattern.ordinaryPair X σ)
      (incl (mem_tests.mpr ⟨d,hd,mem_grid.mpr (.inr
        ⟨X,mem_discarded.mpr ⟨hx,hk,hn⟩,σ,hs,rfl⟩)⟩))
      (levels _ (card_pos.mpr hn) (Pattern.ordinaryPair X σ).width)
    rw [Pattern.hit_pair hn] at t
    exact t
  refine ⟨_,min'_mem _ hn,?_,signedTest (-1) (.inr rfl)⟩
  have t := signedTest 1 (.inl rfl)
  rwa [signed_one,ordinary_eq] at t

theorem step (hr : 0 < r) (hd : d ∈ gs) (X Y : Tuple r) (hin : d.plan.Inside X Y) :
    e.C.Tested r (rectangle b.B (V d) X Y) := by
  have t := a.tested hd (Pattern.interior X Y)
    (incl (mem_tests.mpr ⟨d,hd,mem_grid.mpr (.inl ⟨X,Y,hin,rfl⟩)⟩))
    (by rw [Pattern.width_step]; exact levels r hr le_rfl)
  rwa [Pattern.width_step,Pattern.hit_step] at t

end Decoded

/-! ## Direct certificates

These versions supply the weighted conclusions to a larger Cert
without any additional names, splits or test vertices. In particular
the same chosen labels can be used at every boundary and in the score.
-/

theorem choice_cert {hr : 0 < r} {A : ℤ} {k H : ℕ}
    (tab : Table hr gs A k univ U) (high : ∀ d ∈ gs, d.height ≤ H) :
    Cert (gs.length*(r*(2^H*13))) (fun D _ _ =>
      ∀ {W β : Type} [Fintype β] [DecidableEq β] {χ : Coloring W β ℚ}
        {b : Triangle χ} {hD : D.Good} (e : Lamp hD b), ∃ V, Decoded e gs U V) := by
  apply Cert.imp (ColorAxis.choices tab high)
  intro D _ _ _ h W β _ _ χ b hD e
  exact Decoded.choose e h

theorem scores_cert (gs : List (Frame r)) (l : ℕ) (U : Frame r → α → Tuple r) :
    Cert (ColorScores.Cost r gs l) (fun D _ _ =>
      ∀ {W β : Type} [Fintype β] [DecidableEq β] {χ : Coloring W β ℚ}
        {b : Triangle χ} {hD : D.Good} {e : Lamp hD b} {V}, Decoded e gs U V →
        ∀ j < l, e.C.Reads (e.s (signal univ (batch gs univ U) j))
          (signal b.B (batch gs b.B V) j)) := by
  apply Cert.imp (ColorScores.scores gs l U)
  intro D _ _ _ h W β _ _ χ b hD e V a
  exact a.scores h

theorem ordinary_cert (U : Frame r → α → Tuple r) (d : Frame r) (X : Tuple r) :
    Cert (21*r) (fun D _ _ =>
      ∀ {W β : Type} [Fintype β] [DecidableEq β] {χ : Coloring W β ℚ}
        {b : Triangle χ} {hD : D.Good} {e : Lamp hD b} {gs V},
        Decoded e gs U V → d ∈ gs →
        e.C.Reads (e.s (ordinary univ (U d) X)) (Moments.ordinary b (V d) X (fun _ => 1))) := by
  apply Cert.imp (ColorEnds.ordinary_read d (U d) X)
  intro D _ _ _ h W β _ _ χ b hD e gs V a hd
  exact a.normal hd X h

theorem adjusted_cert (U : Frame r → α → Tuple r) (d : Frame r) (X : Tuple r)
    (i : Fin r) (σ : ℚ) :
    Cert (21*r) (fun D _ _ =>
      ∀ {W β : Type} [Fintype β] [DecidableEq β] {χ : Coloring W β ℚ}
        {b : Triangle χ} {hD : D.Good} {e : Lamp hD b} {gs V},
        Decoded e gs U V → d ∈ gs →
        e.C.Reads (e.s (signed univ (U d) X i σ))
          (Moments.ordinary b (V d) X (fun j => if j = i then σ else 1))) := by
  apply Cert.imp (ColorEnds.adjusted d (U d) X i σ)
  intro D _ _ _ h W β _ _ χ b hD e gs V a hd
  exact a.signed hd X i σ h

end Theory.ColorDecoded
end
