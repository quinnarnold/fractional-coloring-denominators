module
public import Theory.ColorAxis
public import Theory.ColorPadding

/-!
# A single test dictionary for all grids

Every test uses one threshold and the names of the rejected axis parts.
The dictionary is designed once on a source palette. A reading that
decodes every axis transports all the lower bounds to its own palette.
The bound on test vertices is an upper bound because two tests with
identical data can share their vertex. The list of passing rectangles
in the score still counts every occurrence separately.
-/

@[expose] public section
noncomputable section
namespace Theory.ColorTests

open Finset Theory.ColorData Theory.ColorInverse Theory.ColorFamilies
  Theory.ColorOrder Theory.ColorPerturb Theory.ColorAxis

variable {α β : Type} [DecidableEq α] [Fintype α] [DecidableEq β]
  {r : ℕ} {d : Frame r} {u : α → Tuple r} {B : Finset β}
  {v : β → Tuple r} {f : Finset α → Finset β} {L : ℕ → Finset α}

structure Pattern (r : ℕ) where
  axes : Finset (Fin r)
  value : Fin r → Mask → ℚ

namespace Pattern

variable (p : Pattern r)

def hits (B : Finset β) (v : β → Tuple r) :=
  B.filter fun y => ∀ i ∈ p.axes, p.value i (v y i) = 1

def banned (d : Frame r) (u : α → Tuple r) :=
  p.axes.biUnion fun i =>
    ((range d.height).powerset.filter fun z => p.value i z ≠ 1).image
      (fun z => univ.filter fun x => u x i = z)

def entry (d : Frame r) (u : α → Tuple r) (L : ℕ → Finset α) : Test α :=
  (L p.axes.card, p.banned d u)

theorem width : p.axes.card ≤ r := (card_le_univ _).trans (Fintype.card_fin _).le

theorem mem_banned {S : Finset α} :
    S ∈ p.banned d u ↔ ∃ i ∈ p.axes, ∃ z ⊆ range d.height, p.value i z ≠ 1 ∧
      S = univ.filter fun x => u x i = z := by
  simp only [banned,mem_biUnion,mem_image,mem_filter,mem_powerset]
  constructor
  · rintro ⟨i,hi,z,⟨hz,bad⟩,e⟩
    exact ⟨i,hi,z,hz,bad,e.symm⟩
  · rintro ⟨i,hi,z,hz,bad,e⟩
    exact ⟨i,hi,z,⟨hz,bad⟩,e.symm⟩

/-- Removing the union of the forbidden names gives precisely the
decoded positive intersection, on either the source or target palette. -/
theorem decode (cells : ∀ y ∈ B, v y ∈ d.points)
    (part : ∀ i z, z ⊆ range d.height →
      f (univ.filter fun x => u x i = z) = B.filter fun y => v y i = z) :
    allowed B f (p.banned d u) = p.hits B v := by
  ext y
  rw [allowed,mem_sdiff,hits,mem_filter]
  constructor
  · rintro ⟨hy,kept⟩
    refine ⟨hy,?_⟩
    intro i hi
    by_contra bad
    have hz := d.on_cube.mp (cells y hy) i
    have name := (p.mem_banned (d := d) (u := u)).mpr ⟨i,hi,v y i,hz,bad,rfl⟩
    exact kept (mem_biUnion.mpr ⟨_,name,by rw [part _ _ hz]; exact mem_filter.mpr ⟨hy,rfl⟩⟩)
  · rintro ⟨hy,pass⟩
    refine ⟨hy,?_⟩
    intro reject
    obtain ⟨S,hS,mem⟩ := mem_biUnion.mp reject
    obtain ⟨i,hi,z,hz,bad,rfl⟩ := p.mem_banned.mp hS
    rw [part _ _ hz] at mem
    exact bad (by rw [← (mem_filter.mp mem).2]; exact pass i hi)

theorem source (cells : ∀ x ∈ (univ : Finset α), u x ∈ d.points)
    (levels : ∀ j ≤ r, 2^j * (L j).card = (univ : Finset α).card)
    (h : (univ : Finset α).card ≤ 2^p.axes.card * (p.hits univ u).card) :
    (p.entry d u L).1.card ≤ (allowed univ id (p.entry d u L).2).card := by
  change (L p.axes.card).card ≤ (allowed univ id (p.banned d u)).card
  rw [p.decode cells (fun _ _ _ => rfl)]
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (by decide : 0 < 2) p.axes.card)
  rw [levels _ p.width]
  exact h

theorem read {D : Book α} {B : Finset ℕ} {f : Finset α → Finset ℕ}
    {v : ℕ → Tuple r} (e : Reads D B f) (matchD : Match d u D B f v)
    (levels : ∀ j ≤ r, 2^j * (f (L j)).card = B.card)
    (test : p.entry d u L ∈ D.tests) :
    B.card ≤ 2^p.axes.card * (p.hits B v).card := by
  have h := e.test _ _ test
  change (f (L p.axes.card)).card ≤ (allowed B f (p.banned d u)).card at h
  rw [p.decode matchD.cells (fun i z hz => (matchD.part i z hz).2)] at h
  exact (levels _ p.width).symm.le.trans (Nat.mul_le_mul_left _ h)

def ordinaryPair (X : Tuple r) (σ : ℚ) : Pattern r where
  axes := support X
  value j z := if h : (support X).Nonempty then
    (if j = (support X).min' h then σ else 1) * w (X j) z else 1

def interior (X Y : Tuple r) : Pattern r where
  axes := univ
  value i z := test (X i) (Y i) z

omit [DecidableEq β] in
theorem hit_pair {X : Tuple r} (hn : (support X).Nonempty) (σ : ℚ) :
    (ordinaryPair X σ).hits B v = signed B v X ((support X).min' hn) σ := by
  ext y
  rw [hits,signed,mem_filter,mem_filter]
  simp only [ordinaryPair,signAt,dite_eq_left hn]

omit [DecidableEq β] in
theorem hit_step (X Y : Tuple r) : (interior X Y).hits B v = rectangle B v X Y := by
  ext y
  simp only [hits,interior,rectangle,mem_filter,mem_univ,true_implies]

theorem width_step (X Y : Tuple r) : (interior X Y).axes.card = r := by simp [interior]

end Pattern

/-- The constant mask is never used as a discarded-mask test. -/
def discarded (d : Frame r) := (d.points \ d.keep).erase (origin r)

theorem mem_discarded {X : Tuple r} :
    X ∈ discarded d ↔ X ∈ d.points ∧ X ∉ d.keep ∧ (support X).Nonempty := by
  rw [discarded,mem_erase,mem_sdiff]
  constructor
  · rintro ⟨ne,hx,hk⟩
    refine ⟨hx,hk,?_⟩
    by_contra hn
    apply ne
    funext i
    by_contra hi
    exact hn ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  · rintro ⟨hx,hk,hn⟩
    exact ⟨nonconstant hn,hx,hk⟩

def gridTests (d : Frame r) (u : α → Tuple r) (L : ℕ → Finset α) : Finset (Test α) :=
  d.tests.toFinset.image (fun z => (Pattern.interior z.1 z.2).entry d u L) ∪
  ((discarded d) ×ˢ ({1,-1} : Finset ℚ)).image
    (fun z => (Pattern.ordinaryPair z.1 z.2).entry d u L)

variable {gs : List (Frame r)} {U : Frame r → α → Tuple r} {t : Test α}

theorem mem_grid :
    t ∈ gridTests d u L ↔
      (∃ X Y, d.plan.Inside X Y ∧ (Pattern.interior X Y).entry d u L = t) ∨
      (∃ X ∈ discarded d, ∃ σ : ℚ, (σ = 1 ∨ σ = -1) ∧
        (Pattern.ordinaryPair X σ).entry d u L = t) := by
  simp only [gridTests,mem_union,mem_image,List.mem_toFinset,Prod.exists,Frame.in_tests,
    mem_product,mem_insert,mem_singleton]
  constructor
  · rintro (h | ⟨X,σ,⟨hx,hs⟩,eq⟩)
    · exact .inl h
    · exact .inr ⟨X,hx,σ,hs,eq⟩
  · rintro (h | ⟨X,hx,σ,hs,eq⟩)
    · exact .inl h
    · exact .inr ⟨X,σ,⟨hx,hs⟩,eq⟩

/-- The union is over a list of frames, so no decidable equality
on the frames or their rational-valued functions is needed. -/
def tests (gs : List (Frame r)) (U : Frame r → α → Tuple r)
    (L : ℕ → Finset α) : Finset (Test α) :=
  match gs with
  | [] => ∅
  | d::tail => gridTests d (U d) L ∪ tests tail U L

theorem mem_tests : t ∈ tests gs U L ↔ ∃ d ∈ gs, t ∈ gridTests d (U d) L := by
  induction gs with
  | nil => simp [tests]
  | cons d tail ih => simp [tests,ih]


/-! ## Counts on actual frames and the padding budget -/

def charge (d : Frame r) := d.plan.steps + 2 * (d.size - d.keep.card - 1)

theorem discarded_card (hr : 0 < r) (d : Frame r) :
    (discarded d).card = d.size - d.keep.card - 1 := by
  have h0 : origin r ∈ d.points \ d.keep :=
    mem_sdiff.mpr ⟨origin_mem r d.height,d.origin_out hr⟩
  rw [discarded,card_erase_of_mem h0,card_sdiff_of_subset d.keep_sub,d.points_card]

theorem grid_count (hr : 0 < r) (d : Frame r) (u : α → Tuple r) (L : ℕ → Finset α) :
    (gridTests d u L).card ≤ charge d := by
  unfold gridTests charge
  apply (card_union_le _ _).trans
  apply Nat.add_le_add
  · exact card_image_le.trans ((List.toFinset_card_le d.tests).trans_eq d.num_tests)
  · apply card_image_le.trans
    rw [card_product,discarded_card hr,show ({1,-1} : Finset ℚ).card = 2 by decide,
      Nat.mul_comm]

theorem count_le (hr : 0 < r) (gs : List (Frame r)) (U : Frame r → α → Tuple r)
    (L : ℕ → Finset α) : (tests gs U L).card ≤ (gs.map charge).sum := by
  induction gs with
  | nil => simp [tests]
  | cons d tail ih =>
    rw [tests,List.map_cons,List.sum_cons]
    exact (card_union_le _ _).trans (Nat.add_le_add (grid_count hr d _ _) ih)

theorem charge_eq (d : Frame r) (efficient : d.Efficient) :
    charge d = ColorPadding.tests r d.height := by
  have ht : ColorPadding.tailLength r d.height = d.tail := by
    rw [ColorPadding.tailLength,← efficient.1]
    unfold Frame.height
    omega
  have hk : d.keep.card = ColorPadding.kept r d.height := by
    rw [Frame.keep,List.toFinset_card_of_nodup d.plan.words_nodup,d.plan.words_length]
    simp only [ColorPadding.kept,← efficient.1,ht]
  have hs : d.plan.steps = ColorPadding.steps r d.height := by
    simp only [ColorPadding.steps,ColorPadding.kept,ColorPadding.groups,← efficient.1,ht]
    exact Nat.eq_sub_of_add_eq d.plan.steps_exact
  rw [charge,ColorPadding.tests,ColorPadding.discarded,hs,hk,d.size_eq]

theorem count_padding (hr : 0 < r) (efficient : ∀ d ∈ gs, d.Efficient)
    (U : Frame r → α → Tuple r) (L : ℕ → Finset α) :
    (tests gs U L).card ≤ ColorPadding.testCount r (gs.map Frame.height) := by
  apply (count_le hr gs U L).trans_eq
  rw [ColorPadding.testCount,List.map_map]
  exact congrArg List.sum (List.map_congr_left fun d hd => charge_eq d (efficient d hd))


/-! ## Validity on the source and transport to an arbitrary reading -/

variable {hr : 0 < r} {A : ℤ} {k : ℕ} {K : Finset α} {F : Finset (Finset α)}

/-- Every rejected name is an axis fiber from the list of frames.
The only thresholds used are the supplied dyadic levels. -/
theorem source (tab : Table hr gs A k univ U)
    (levels : ∀ j ≤ r, 2^j * (L j).card = (univ : Finset α).card)
    (ht : (K,F) ∈ tests gs U L) :
    K.card ≤ (allowed univ id F).card ∧
    K ∈ (range (r+1)).image L ∧
    (∀ P ∈ F, ∃ d ∈ gs, ∃ (i : Fin r) (z : Mask),
      z ⊆ range d.height ∧ P = univ.filter fun x => U d x i = z) := by
  obtain ⟨d,hd,h⟩ := mem_tests.mp ht
  have witness : ∃ p : Pattern r, p.entry d (U d) L = (K,F) ∧
      (univ : Finset α).card ≤ 2^p.axes.card * (p.hits univ (U d)).card := by
    rcases mem_grid.mp h with ⟨X,Y,hin,eq⟩ | ⟨X,hX,σ,sign,eq⟩
    · refine ⟨_,eq,?_⟩
      rw [Pattern.width_step,Pattern.hit_step]
      exact tab.interior.1 _ (in_batch.mpr ⟨d,hd,X,Y,hin,rfl⟩)
    · obtain ⟨hx,hk,hn⟩ := mem_discarded.mp hX
      refine ⟨_,eq,?_⟩
      rw [Pattern.hit_pair hn]
      exact tab.omitted d hd X hx hk hn σ sign
  obtain ⟨p,eq,lo⟩ := witness
  unfold Pattern.entry at eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  refine ⟨p.source (tab.cells d hd) levels lo,
    mem_image.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le p.width),rfl⟩,?_⟩
  intro P hP
  obtain ⟨i,_,z,hz,_,e⟩ := p.mem_banned.mp hP
  exact ⟨d,hd,i,z,hz,e⟩

/-- Ready to use in the test field of a larger good book. -/
theorem good {D : Book α} (tab : Table hr gs A k univ U)
    (levels : ∀ j ≤ r, 2^j * (L j).card = (univ : Finset α).card)
    (threshold : ∀ j ≤ r, L j ∈ D.names)
    (part : ∀ d ∈ gs, ∀ (i : Fin r) (z : Mask), z ⊆ range d.height →
      (univ.filter fun x => U d x i = z) ∈ D.names)
    (ht : (K,F) ∈ tests gs U L) :
    K ∈ D.names ∧ F ⊆ D.names ∧ K.card ≤ (allowed univ id F).card := by
  obtain ⟨lo,hK,hF⟩ := source tab levels ht
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hK
  refine ⟨threshold j (Nat.le_of_lt_succ (mem_range.mp hj)),?_,lo⟩
  intro P hP
  obtain ⟨d,hd,i,z,hz,rfl⟩ := hF P hP
  exact part d hd i z hz

/-- The book may also contain other tests. Sharing tests never
weakens the conclusion for a frame or occurrence in the batch. -/
theorem transfer {D : Book α} {B : Finset ℕ} {f : Finset α → Finset ℕ}
    {V : Frame r → ℕ → Tuple r}
    (incl : tests gs U L ⊆ D.tests) (e : Reads D B f)
    (levels : ∀ j ≤ r, 2^j * (f (L j)).card = B.card)
    (decode : ∀ d ∈ gs, Match d (U d) D B f (V d)) :
    (∀ d ∈ gs, DiscardTests d B (V d)) ∧
    (∀ W ∈ batch gs B V, B.card ≤ 2^r * W.card) := by
  constructor
  · intro d hd X hx hk hn σ sign
    have h := (Pattern.ordinaryPair X σ).read e (decode d hd) levels
      (incl (mem_tests.mpr ⟨d,hd,mem_grid.mpr
        (.inr ⟨X,mem_discarded.mpr ⟨hx,hk,hn⟩,σ,sign,rfl⟩)⟩))
    rw [Pattern.hit_pair hn] at h
    exact h
  · intro W hW
    obtain ⟨d,hd,X,Y,hin,rfl⟩ := in_batch.mp hW
    have h := (Pattern.interior X Y).read e (decode d hd) levels
      (incl (mem_tests.mpr ⟨d,hd,mem_grid.mpr (.inl ⟨X,Y,hin,rfl⟩)⟩))
    rwa [Pattern.width_step,Pattern.hit_step] at h

/-! ## Installing the dictionary in a certified book -/

/-- The empty reading extracts the names guaranteed by a certificate
before proving goodness. Empty palettes are used only in this step. -/
theorem emptyReading (D : Book α) : Reads D (∅ : Finset ℕ) (fun _ => ∅) where
  zero := rfl
  full := rfl
  sub := by simp
  incl := by simp
  disj := by simp
  size := by simp
  split := by simp
  test := by simp

/-- A certificate supplies names and splits at cost at most n.
For the root add at most two names and one split. The cost of all
tests is bounded separately by count_le or count_padding. The original
certificate conclusion remains available in every reading of D. -/
theorem assemble {n : ℕ} {P : Goal α} (tab : Table hr gs A k univ U)
    (levels : ∀ j ≤ r, 2^j * (L j).card = (univ : Finset α).card)
    (cert : Cert n P)
    (controls : ∀ D : Book α, D.tests = tests gs U L → P D ∅ (fun _ => ∅) →
      (∀ j ≤ r, L j ∈ D.names) ∧
      ∃ V : Frame r → ℕ → Tuple r, ∀ d ∈ gs, Match d (U d) D ∅ (fun _ => ∅) (V d)) :
    ∃ D : Book α, D.Good ∧ D.tests = tests gs U L ∧
      4 * D.names.card + D.splits.card ≤ n + 9 ∧
      ∀ B f, Reads D B f → P D B f := by
  obtain ⟨N,S,cost,pairs,read⟩ := cert
  let D : Book α :=
    ⟨insert univ (insert ∅ N),insert (univ,∅) S,tests gs U L⟩
  have names : N ⊆ D.names := fun _ h => mem_insert_of_mem (mem_insert_of_mem h)
  have splits : S ⊆ D.splits := fun _ h => mem_insert_of_mem h
  have useCert : ∀ B f, Reads D B f → P D B f :=
    fun B f e => read D B f e names splits
  obtain ⟨threshold,V,axes⟩ := controls D rfl (useCert _ _ (emptyReading D))
  refine ⟨D,⟨mem_insert_self _ _,?_,?_⟩,rfl,?_,useCert⟩
  · intro X Y h
    rcases mem_insert.mp h with he | hp
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      simp [D]
    · obtain ⟨x,y,z,w⟩ := pairs _ _ hp
      exact ⟨names x,names y,names z,w⟩
  · intro K F h
    exact good tab levels threshold (fun d hd i z hz => ((axes d hd).part i z hz).1) h
  · have h₀ := card_insert_le (∅ : Finset α) N
    have h₁ := card_insert_le (univ : Finset α) (insert ∅ N)
    have h₂ := card_insert_le (univ,∅) S
    dsimp [D]
    omega

end Theory.ColorTests
end
