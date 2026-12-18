module
public import Theory.ColorControls
public import Theory.ColorInverse
public import Theory.ColorPadding

/-!
# The stability layout of a connected list of frames

The grid type consists of the actual frames in the list. Slots carry the
frame as well as its retained tuple. This distinguishes different grids of
equal height and restricts discarded-mask obligations to actual grids.

The public interface is in Theory.ColorLayout.
* build conn hr gives n, M : Indexed.Layout (Grid gs) r n and Identifies M.
* For h : Identifies M, h.count, h.fit and h.minimal identify the counter.
  h.score B U x identifies every per-color score with the list calculation.
* h.a is the concatenated solution. h.solution conn and h.parameters conn
  relate the endpoints, residuals, sign and period to the table parameters.
-/

@[expose] public section
noncomputable section
namespace Theory.ColorLayout

open Finset Theory.ColorOrder Theory.ColorPerturb Theory.ColorFamilies
  Theory.ColorInverse Theory.ColorControls Theory.ColorControls.Indexed
  Theory.ColorStability

variable {r n : ℕ} {gs : List (Frame r)} {A : ℤ}

/-- Only the frames in the given list are used as grid names. -/
abbrev Grid (gs : List (Frame r)) := {d : Frame r // d ∈ gs}

def slots (gs : List (Frame r)) :=
  gs.flatMap fun d => d.plan.words.map fun Z => (d,Z)

/-- Exact indexing including the endpoints, test pairs and joins. -/
structure Identifies (M : Layout (Grid gs) r n) : Prop where
  nodup : gs.Nodup
  order : ∀ j ≤ n, (slots gs)[j]? = some ((M.g j).val,M.Z j)
  length : (slots gs).length = n+1
  size : n+1 ≤ ColorPadding.mass r (gs.map Frame.height)
  ambient : ∀ d i, M.ambient d i = range d.val.height
  retained : ∀ d Z, M.Retained d Z ↔ Z ∈ d.val.keep
  first : gs.head? = some (M.g 0).val ∧ M.Z 0 = (M.g 0).val.first
  last : gs.getLast? = some (M.g n).val ∧ M.Z n = (M.g n).val.last
  test : ∀ i ∈ M.T, (M.Z i,M.Z (i+1)) ∈ (M.g i).val.tests
  complete : ∀ d ∈ gs, ∀ X Y, (X,Y) ∈ d.tests →
    ∃ i ∈ M.T, (M.g i).val = d ∧ M.Z i = X ∧ M.Z (i+1) = Y
  gap : ∀ i < n, i ∉ M.T →
    ((M.g (i+1)) = M.g i ∧ Step (M.g i).val.plan.words (M.Z i) (M.Z (i+1)) ∧
      ¬ (M.g i).val.plan.Inside (M.Z i) (M.Z (i+1))) ∨
    (Step gs (M.g i).val (M.g (i+1)).val ∧ M.Z i = (M.g i).val.last ∧
      M.Z (i+1) = (M.g (i+1)).val.first)

/-! ## The concatenated list -/

variable {d e : Frame r} {X Y Z : Tuple r}

private theorem tagged_nodup {ι : Type} (f : Frame r → List ι)
    (hd : gs.Nodup) (h : ∀ d, (f d).Nodup) :
    (gs.flatMap fun d => (f d).map fun z => (d,z)).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun d _ => (h d).map (fun _ _ eq => (Prod.mk.inj eq).2),?_⟩
  have p : gs.Pairwise (· ≠ ·) := hd
  apply p.imp
  intro a b ne
  apply List.disjoint_iff_ne.mpr
  intro u hu v hv eq
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hu
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hv
  exact ne (Prod.mk.inj eq).1

theorem slots_nodup (hd : gs.Nodup) : (slots gs).Nodup :=
  tagged_nodup (fun d => d.plan.words) hd (fun d => d.plan.words_nodup)

theorem mem_slots : (d,Z) ∈ slots gs ↔ d ∈ gs ∧ Z ∈ d.keep := by
  simp [slots,Frame.keep]

private theorem block_ne (d : Frame r) :
    (d.plan.words.map fun z => (d,z)) ≠ [] := by
  have h : d.plan.words ≠ [] := fun e => by have := d.head; simp [e] at this
  simpa using h

theorem slots_head (gs : List (Frame r)) :
    (slots gs).head? = gs.head?.map (fun d => (d,d.first)) := by
  cases gs with
  | nil => rfl
  | cons d t =>
    rw [slots,List.flatMap_cons,List.head?_append_of_ne_nil _ (block_ne d),
      List.head?_map,d.head]
    rfl

theorem slots_last (gs : List (Frame r)) :
    (slots gs).getLast? = gs.getLast?.map (fun d => (d,d.last)) := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton t d _ =>
    rw [slots,List.flatMap_append,List.flatMap_singleton,
      List.getLast?_append_of_ne_nil _ (block_ne d),List.getLast?_map,d.endPt,
      List.getLast?_append_of_ne_nil _ (by simp)]
    rfl

theorem slots_length (gs : List (Frame r)) :
    (slots gs).length ≤ ColorPadding.mass r (gs.map Frame.height) := by
  have h (d : Frame r) : d.plan.words.length ≤ volume r d.height := by
    rw [← List.toFinset_card_of_nodup d.plan.words_nodup,← d.size_eq,← d.points_card]
    exact card_le_card d.keep_sub
  induction gs with
  | nil => simp [slots,ColorPadding.mass]
  | cons d t ih =>
    simp only [slots,List.flatMap_cons,List.length_append,List.length_map,
      ColorPadding.mass,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h d) ih

theorem slots_inside (hd : d ∈ gs) (hin : d.plan.Inside X Y) :
    Step (slots gs) (d,X) (d,Y) := by
  obtain ⟨a,b,eq⟩ := List.mem_iff_append.mp hd
  rw [slots,eq,List.flatMap_append,List.flatMap_cons]
  exact Step.append.mpr (.inr (.inl (Step.append.mpr (.inl (Step.map.mpr
    ⟨X,Y,d.plan.inside_step hin,rfl,rfl⟩)))))

theorem slots_step (hs : Step (slots gs) (d,X) (e,Y)) :
    (e = d ∧ Step d.plan.words X Y) ∨
    (Step gs d e ∧ X = d.last ∧ Y = e.first) := by
  induction gs with
  | nil => exact (Step.nil hs).elim
  | cons a t ih =>
    rw [slots,List.flatMap_cons,Step.append] at hs
    rcases hs with hs | hs | ⟨ha,ht⟩
    · obtain ⟨x,y,hx,h1,h2⟩ := Step.map.mp hs
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h1
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h2
      exact .inl ⟨rfl,hx⟩
    · rcases ih hs with h | ⟨st,left,right⟩
      · exact .inl h
      · exact .inr ⟨Step.cons.mpr (.inl st),left,right⟩
    · rw [List.getLast?_map,a.endPt,Option.map_some,Option.some.injEq] at ha
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj ha
      change (slots t).head? = _ at ht
      rw [slots_head] at ht
      obtain ⟨b,hb,hby⟩ := Option.map_eq_some_iff.mp ht
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hby
      exact .inr ⟨Step.cons.mpr (.inr ⟨rfl,hb⟩),rfl,rfl⟩


/-- A later slot cannot be a retained nondistinguished term from an
interior row of the same frame. Tags handle all frame changes. -/
private theorem ordered (hd : gs.Nodup) :
    (slots gs).Pairwise (fun x z => x.1 = z.1 → z.2 ∈ x.1.keep →
      ∀ y, x.1.plan.Inside x.2 y → z.2 ∉ remainder x.2 y) := by
  rw [slots,List.pairwise_flatMap]
  constructor
  · intro d _
    rw [List.pairwise_map]
    apply d.plan.words_sorted.imp
    intro X Z rel _ hz Y hin hr
    obtain ⟨g,step⟩ := hin
    obtain ⟨ny,hx⟩ := mem_erase.mp hr
    obtain ⟨nx,here⟩ := mem_erase.mp hx
    rcases (d.plan.group g).triangular step Z here nx ny with miss | ⟨k,list,early⟩
    · exact miss ((d.plan.words_mem _).mp (List.mem_toFinset.mp hz))
    · exact rel g k (((d.plan.group g).mem _).mp step.left) list early
  · have p : gs.Pairwise (· ≠ ·) := hd
    apply p.imp
    intro a b ne X hx Z hz
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hz
    exact fun eq => (ne eq).elim

private theorem step_iff_index {ι : Type} {s : List ι} {x y : ι} :
    Step s x y ↔ ∃ i : ℕ, s[i]? = some x ∧ s[i+1]? = some y := by
  induction s with
  | nil => simp
  | cons a t ih =>
    rw [Step.cons,ih]
    constructor
    · rintro (⟨i,hx,hy⟩ | ⟨rfl,hy⟩)
      · exact ⟨i+1,by simpa using hx,by simpa using hy⟩
      · exact ⟨0,rfl,by simpa [List.head?_eq_getElem?] using hy⟩
    · rintro ⟨_|i,hx,hy⟩
      · exact .inr ⟨Option.some.inj hx,by simpa [List.head?_eq_getElem?] using hy⟩
      · exact .inl ⟨i,by simpa using hx,by simpa using hy⟩

private theorem enumerate (hne : gs ≠ []) :
    ∃ (n : ℕ) (g : ℕ → Grid gs) (Z : ℕ → Tuple r), (slots gs).length = n+1 ∧
      ∀ j ≤ n, (slots gs)[j]? = some ((g j).val,Z j) := by
  obtain ⟨d,hd⟩ := List.exists_mem_of_ne_nil _ hne
  have pos := List.length_pos_of_mem (mem_slots.mpr ⟨hd,d.first_mem⟩)
  let n := (slots gs).length - 1
  have len : (slots gs).length = n+1 := by unfold n; omega
  have one (j : ℕ) : ∃ p : Grid gs × Tuple r, j ≤ n →
      (slots gs)[j]? = some (p.1.val,p.2) := by
    by_cases hj : j ≤ n
    · have e := List.getElem?_eq_getElem (show j < (slots gs).length by omega)
      generalize (slots gs)[j]'(by omega) = z at e
      obtain ⟨d',Z⟩ := z
      exact ⟨(⟨d',(mem_slots.mp (List.mem_of_getElem? e)).1⟩,Z),fun _ => e⟩
    · exact ⟨(⟨d,hd⟩,d.first),fun h => (hj h).elim⟩
  choose p hp using one
  exact ⟨n,fun j => (p j).1,fun j => (p j).2,len,hp⟩


/-- Construct the actual layout from a connected list. Nonvanishing of
the final coefficient is a consequence of this construction. -/
theorem build (conn : Connected r gs 1 A) (hr : 2 ≤ r) :
    ∃ (n : ℕ) (M : Layout (Grid gs) r n), Identifies M := by
  classical
  obtain ⟨n,g,Z,len,atSlot⟩ := enumerate conn.nonempty
  have pos : 0 < r := by omega
  have hd := conn.distinct pos (by decide)
  have active (j : ℕ) (hj : j ≤ n) : Z j ∈ (g j).val.keep :=
    (mem_slots.mp (List.mem_of_getElem? (atSlot j hj))).2
  have unique (i : ℕ) (hi : i ≤ n) (j : ℕ) (hj : j ≤ n)
      (eq : g i = g j) (e : Z i = Z j) : i = j := by
    obtain ⟨a,h1⟩ := List.getElem?_eq_some_iff.mp (atSlot i hi)
    obtain ⟨b,h2⟩ := List.getElem?_eq_some_iff.mp (atSlot j hj)
    rw [eq,e] at h1
    have inj := List.nodup_iff_injective_getElem.mp (slots_nodup hd)
    exact congrArg Fin.val (inj (a₁ := ⟨i,a⟩) (a₂ := ⟨j,b⟩) (h1.trans h2.symm))
  have inverse (j : ℕ) (d : Frame r) (X : Tuple r) (e : (slots gs)[j]? = some (d,X)) :
      j ≤ n ∧ (g j).val = d ∧ Z j = X := by
    have hj : j ≤ n := by
      have k := (List.getElem?_eq_some_iff.mp e).choose
      omega
    exact ⟨hj,Prod.mk.inj (Option.some.inj ((atSlot j hj).symm.trans e))⟩
  let T := (range n).filter fun i =>
    g (i+1) = g i ∧ (g i).val.plan.Inside (Z i) (Z (i+1))
  have step (i : ℕ) (hi : i ∈ T) : i < n ∧ g (i+1) = g i ∧
      (g i).val.plan.Inside (Z i) (Z (i+1)) :=
    ⟨mem_range.mp (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
  have earlier (i : ℕ) (hi : i ∈ T) (j : ℕ) (hj : j ≤ n) (same : g j = g i)
      (here : Z j ∈ grid (Z i) (Z (i+1))) : j ≤ i+1 := by
    obtain ⟨lt,hg,inside⟩ := step i hi
    by_contra! future
    have nx : Z j ≠ Z i := fun e => (show j ≠ i by omega) (unique j hj i lt.le same e)
    have ny : Z j ≠ Z (i+1) := fun e =>
      future.ne' (unique j hj (i+1) lt (same.trans hg.symm) e)
    obtain ⟨a,h1⟩ := List.getElem?_eq_some_iff.mp (atSlot i lt.le)
    obtain ⟨b,h2⟩ := List.getElem?_eq_some_iff.mp (atSlot j hj)
    have rel := List.pairwise_iff_getElem.mp (ordered hd) i j a b (by omega)
    rw [h1,h2] at rel
    exact rel (congrArg Subtype.val same.symm) (same ▸ active j hj) _ inside
      (mem_erase.mpr ⟨ny,mem_erase.mpr ⟨nx,here⟩⟩)
  let M : Layout (Grid gs) r n := {
    g := g
    Z := Z
    ambient := fun d _ => range d.val.height
    T := T
    axes := hr
    rows := filter_subset _ _
    distinct := unique
    full := fun j hj => (g j).val.full pos (active j hj)
    inside := fun j hj => (g j).val.on_cube.mp ((g j).val.keep_sub (active j hj))
    same := fun i hi => (step i hi).2.1
    privateBits := fun i hi => (g i).val.plan.inside_boxes (step i hi).2.2
    cutoff := by
      intro i hi
      obtain ⟨k,hk⟩ := (step i hi).2.2
      exact ((g i).val.plan.group k).large hk (g i).val.large
    earlier := earlier }
  refine ⟨n,M,hd,atSlot,len,len ▸ slots_length gs,fun _ _ => rfl,?_,?_,?_,?_,?_,?_⟩
  · intro d X
    constructor
    · rintro ⟨j,hj,rfl,rfl⟩
      exact active j hj
    · intro hx
      obtain ⟨j,e⟩ := List.mem_iff_getElem?.mp (mem_slots.mpr ⟨d.property,hx⟩)
      obtain ⟨hj,eq,v⟩ := inverse j _ _ e
      exact ⟨j,hj,Subtype.ext eq,v⟩
  · have h := atSlot 0 (Nat.zero_le _)
    rw [← List.head?_eq_getElem?,slots_head] at h
    obtain ⟨d,hd,eq⟩ := Option.map_eq_some_iff.mp h
    have he := Prod.mk.inj eq
    rw [he.1] at hd
    exact ⟨hd,he.2.symm.trans (congrArg Frame.first he.1)⟩
  · have h : (slots gs).getLast? = some ((g n).val,Z n) := by
      rw [List.getLast?_eq_getElem?,len,Nat.add_sub_cancel]
      exact atSlot n le_rfl
    rw [slots_last] at h
    obtain ⟨d,hd,eq⟩ := Option.map_eq_some_iff.mp h
    have he := Prod.mk.inj eq
    rw [he.1] at hd
    exact ⟨hd,he.2.symm.trans (congrArg Frame.last he.1)⟩
  · intro i hi
    exact (g i).val.in_tests.mpr (step i hi).2.2
  · intro d hd X Y p
    obtain ⟨i,ei,ej⟩ := step_iff_index.mp (slots_inside hd (d.in_tests.mp p))
    obtain ⟨_,gi,hx⟩ := inverse i _ _ ei
    obtain ⟨lt,gj,hy⟩ := inverse (i+1) _ _ ej
    refine ⟨i,mem_filter.mpr ⟨mem_range.mpr lt,Subtype.ext (gj.trans gi.symm),?_⟩,gi,hx,hy⟩
    rw [gi,hx,hy]
    exact d.in_tests.mp p
  · intro i hi miss
    have pair := step_iff_index.mpr ⟨i,atSlot i hi.le,atSlot (i+1) hi⟩
    rcases slots_step pair with ⟨hg,hw⟩ | cross
    · have same : g (i+1) = g i := Subtype.ext hg
      exact .inl ⟨same,hw,fun yes => miss (mem_filter.mpr ⟨mem_range.mpr hi,same,yes⟩)⟩
    · exact .inr cross


/-! ## Reindexing all the rectangle tests -/

/-- Tag tests before evaluating their rectangles. Different tests
can give the same subset of the palette and must then count twice. -/
def tagged (gs : List (Frame r)) :=
  gs.flatMap fun d => d.tests.map fun z => (d,z)

theorem mem_tagged : (d,X,Y) ∈ tagged gs ↔ d ∈ gs ∧ (X,Y) ∈ d.tests := by
  simp [tagged]

theorem tagged_nodup_of_frames (hd : gs.Nodup) : (tagged gs).Nodup := by
  refine tagged_nodup Frame.tests hd ?_
  intro d
  apply List.nodup_flatMap.mpr
  refine ⟨fun i _ => pairs_nodup (d.plan.group i).nodup,?_⟩
  apply (List.nodup_flatMap.mp d.plan.words_nodup).2.imp
  intro a b disj
  apply List.disjoint_iff_ne.mpr
  rintro ⟨X,Y⟩ h₁ _ h₂ rfl
  exact List.disjoint_iff_ne.mp disj X (mem_pairs.mp h₁).left X (mem_pairs.mp h₂).left rfl

theorem tagged_length (gs : List (Frame r)) : (tagged gs).length = ColorInverse.count gs := by
  simp only [tagged,List.length_flatMap,List.length_map,Frame.num_tests,ColorInverse.count]

namespace Identifies

variable {M : Layout (Grid gs) r n} (h : Identifies M)

include h

theorem retained_iff (d : Frame r) (X : Tuple r) :
    (∃ i ≤ n, (M.g i).val = d ∧ M.Z i = X) ↔ d ∈ gs ∧ X ∈ d.keep := by
  constructor
  · rintro ⟨i,hi,rfl,rfl⟩
    exact mem_slots.mp (List.mem_of_getElem? (h.order i hi))
  · rintro ⟨hd,hx⟩
    obtain ⟨i,hi,eq,hz⟩ := (h.retained ⟨d,hd⟩ X).mpr hx
    exact ⟨i,hi,congrArg Subtype.val eq,hz⟩

theorem fits (d : Grid gs) (X : Tuple r) : M.Fits d X ↔ X ∈ d.val.points := by
  simp only [Layout.Fits,h.ambient,d.val.on_cube]

theorem test_iff (d : Frame r) (X Y : Tuple r) :
    (∃ i ∈ M.T, (M.g i).val = d ∧ M.Z i = X ∧ M.Z (i+1) = Y) ↔
      d ∈ gs ∧ (X,Y) ∈ d.tests := by
  constructor
  · rintro ⟨i,hi,rfl,rfl,rfl⟩
    exact ⟨(M.g i).property,h.test i hi⟩
  · rintro ⟨hd,hxy⟩
    exact h.complete d hd X Y hxy

omit h in
private theorem rows_inj (M : Layout (Grid gs) r n) :
    Set.InjOn (fun i => ((M.g i).val,M.Z i,M.Z (i+1))) (↑M.T) := by
  intro i hi j hj eq
  obtain ⟨hg,hw⟩ := Prod.mk.inj eq
  exact M.distinct i (mem_range.mp (M.rows hi)).le j (mem_range.mp (M.rows hj)).le
    (Subtype.ext hg) (Prod.mk.inj hw).1

open scoped Classical in
theorem rows_image :
    M.T.image (fun i => ((M.g i).val,M.Z i,M.Z (i+1))) = (tagged gs).toFinset := by
  ext ⟨d,X,Y⟩
  simp only [mem_image,List.mem_toFinset,Prod.mk.injEq,mem_tagged,h.test_iff]

theorem count : M.T.card = ColorInverse.count gs := by
  classical
  rw [← card_image_of_injOn (rows_inj M),h.rows_image,
    List.toFinset_card_of_nodup (tagged_nodup_of_frames h.nodup),tagged_length]

theorem fit : M.T.card < 2^bits gs := by rw [h.count]; exact space gs

theorem minimal (k : ℕ) (hk : k < bits gs) : 2^k ≤ M.T.card := by
  rw [h.count]
  exact Nat.le_of_lt_succ ((Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp hk)

theorem sum_rows {S : Type} [AddCommMonoid S] (f : Frame r × Tuple r × Tuple r → S) :
    (∑ i ∈ M.T, f ((M.g i).val,M.Z i,M.Z (i+1))) = ((tagged gs).map f).sum := by
  classical
  rw [← List.sum_toFinset f (tagged_nodup_of_frames h.nodup),← h.rows_image,
    sum_image (rows_inj M)]

variable {α : Type} [DecidableEq α]

/-- For arbitrary labels, including an arbitrary convention on the
exceptional colors, the score is exactly the score used in the table. -/
theorem score (B : Finset α) (U : Frame r → α → Tuple r) (x : α) :
    Controls.score M.T
      (fun i => rectangle B (U (M.g i).val) (M.Z i) (M.Z (i+1))) x =
    ColorInverse.score (batch gs B U) x := by
  have s := h.sum_rows (fun p => if x ∈ rectangle B (U p.1) p.2.1 p.2.2 then 1 else (0:ℕ))
  rw [sum_boole] at s
  simpa only [Nat.cast_id,Controls.score,ColorInverse.score,tagged,batch,List.map_flatMap,
    List.map_map,Function.comp_def] using s

theorem score_events {V : Type} {χ : Coloring V α ℚ} (b : Triangle χ)
    (U : Frame r → α → Tuple r) (x : α) :
    Controls.score M.T (M.events b (fun d => U d.val)) x =
      ColorInverse.score (batch gs b.B U) x :=
  h.score b.B U x

omit [DecidableEq α] in
theorem batch_iff (B : Finset α) (U : Frame r → α → Tuple r) (W : Finset α) :
    W ∈ batch gs B U ↔ ∃ i ∈ M.T,
      rectangle B (U (M.g i).val) (M.Z i) (M.Z (i+1)) = W := by
  rw [in_batch]
  constructor
  · rintro ⟨d,hd,X,Y,inside,rfl⟩
    obtain ⟨i,hi,hg,hx,hy⟩ := h.complete d hd X Y (d.in_tests.mpr inside)
    exact ⟨i,hi,by rw [hg,hx,hy]⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨_,(M.g i).property,_,_,(M.g i).val.in_tests.mp (h.test i hi),rfl⟩

/-- At a single color, matching labels suffice even if other colors
have been decoded differently. -/
theorem score_at {V : Type} {χ : Coloring V α ℚ} (b : Triangle χ)
    {U : Frame r → α → Tuple r} {W : Grid gs → α → Tuple r} {x : α}
    (same : ∀ d : Grid gs, W d x = U d.val x) :
    Controls.score M.T (M.events b W) x = ColorInverse.score (batch gs b.B U) x := by
  rw [← h.score_events b U x,Controls.score,Controls.score]
  apply congrArg Finset.card
  ext i
  simp only [mem_filter,Layout.events,rectangle,same]

theorem bit_at {V : Type} {χ : Coloring V α ℚ} (b : Triangle χ)
    {U : Frame r → α → Tuple r} {W : Grid gs → α → Tuple r} {x : α}
    (same : ∀ d : Grid gs, W d x = U d.val x) (j : ℕ) :
    x ∈ Controls.scoreBits b M.T (M.events b W) j ↔
      x ∈ ColorInverse.signal b.B (batch gs b.B U) j := by
  rw [Controls.scoreBits,ColorInverse.signal,mem_filter,mem_filter,h.score_at b same]

theorem score_bits {V : Type} {χ : Coloring V α ℚ} (b : Triangle χ)
    (U : Frame r → α → Tuple r) (j : ℕ) :
    Controls.scoreBits b M.T (M.events b (fun d => U d.val)) j =
      ColorInverse.signal b.B (batch gs b.B U) j := by
  ext x
  exact h.bit_at b (fun _ => rfl) j

/-! ## The concatenated solution -/

/-- The given solution on each frame already includes its initial
scaling from the previous join. -/
def a (_ : Identifies M) (j : ℕ) := (M.g j).val.a (M.Z j)

theorem one (conn : Connected r gs 1 A) : h.a 0 = 1 := by
  rw [a,h.first.2,Frame.initialValue,conn.begins h.first.1,Int.cast_one]

theorem final (conn : Connected r gs 1 A) : h.a n = A := by
  rw [a,h.last.2,Frame.finalValue,conn.ends h.last.1]

theorem integral (j : ℕ) : ∃ z : ℤ, h.a j = z :=
  (M.g j).val.integral M.positive _

theorem sign (conn : Connected r gs 1 A) : (A.sign : ℚ) * |h.a n| = h.a n := by
  rw [h.final conn,← cast_abs,sign_times_abs]

theorem period (conn : Connected r gs 1 A) :
    (q gs A : ℚ) = 4 * |h.a n| * 2^(r + depth gs) := by
  rw [h.final conn,conn.depth_eq M.positive,q,ColorInverse.period,Nat.cast_mul,
    Nat.cast_mul,Nat.cast_pow,cast_abs]
  norm_num

variable [DecidableEq (Grid gs)]

/-- Interior rows of the indexed matrix and the table only differ
by zero terms. On the grid outside the prefix every coefficient is
discarded. In the prefix outside the grid the row vanishes. -/
theorem interior {i : ℕ} (hi : i ∈ M.T) :
    residual M.matrix h.a i = 0 := by
  let f (Z : Tuple r) := row (M.Z i) (M.Z (i+1)) Z * (M.g i).val.a Z
  have inside := (M.g i).val.in_tests.mp (h.test i hi)
  have all : (∑ Z ∈ grid (M.Z i) (M.Z (i+1)), f Z) = 0 :=
    ((M.g i).val.rows.next ((M.g i).val.plan.inside_step inside)).1 inside
  have miss (Z) (hz : Z ∈ grid (M.Z i) (M.Z (i+1))) (out : Z ∉ M.keep i) : f Z = 0 := by
    have drop : Z ∉ (M.g i).val.keep := by
      intro hz'
      exact M.missing hi (mem_sdiff.mpr ⟨hz,out⟩) ((h.retained _ _).mpr hz')
    unfold f
    rw [(M.g i).val.zero_out drop,mul_zero]
  have prune (Z) (hz : Z ∈ (M.prefixSlots i).image M.Z) (out : Z ∉ M.keep i) : f Z = 0 := by
    unfold f
    rw [row_zero (fun yes => out (mem_inter.mpr ⟨hz,yes⟩)),zero_mul]
  rw [← sum_subset (show M.keep i ⊆ grid (M.Z i) (M.Z (i+1)) from inter_subset_right) miss,
    sum_subset (show M.keep i ⊆ (M.prefixSlots i).image M.Z from inter_subset_left) prune,
    sum_image (M.prefix_injective hi)] at all
  refine Eq.trans ?_ all
  simp only [residual,Layout.matrix,hi,ite_true,ite_mul,zero_mul]
  rw [← sum_filter]
  apply sum_congr rfl
  intro j hj
  rw [a,(mem_filter.mp hj).2]

theorem boundary (conn : Connected r gs 1 A) {i : ℕ} (hi : i < n) (miss : i ∉ M.T) :
    residual M.matrix h.a i = 0 := by
  rw [M.join miss,sub_eq_zero,a,a]
  rcases h.gap i hi miss with ⟨hg,st,no⟩ | ⟨cross,old,new⟩
  · rw [hg]
    exact ((M.g i).val.rows.next st).2 no
  · rw [old,new,Frame.initialValue,Frame.finalValue,conn.link cross,Int.cast_mul,Int.cast_ofNat]

theorem rows (conn : Connected r gs 1 A) (i : ℕ) (hi : i < n) :
    residual M.matrix h.a i = 0 := by
  by_cases yes : i ∈ M.T
  · exact h.interior yes
  · exact h.boundary conn hi yes

theorem solution (conn : Connected r gs 1 A) :
    h.a 0 = 1 ∧ h.a n = A ∧ ∀ i < n, residual M.matrix h.a i = 0 :=
  ⟨h.one conn,h.final conn,h.rows conn⟩

theorem growth (conn : Connected r gs 1 A) : (2:ℚ)^n ≤ |(A:ℚ)| := by
  rw [← h.final conn]
  exact M.final_size (h.one conn) (h.rows conn)

theorem nonzero (conn : Connected r gs 1 A) : A ≠ 0 := by
  intro zero
  exact M.nonzero (h.one conn) (h.rows conn) (by rw [h.final conn,zero,Int.cast_zero])

/-- The four hypotheses about the reference solution in Wiring.price
and Wiring.multiplicity, with the table's sign, depth and period. -/
theorem parameters (conn : Connected r gs 1 A) :
    h.a 0 = 1 ∧ (∀ i < n, residual M.matrix h.a i = 0) ∧
    (A.sign : ℚ) * |h.a n| = h.a n ∧
    (q gs A : ℚ) = 4 * |h.a n| * 2^(r + depth gs) :=
  ⟨h.one conn,h.rows conn,h.sign conn,h.period conn⟩

/-- Any normalized solution used in the layout's abstract parameter
theorem gives these same coefficients, sign and period. -/
theorem agree (conn : Connected r gs 1 A) {b : ℕ → ℚ} {σ : ℚ} {t : ℕ}
    (init : b 0 = 1) (row : ∀ i < n, residual M.matrix b i = 0)
    (hs : σ * |b n| = b n) (ht : (t:ℚ) = 4 * |b n| * 2^(r + depth gs)) :
    (∀ j ≤ n, b j = h.a j) ∧ b n = A ∧ σ = A.sign ∧ t = q gs A := by
  have eq := M.unique (init.trans (h.one conn).symm) row (h.rows conn)
  have last := eq n le_rfl
  refine ⟨eq,last.trans (h.final conn),?_,?_⟩
  · apply mul_right_cancel₀ (abs_ne_zero.mpr (M.nonzero (h.one conn) (h.rows conn)))
    rw [h.sign conn,← last,hs]
  · apply Nat.cast_injective (R := ℚ)
    rw [ht,last,h.period conn]

end Identifies
end Theory.ColorLayout
end
