module
public import Theory.ColorData
public import Theory.ColorRepair
import Mathlib.Tactic.FinCases

/-!
# The graph of a finite dictionary of color sets

An undirected graph contains four vertices per distinct name, one vertex per
split, one vertex per test, and a reference triangle. Additional vertices
are leaves. The full name is enforced by joining the auxiliary vertex of
a full split to B. This lets the ordinary four-coloring put every signal
in its empty position, even if the full name occurs as a child.
-/
@[expose] public section
noncomputable section
namespace Theory.ColorGraph

open Finset GraphSignals GraphEdge ColorData

variable {α β : Type} [Fintype α] [DecidableEq α]

abbrev Controls (D : Book α) :=
  Fin 3 ⊕ (Fin 4 × ↥D.names) ⊕ ↥D.splits

abbrev Vertex (D : Book α) (p : ℕ) :=
  Controls D ⊕ ↥D.tests ⊕ Fin p

omit [Fintype α] [DecidableEq α] in
theorem order (D : Book α) (p : ℕ) :
    Fintype.card (Vertex D p) =
      3 + 4*D.names.card + D.splits.card + D.tests.card + p := by
  simp [Vertex,Controls,Fintype.card_sum,Fintype.card_prod,add_assoc]

/-- The cover is certified on the graph after insertion, and so also
covers the original graph. The readout is the actual intersection on
the two terminals, retaining its labels in the natural-number palette. -/
structure Built (D : Book α) (P : Finset α) {V : Type}
    (G : V → V → Prop) (u v : V) : Prop where
  symmetric : ∀ {x y}, G x y → G y x
  loopless : ∀ x, ¬ G x x
  connected : ∀ x y, Relation.ReflTransGen G x y
  triangle : ∃ a b c, G a b ∧ G b c ∧ G a c
  cover : ∃ S : Finset V, S.card ≤ 3 + 4*D.names.card + D.splits.card ∧
    ∀ x y, AddEdge G u v x y → x ∈ S ∨ y ∈ S
  ne : u ≠ v
  nonedge : ¬ G u v
  four : ∃ F, Colouring (AddEdge G u v) 4 1 F
  paint : ∃ F, Colouring G (3*Fintype.card α) (Fintype.card α) F ∧
    (F u ∩ F v).card = P.card
  read : ∀ {t F}, Colouring G (3*t) t F → ∃ f, Reads D (F u) f ∧ f P = F u ∩ F v

theorem Built.lower {D : Book α} {P : Finset α} {V : Type}
    {G : V → V → Prop} {u v : V} (H : Built D P G u v)
    {k t : ℕ} {F : V → Finset ℕ} (h : Colouring G k t F) : 3*t ≤ k := by
  obtain ⟨a,b,c,hab,hbc,hac⟩ := H.triangle
  have hsub : F a ∪ (F b ∪ F c) ⊆ range k :=
    union_subset (h.1 a) (union_subset (h.1 b) (h.1 c))
  have hh := card_le_card hsub
  rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨h.2.2 a b hab,h.2.2 a c hac⟩),
    card_union_of_disjoint (h.2.2 b c hbc),h.2.1,h.2.1,h.2.1,card_range] at hh
  omega

variable {D : Book α} {P : Finset α} {p t : ℕ}

def A : Vertex D p := .inl (.inl 0)
def B : Vertex D p := .inl (.inl 1)
def C : Vertex D p := .inl (.inl 2)

def X (i : ↥D.names) : Vertex D p := .inl (.inr (.inl (0,i)))
def W (i : ↥D.names) : Vertex D p := .inl (.inr (.inl (1,i)))
def R (i : ↥D.names) : Vertex D p := .inl (.inr (.inl (2,i)))
def Y (i : ↥D.names) : Vertex D p := .inl (.inr (.inl (3,i)))

def Z (s : ↥D.splits) : Vertex D p := .inl (.inr (.inr s))
def T (j : ↥D.tests) : Vertex D p := .inr (.inl j)
def leaf (k : Fin p) : Vertex D p := .inr (.inr k)

def child₁ (h : D.Good) (s : ↥D.splits) : ↥D.names :=
  ⟨s.val.1,(h.pair _ _ s.property).1⟩

def child₂ (h : D.Good) (s : ↥D.splits) : ↥D.names :=
  ⟨s.val.2,(h.pair _ _ s.property).2.1⟩

def parent (h : D.Good) (s : ↥D.splits) : ↥D.names :=
  ⟨s.val.1 ∪ s.val.2,(h.pair _ _ s.property).2.2.1⟩

def threshold (h : D.Good) (j : ↥D.tests) : ↥D.names :=
  ⟨j.val.1,(h.test _ _ j.property).1⟩

def forbid (h : D.Good) (j : ↥D.tests) (U : Finset α) (hU : U ∈ j.val.2) :
    ↥D.names := ⟨U,(h.test _ _ j.property).2.1 hU⟩

/-- R is the third signal vertex, denoted by X' in the paper. Every
oriented link starts at a control vertex. The actual graph is symmetric. -/
inductive Link (h : D.Good) (p : ℕ) : Vertex D p → Vertex D p → Prop where
  | ab : Link h p A B
  | bc : Link h p B C
  | ac : Link h p A C
  | xw (i) : Link h p (X i) (W i)
  | wr (i) : Link h p (W i) (R i)
  | xr (i) : Link h p (X i) (R i)
  | xa (i) : Link h p (X i) A
  | wb (i) : Link h p (W i) B
  | rc (i) : Link h p (R i) C
  | cy (i) : Link h p C (Y i)
  | ry (i) : Link h p (R i) (Y i)
  | incl (i j : ↥D.names) (sub : i.val ⊆ j.val) : Link h p (X i) (R j)
  | size (i j : ↥D.names) (le : i.val.card ≤ j.val.card) : Link h p (W i) (X j)
  | disj (i j : ↥D.names) (d : Disjoint i.val j.val) : Link h p (X i) (Y j)
  | xz (s) : Link h p (X (child₁ h s)) (Z s)
  | yz (s) : Link h p (Y (child₂ h s)) (Z s)
  | zx (s) : Link h p (Z s) (X (parent h s))
  | zb (s) (full : (parent h s).val = univ) : Link h p (Z s) B
  | atest (j) : Link h p A (T j)
  | wt (j) : Link h p (W (threshold h j)) (T j)
  | yt (j U hU) : Link h p (Y (forbid h j U hU)) (T j)
  | pad (k) : Link h p A (leaf k)

def graph (h : D.Good) (p : ℕ) (x y : Vertex D p) :=
  Link h p x y ∨ Link h p y x

omit [Fintype α] [DecidableEq α] in
private theorem forms (x : Vertex D p) :
    x = A ∨ x = B ∨ x = C ∨
    (∃ i, x = X i) ∨ (∃ i, x = W i) ∨ (∃ i, x = R i) ∨ (∃ i, x = Y i) ∨
    (∃ s, x = Z s) ∨ (∃ j, x = T j) ∨ (∃ k, x = leaf k) := by
  rcases x with ((i|⟨j,i⟩|s)|j|k)
  · fin_cases i <;> simp [A,B,C]
  · fin_cases j <;> simp [X,W,R,Y]
  · simp [Z]
  · simp [T]
  · simp [leaf]

private theorem connected (h : D.Good) (x y : Vertex D p) :
    Relation.ReflTransGen (graph h p) x y := by
  let H (z : Vertex D p) := Relation.ReflTransGen (graph h p) A z ∧
    Relation.ReflTransGen (graph h p) z A
  have join {u v} (hu : H u) (e : graph h p u v) : H v :=
    ⟨hu.1.tail e,hu.2.head e.symm⟩
  have ha : H A := ⟨.refl,.refl⟩
  have hb : H B := join ha (.inl .ab)
  have hc : H C := join ha (.inl .ac)
  have hub (z : Vertex D p) : H z := by
    rcases forms z with rfl|rfl|rfl|⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩|⟨s,rfl⟩|⟨j,rfl⟩|⟨k,rfl⟩
    · exact ha
    · exact hb
    · exact hc
    · exact join ha (.inr (.xa i))
    · exact join hb (.inr (.wb i))
    · exact join hc (.inr (.rc i))
    · exact join hc (.inl (.cy i))
    · exact join (join ha (.inr (.xa _))) (.inl (.xz s))
    · exact join ha (.inl (.atest j))
    · exact join ha (.inl (.pad k))
  exact (hub x).2.trans (hub y).1

private theorem cover (h : D.Good) (i : ↥D.names) (p : ℕ) :
    ∃ S : Finset (Vertex D p), S.card ≤ 3 + 4*D.names.card + D.splits.card ∧
      ∀ x y, AddEdge (graph h p) B (X i) x y → x ∈ S ∨ y ∈ S := by
  let e : Controls D ↪ Vertex D p := ⟨Sum.inl,Sum.inl_injective⟩
  let S := univ.map e
  have mem (z : Controls D) : Sum.inl z ∈ S := mem_map.mpr ⟨z,mem_univ _,rfl⟩
  have link {x y : Vertex D p} (a : Link h p x y) : x ∈ S := by
    cases a <;> exact mem _
  refine ⟨S,?_,?_⟩
  · simp [S,Controls,Fintype.card_sum,Fintype.card_prod,add_assoc]
  · rintro x y ((a|a)|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact .inl (link a)
    · exact .inr (link a)
    · exact .inl (mem _)
    · exact .inr (mem _)

def plain : Vertex D p → ℕ
  | .inl (.inl j) => j.val
  | .inl (.inr (.inl (j,_))) => if j = 0 then 2 else if j = 2 then 1 else 0
  | .inl (.inr (.inr _)) => 3
  | .inr (.inl _) => 3
  | .inr (.inr _) => 1

theorem plain_link {h : D.Good} {x y : Vertex D p} (e : Link h p x y) :
    plain x ≠ plain y := by
  cases e <;> simp [A,B,C,X,W,R,Y,Z,T,leaf,plain]

theorem four (h : D.Good) (i : ↥D.names) (p : ℕ) :
    Colouring (AddEdge (graph h p) B (X i)) 4 1 (fun x => {plain x}) := by
  refine ⟨?_,fun _ => card_singleton _,?_⟩
  · intro x
    apply singleton_subset_iff.mpr
    apply mem_range.mpr
    rcases x with ((j|⟨j,s⟩|s)|j|k)
    · exact Nat.lt_trans j.isLt (by decide)
    · simp [plain]; split_ifs <;> decide
    · exact show 3 < 4 by decide
    · exact show 3 < 4 by decide
    · exact show 1 < 4 by decide
  intro x y e
  have ne : plain x ≠ plain y := by
    rcases e with (a|a)|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact plain_link a
    · exact (plain_link a).symm
    · exact show (1:ℕ) ≠ 2 by decide
    · exact show (2:ℕ) ≠ 1 by decide
  simpa using ne

private theorem nonedge (h : D.Good) (i : ↥D.names) (p : ℕ) :
    ¬ graph h p B (X i) := by
  rintro (e|e) <;> cases e

/-! ### Renaming palettes and the exact capacity of one test -/

section Palettes

variable [DecidableEq β] {γ : Type} [DecidableEq γ]

theorem rename (e : β ↪ γ) {b : Finset β} {f : Finset α → Finset β}
    (h : Reads D b f) :
    Reads D (b.map e) (fun U => (f U).map e) := by
  refine ⟨by rw [h.zero,map_empty],by rw [h.full],?_,?_,?_,?_,?_,?_⟩
  · exact fun U hU => map_subset_map.mpr (h.sub U hU)
  · exact fun U hU V hV l => map_subset_map.mpr (h.incl U hU V hV l)
  · exact fun U hU V hV d => (disjoint_map e).mpr (h.disj U hU V hV d)
  · intro U hU V hV l
    rw [card_map,card_map]
    exact h.size U hU V hV l
  · intro U V hs
    rw [← h.split U V hs,map_union]
  · intro L F ht
    have ha : allowed (b.map e) (fun U => (f U).map e) F = (allowed b f F).map e := by
      unfold allowed
      rw [map_sdiff]
      simp only [map_eq_image,Finset.biUnion_image]
    rw [ha,card_map,card_map]
    exact h.test L F ht

theorem original (h : D.Good) : Reads D univ id := by
  exact ⟨rfl,rfl,fun _ _ => subset_univ _,fun _ _ _ _ l => l,
    fun _ _ _ _ d => d,fun _ _ _ _ l => l,fun _ _ _ => rfl,
    fun L F hj => (h.test L F hj).2.2⟩

private def available (b c w : Finset β) (f : Finset α → Finset β)
    (F : Finset (Finset α)) := allowed b f F ∪ (c \ (w ∩ c))

omit [Fintype α] [DecidableEq α] in
/-- One test vertex fits precisely when the colors left in B cover the
deficit in C. This identity is used in both directions. -/
private theorem capacity {a b c w : Finset β} (hp : Tri t a b c)
    (f : Finset α → Finset β) (F : Finset (Finset α)) :
    t ≤ (available b c w f F).card ↔ (w ∩ c).card ≤ (allowed b f F).card := by
  have hs : allowed b f F ⊆ b := sdiff_subset
  have hd : Disjoint (allowed b f F) (c \ (w ∩ c)) :=
    (hp.2.2.2.2.1.mono_left hs).mono_right sdiff_subset
  have hsub : w ∩ c ⊆ c := inter_subset_right
  have hh := card_le_card hsub
  rw [available,card_union_of_disjoint hd,card_sdiff_of_subset hsub,hp.2.2.1]
  rw [hp.2.2.1] at hh
  omega

structure Painting (h : D.Good) (t : ℕ) (H : Vertex D p → Finset β) : Prop where
  size : ∀ x, (H x).card = t
  proper : ∀ {x y}, Link h p x y → Disjoint (H x) (H y)

end Palettes

/-! ### Reading every coloring at ratio three -/

section Decode

variable [DecidableEq β] {h : D.Good} {H : Vertex D p → Finset β}

def extract (H : Vertex D p → Finset β) (U : Finset α) :=
  if hU : U ∈ D.names then H (X ⟨U,hU⟩) ∩ H B else ∅

omit [Fintype α] in
theorem named (H : Vertex D p → Finset β) (U : Finset α) (hU : U ∈ D.names) :
    extract H U = H (X ⟨U,hU⟩) ∩ H B := by simp [extract,hU]

section Triangles
omit [DecidableEq β]

theorem Painting.base (a : Painting h t H) : Tri t (H A) (H B) (H C) :=
  ⟨a.size _,a.size _,a.size _,a.proper .ab,a.proper .bc,a.proper .ac⟩

theorem Painting.signal (a : Painting h t H) (i : ↥D.names) :
    Signal t (H A) (H B) (H C) (H (X i)) (H (W i)) (H (R i)) :=
  ⟨⟨a.size _,a.size _,a.size _,a.proper (.xw i),a.proper (.wr i),a.proper (.xr i)⟩,
    a.proper (.xa i),a.proper (.wb i),a.proper (.rc i)⟩

theorem Painting.mir (a : Painting h t H) (i : ↥D.names) :
    Tri t (H C) (H (R i)) (H (Y i)) :=
  ⟨a.size _,a.size _,a.size _,(a.proper (.rc i)).symm,a.proper (.ry i),a.proper (.cy i)⟩

private theorem Painting.split_tri (a : Painting h t H) (s : ↥D.splits) :
    Tri t (H (X (child₁ h s))) (H (Y (child₂ h s))) (H (Z s)) :=
  ⟨a.size _,a.size _,a.size _,a.proper (.disj _ _ (h.pair _ _ s.property).2.2.2),
    a.proper (.yz s),a.proper (.xz s)⟩

end Triangles

variable [Fintype β]

private theorem Painting.mir_value (a : Painting h t H) (ht : Fintype.card β = 3*t)
    (i : ↥D.names) : H (Y i) ∩ H B = extract H i.val := by
  rw [named H i.val i.property,mirror ht a.base (a.signal i) _ (a.mir i)]
  have d := a.base.2.2.2.1
  ext z
  simp only [disjoint_left,mem_inter,mem_union,mem_sdiff] at d ⊢
  grind

private theorem Painting.split_value (a : Painting h t H) (ht : Fintype.card β = 3*t)
    (U V : Finset α) (hs : (U,V) ∈ D.splits) :
    extract H U ∪ extract H V = extract H (U ∪ V) := by
  let s : ↥D.splits := ⟨(U,V),hs⟩
  obtain ⟨hu,hv,huv,_⟩ := h.pair U V hs
  rw [named H U hu,named H V hv,named H _ huv]
  exact ((union_test ht a.base (a.signal (child₁ h s)) (a.signal (child₂ h s))
    (a.signal (parent h s)) (a.mir (child₂ h s))).mp
    ⟨a.proper (.incl _ _ subset_union_left),a.proper (.incl _ _ subset_union_right),
      _,a.split_tri s,a.proper (.zx s)⟩).2.1

/-- The split of the full name into itself and the empty name forces
every color in B onto the first child, since neither the mirror of the
empty name nor the auxiliary vertex can receive that color. -/
private theorem Painting.full (a : Painting h t H) (ht : Fintype.card β = 3*t)
    (hz : extract H ∅ = ∅) : extract H univ = H B := by
  let s : ↥D.splits := ⟨(univ,∅),h.root⟩
  have eq : (parent h s).val = univ := union_empty _
  have he : H (Y (child₂ h s)) ∩ H B = ∅ := (a.mir_value ht _).trans hz
  rw [named H _ (h.pair _ _ h.root).1]
  refine Subset.antisymm inter_subset_right fun z hb => mem_inter.mpr ⟨?_,hb⟩
  rcases (a.split_tri s).cover ht z with hx|hy|hs
  · exact hx
  · exact False.elim (notMem_empty z (he ▸ mem_inter.mpr ⟨hy,hb⟩))
  · exact False.elim (disjoint_left.mp (a.proper (.zb s eq)) hs hb)

private theorem Painting.test (a : Painting h t H) (ht : Fintype.card β = 3*t)
    (L : Finset α) (F : Finset (Finset α)) (hj : (L,F) ∈ D.tests) :
    (extract H L).card ≤ (allowed (H B) (extract H) F).card := by
  let j : ↥D.tests := ⟨(L,F),hj⟩
  let i : ↥D.names := ⟨L,(h.test _ _ hj).1⟩
  rw [named H L (h.test _ _ hj).1,signal_size ht a.base (a.signal i),
    ← capacity a.base]
  apply le_trans (a.size (T j)).ge
  apply card_le_card
  intro z hz
  rcases a.base.cover ht z with ha|hb|hc
  · exact False.elim (disjoint_left.mp (a.proper (.atest j)) ha hz)
  · refine mem_union.mpr (.inl (mem_sdiff.mpr ⟨hb,?_⟩))
    intro hbad
    obtain ⟨U,hu,hzU⟩ := mem_biUnion.mp hbad
    have hm : z ∈ H (Y (forbid h j U hu)) ∩ H B := by
      rw [a.mir_value ht]
      exact hzU
    exact disjoint_left.mp (a.proper (.yt j U hu)) (mem_inter.mp hm).1 hz
  · refine mem_union.mpr (.inr (mem_sdiff.mpr ⟨hc,?_⟩))
    exact fun hw => disjoint_left.mp (a.proper (.wt j)) (mem_inter.mp hw).1 hz

theorem Painting.read (a : Painting h t H) (ht : Fintype.card β = 3*t) :
    Reads D (H B) (extract H) := by
  have hd (U : Finset α) (hU : U ∈ D.names) (V : Finset α) (hV : V ∈ D.names)
      (d : Disjoint U V) : Disjoint (extract H U) (extract H V) := by
    rw [named H U hU,named H V hV]
    exact (disjoint_test ht a.base (a.signal _) (a.signal _) (a.mir _)).mp
      (a.proper (.disj ⟨U,hU⟩ ⟨V,hV⟩ d))
  have h₀ := (h.pair _ _ h.root).2.1
  have hz : extract H ∅ = ∅ :=
    (disjoint_self_iff_empty _).mp (hd ∅ h₀ ∅ h₀ (by simp))
  refine ⟨hz,a.full ht hz,?_,?_,hd,?_,a.split_value ht,a.test ht⟩
  · intro U hU
    rw [named H U hU]
    exact inter_subset_right
  · intro U hU V hV sub
    rw [named H U hU,named H V hV]
    exact (comparisons ht a.base (a.signal _) (a.signal _)).1.mp
      (a.proper (.incl ⟨U,hU⟩ ⟨V,hV⟩ sub))
  · intro U hU V hV le
    rw [named H U hU,named H V hV]
    exact compare_size ht a.base (a.signal _) (a.signal _)
      (a.proper (.size ⟨U,hU⟩ ⟨V,hV⟩ le))

end Decode

private theorem decode {h : D.Good} (i : ↥D.names) {F : Vertex D p → Finset ℕ}
    (hc : Colouring (graph h p) (3*t) t F) :
    ∃ f, Reads D (F B) f ∧ f i.val = F B ∩ F (X i) := by
  let E := range (3*t)
  let e : ↥E ↪ ℕ := Function.Embedding.subtype (fun n => n ∈ E)
  let H (x : Vertex D p) := (F x).subtype (fun n => n ∈ E)
  have hmap (x : Vertex D p) : (H x).map e = F x :=
    subtype_map_of_mem (fun _ hn => hc.1 x hn)
  have a : Painting h t H := by
    constructor
    · intro x
      rw [← card_map e,hmap,hc.2.1]
    · intro x y l
      rw [← disjoint_map e,hmap,hmap]
      exact hc.2.2 _ _ (.inl l)
  have ht : Fintype.card ↥E = 3*t := by simp [E]
  have hr := rename e (a.read ht)
  rw [hmap] at hr
  refine ⟨_,hr,?_⟩
  rw [named H _ i.property,map_inter,hmap,hmap,inter_comm]

/-! ### Realizing a reading on a finite palette -/

section Encode

variable [Fintype β] [DecidableEq β] {a b c : Finset β} {f : Finset α → Finset β}
variable {h : D.Good}

structure Layout (h : D.Good) (t : ℕ) (a b c : Finset β)
    (f : Finset α → Finset β) where
  count : Fintype.card β = 3*t
  base : Tri t a b c
  read : Reads D b f
  x : ↥D.names → Finset β
  w : ↥D.names → Finset β
  r : ↥D.names → Finset β
  y : ↥D.names → Finset β
  signal : ∀ i, Signal t a b c (x i) (w i) (r i)
  mir : ∀ i, Tri t c (r i) (y i)
  value : ∀ i, x i ∩ b = f i.val
  mark : ∀ i, w i ∩ c = pref c (f i.val).card

private theorem layout (h : D.Good) (ht : Fintype.card β = 3*t)
    (hp : Tri t a b c) (hr : Reads D b f) : Nonempty (Layout h t a b c f) := by
  choose x w r hs using fun i : ↥D.names => canonical hp (hr.sub i.val i.property)
  let y (i : ↥D.names) := univ \ (c ∪ r i)
  have hm (i : ↥D.names) : Tri t c (r i) (y i) :=
    Tri.third ht hp.2.2.1 (hs i).1.1.2.2.1 (hs i).1.2.2.2.symm
  exact ⟨⟨ht,hp,hr,x,w,r,y,fun i => (hs i).1,hm,fun i => (hs i).2.1,
    fun i => (hs i).2.2⟩⟩

private theorem Layout.incl (g : Layout h t a b c f) (i j : ↥D.names)
    (sub : i.val ⊆ j.val) : Disjoint (g.x i) (g.r j) := by
  rw [(comparisons g.count g.base (g.signal i) (g.signal j)).1,g.value,g.value]
  exact g.read.incl _ i.property _ j.property sub

private theorem Layout.size (g : Layout h t a b c f) (i j : ↥D.names)
    (le : i.val.card ≤ j.val.card) : Disjoint (g.w i) (g.x j) := by
  rw [(comparisons g.count g.base (g.signal i) (g.signal j)).2,g.mark,g.mark]
  exact pref_mono c (g.read.size _ i.property _ j.property le)

private theorem Layout.disj (g : Layout h t a b c f) (i j : ↥D.names)
    (d : Disjoint i.val j.val) : Disjoint (g.x i) (g.y j) := by
  rw [disjoint_test g.count g.base (g.signal i) (g.signal j) (g.mir j),g.value,g.value]
  exact g.read.disj _ i.property _ j.property d

private theorem Layout.split (g : Layout h t a b c f) (s : ↥D.splits) :
    ∃ z, Tri t (g.x (child₁ h s)) (g.y (child₂ h s)) z ∧
      Disjoint z (g.x (parent h s)) ∧ ((parent h s).val = univ → Disjoint z b) := by
  let i := child₁ h s
  let j := child₂ h s
  let k := parent h s
  have hd : Disjoint i.val j.val := (h.pair _ _ s.property).2.2.2
  have hs : Disjoint (g.x i ∩ b) (g.x j ∩ b) ∧
      (g.x i ∩ b) ∪ (g.x j ∩ b) = g.x k ∩ b ∧ g.w i ∩ c ⊆ g.w k ∩ c := by
    rw [g.value,g.value,g.value,g.mark,g.mark]
    exact ⟨g.read.disj _ i.property _ j.property hd,g.read.split _ _ s.property,
      pref_mono c (card_le_card (g.read.incl _ i.property _ k.property subset_union_left))⟩
  obtain ⟨_,_,z,hz,dz⟩ := (union_test g.count g.base (g.signal i) (g.signal j)
    (g.signal k) (g.mir j)).mpr hs
  refine ⟨z,hz,dz,fun hfull => dz.mono_right ?_⟩
  have eq : g.x k ∩ b = b := (g.value k).trans ((congrArg f hfull).trans g.read.full)
  exact eq.ge.trans inter_subset_left

private theorem Layout.mir_value (g : Layout h t a b c f) (i : ↥D.names) :
    g.y i ∩ b = f i.val := by
  rw [← g.value i,mirror g.count g.base (g.signal i) _ (g.mir i)]
  have d := g.base.2.2.2.1
  ext z
  simp only [disjoint_left,mem_inter,mem_union,mem_sdiff] at d ⊢
  grind

private theorem Layout.test (g : Layout h t a b c f) (j : ↥D.tests) :
    ∃ S, S.card = t ∧ Disjoint a S ∧ Disjoint (g.w (threshold h j)) S ∧
      ∀ U hU, Disjoint (g.y (forbid h j U hU)) S := by
  let i := threshold h j
  have hh : t ≤ (available b c (g.w i) f j.val.2).card := by
    rw [capacity g.base,← signal_size g.count g.base (g.signal i),g.value]
    exact g.read.test _ _ j.property
  obtain ⟨S,hs,hc⟩ := exists_subset_card_eq hh
  refine ⟨S,hc,?_,?_,?_⟩
  · apply disjoint_left.mpr
    intro z ha hz
    rcases mem_union.mp (hs hz) with hb|hc'
    · exact disjoint_left.mp g.base.2.2.2.1 ha (mem_sdiff.mp hb).1
    · exact disjoint_left.mp g.base.2.2.2.2.2 ha (mem_sdiff.mp hc').1
  · apply disjoint_left.mpr
    intro z hw hz
    rcases mem_union.mp (hs hz) with hb|hc'
    · exact disjoint_left.mp (g.signal i).2.2.1 hw (mem_sdiff.mp hb).1
    · exact (mem_sdiff.mp hc').2 (mem_inter.mpr ⟨hw,(mem_sdiff.mp hc').1⟩)
  · intro U hU
    let k := forbid h j U hU
    apply disjoint_left.mpr
    intro z hy hz
    rcases mem_union.mp (hs hz) with hb|hc'
    · have hu : z ∈ g.y k ∩ b := mem_inter.mpr ⟨hy,(mem_sdiff.mp hb).1⟩
      rw [g.mir_value] at hu
      exact (mem_sdiff.mp hb).2 (mem_biUnion.mpr ⟨U,hU,hu⟩)
    · exact disjoint_left.mp (g.mir k).2.2.2.2.2 (mem_sdiff.mp hc').1 hy

private def assemble (g : Layout h t a b c f) (z : ↥D.splits → Finset β)
    (s : ↥D.tests → Finset β) : Vertex D p → Finset β
  | .inl (.inl 0) => a
  | .inl (.inl 1) => b
  | .inl (.inl 2) => c
  | .inl (.inr (.inl (0,i))) => g.x i
  | .inl (.inr (.inl (1,i))) => g.w i
  | .inl (.inr (.inl (2,i))) => g.r i
  | .inl (.inr (.inl (3,i))) => g.y i
  | .inl (.inr (.inr k)) => z k
  | .inr (.inl j) => s j
  | .inr (.inr _) => b

theorem Layout.realize (g : Layout h t a b c f) (p : ℕ) :
    ∃ H : Vertex D p → Finset β, Painting h t H ∧ H B = b ∧
      (∀ i : ↥D.names, H (X i) ∩ b = f i.val) ∧
      (∀ i, H (R i) = g.r i) ∧ (∀ i, H (W i) = g.w i) := by
  choose z hz using g.split
  choose s hs using g.test
  refine ⟨assemble g z s,⟨?_,?_⟩,rfl,g.value,fun _ => rfl,fun _ => rfl⟩
  · intro v
    rcases forms v with rfl|rfl|rfl|⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩|⟨k,rfl⟩|⟨j,rfl⟩|⟨j,rfl⟩
    · exact g.base.1
    · exact g.base.2.1
    · exact g.base.2.2.1
    · exact (g.signal i).1.1
    · exact (g.signal i).1.2.1
    · exact (g.signal i).1.2.2.1
    · exact (g.mir i).2.2.1
    · exact (hz k).1.2.2.1
    · exact (hs j).1
    · exact g.base.2.1
  · intro u v e
    cases e with
    | ab => exact g.base.2.2.2.1
    | bc => exact g.base.2.2.2.2.1
    | ac => exact g.base.2.2.2.2.2
    | xw i => exact (g.signal i).1.2.2.2.1
    | wr i => exact (g.signal i).1.2.2.2.2.1
    | xr i => exact (g.signal i).1.2.2.2.2.2
    | xa i => exact (g.signal i).2.1
    | wb i => exact (g.signal i).2.2.1
    | rc i => exact (g.signal i).2.2.2
    | cy i => exact (g.mir i).2.2.2.2.2
    | ry i => exact (g.mir i).2.2.2.2.1
    | incl i j e => exact g.incl i j e
    | size i j e => exact g.size i j e
    | disj i j e => exact g.disj i j e
    | xz k => exact (hz k).1.2.2.2.2.2
    | yz k => exact (hz k).1.2.2.2.2.1
    | zx k => exact (hz k).2.1
    | zb k full => exact (hz k).2.2 full
    | atest j => exact (hs j).2.1
    | wt j => exact (hs j).2.2.1
    | yt j U hu => exact (hs j).2.2.2 U hu
    | pad _ => exact g.base.2.2.2.1

private theorem encode (g : Layout h t a b c f) (i : ↥D.names) (p : ℕ) :
    ∃ F, Colouring (graph h p) (3*t) t F ∧ (F B ∩ F (X i)).card = (f i.val).card := by
  obtain ⟨H,hh,eq,v,_,_⟩ := g.realize p
  let e := (Fintype.equivFinOfCardEq g.count).toEmbedding.trans Fin.valEmbedding
  refine ⟨fun x => (H x).map e,⟨?_,?_,?_⟩,?_⟩
  · intro x n hn
    obtain ⟨z,_,rfl⟩ := mem_map.mp hn
    exact mem_range.mpr (Fintype.equivFinOfCardEq g.count z).isLt
  · intro x
    rw [card_map,hh.size]
  · intro x y hxy
    apply (disjoint_map e).mpr
    exact hxy.elim (fun l => hh.proper l) (fun l => (hh.proper l).symm)
  · rw [← map_inter,card_map,eq,inter_comm,v]

end Encode

private theorem paint (h : D.Good) (i : ↥D.names) (p : ℕ) :
    ∃ F, Colouring (graph h p) (3*Fintype.card α) (Fintype.card α) F ∧
      (F B ∩ F (X i)).card = i.val.card := by
  let tag (j : Fin 3) : α ↪ (Fin 3 × α) :=
    ⟨fun x => (j,x),fun _ _ e => congrArg Prod.snd e⟩
  let part (j : Fin 3) := univ.map (tag j)
  have card (j : Fin 3) : (part j).card = Fintype.card α := by simp [part]
  have d {j k : Fin 3} (ne : j ≠ k) : Disjoint (part j) (part k) := by
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨a,_,rfl⟩ := mem_map.mp hx
    obtain ⟨b,_,he⟩ := mem_map.mp hx'
    exact ne (congrArg Prod.fst he.symm)
  have hp : Tri (Fintype.card α) (part 0) (part 1) (part 2) :=
    ⟨card _,card _,card _,d (by decide),d (by decide),d (by decide)⟩
  have ht : Fintype.card (Fin 3 × α) = 3*Fintype.card α := by simp
  obtain ⟨g⟩ := layout h ht hp (rename (tag 1) (original h))
  simpa only [card_map,id_eq] using encode g i p

/-- The construction with the concrete vertex names exposed. -/
theorem built (hD : D.Good) (i : ↥D.names) (p : ℕ) :
    Built D i.val (graph hD p) B (X i) := by
  exact {
    symmetric := fun e => e.symm
    loopless := by
      rintro x (e|e) <;> exact plain_link e rfl
    connected := connected hD
    triangle := ⟨A,B,C,.inl .ab,.inl .bc,.inl .ac⟩
    cover := cover hD i p
    ne := by simp [B,X]
    nonedge := nonedge hD i p
    four := ⟨_,four hD i p⟩
    paint := paint hD i p
    read := fun hc => decode i hc }

/-- A graph for any valid dictionary and any number of padding leaves.
The tracked pair is B and the X vertex of the named set P. The empty
name is forced by its disjointness comparison with itself, so this pair
is a nonedge even when P is empty. -/
theorem build (hD : D.Good) (hP : P ∈ D.names) (p : ℕ) :
    ∃ (G : Vertex D p → Vertex D p → Prop) (u v : Vertex D p), Built D P G u v := by
  exact ⟨_,_,_,built hD ⟨P,hP⟩ p⟩

/-- Leaf padding reaches every larger order without enlarging the
common cover or changing the decoded constraints. -/
theorem build_at (hD : D.Good) (hP : P ∈ D.names) {n : ℕ}
    (hn : 3 + 4*D.names.card + D.splits.card + D.tests.card ≤ n) :
    ∃ p, Fintype.card (Vertex D p) = n ∧
      ∃ (G : Vertex D p → Vertex D p → Prop) (u v : Vertex D p), Built D P G u v := by
  refine ⟨n - (3 + 4*D.names.card + D.splits.card + D.tests.card),?_,build hD hP _⟩
  rw [order,Nat.add_sub_of_le hn]

end Theory.ColorGraph
end
end
