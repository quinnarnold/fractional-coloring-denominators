module
public import Theory.ColorTail
public import Theory.ColorReading
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# A dictionary graph with a fresh chain of halving gadgets

Each step uses eight fresh vertices and only the two signals, one mirror,
one split and two opposite comparisons. The prefix also has an edge
from the reference B to the empty signal. The proposed new edge goes
from B to the first child's X at the last step. At any earlier step,
the weighted inequality retains the loss up to that step. At exact
cost, the intersection at the tip lies in every previous signal.
-/
@[expose] public section
noncomputable section
namespace Theory.ColorChain

open Finset ColorData GraphEdge

variable {α β : Type} [Fintype α] [DecidableEq α] {D : Book α}
variable {p R t : ℕ} {i : ↥D.names} {hD : D.Good}

abbrev Vertex (D : Book α) (p R : ℕ) := ColorGraph.Vertex D p ⊕ (Fin R × Fin 8)

omit [Fintype α] [DecidableEq α] in
theorem order (D : Book α) (p R : ℕ) :
    Fintype.card (Vertex D p R) =
      3 + 4*D.names.card + D.splits.card + D.tests.card + p + 8*R := by
  rw [Fintype.card_sum,ColorGraph.order,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_fin,mul_comm R]

def mult (q R : ℕ) := 3*q*(2^R-1)

structure Built (D : Book α) (P : Finset α) (R : ℕ) {V : Type}
    (G : V → V → Prop) (u v : V) : Prop where
  symmetric : ∀ {x y}, G x y → G y x
  loopless : ∀ x, ¬ G x x
  connected : ∀ x y, Relation.ReflTransGen G x y
  triangle : ∃ a b c, G a b ∧ G b c ∧ G a c
  cover : ∃ S : Finset V, S.card ≤ 3 + 4*D.names.card + D.splits.card + 8*R ∧
    ∀ x y, AddEdge G u v x y → x ∈ S ∨ y ∈ S
  ne : u ≠ v
  nonedge : ¬ G u v
  four : ∃ F, Colouring (AddEdge G u v) 4 1 F
  paint : ∃ F, Colouring G (3*Fintype.card α) (Fintype.card α) F ∧ (F u ∩ F v).card = 1
  read : ∀ {t F}, Colouring G (3*t) t F →
    ∃ f, Reads D (F u) f ∧ (f P).card = 2^R * (F u ∩ F v).card
  upper : ∃ F, Colouring (AddEdge G u v) (3*mult (Fintype.card α) R + 2^R)
    (mult (Fintype.card α) R) F

def baseB : Vertex D p R := .inl ColorGraph.B
def baseA : Vertex D p R := .inl ColorGraph.A
def baseC : Vertex D p R := .inl ColorGraph.C

def node (j : Fin R) (k : Fin 8) : Vertex D p R := .inr (j,k)

def atRow (u : ColorGraph.Vertex D p) (k : Fin 8) : ℕ → Vertex D p R
  | 0 => .inl u
  | j+1 => if h : j < R then node ⟨j,h⟩ k else .inl u

def px (i : ↥D.names) : ℕ → Vertex D p R := atRow (ColorGraph.X i) 0
def pw (i : ↥D.names) : ℕ → Vertex D p R := atRow (ColorGraph.W i) 1
def pd (i : ↥D.names) : ℕ → Vertex D p R := atRow (ColorGraph.R i) 2

def tip (i : ↥D.names) (R : ℕ) : Vertex D p R := px i R

inductive Link (hD : D.Good) (i : ↥D.names) (p R : ℕ) :
    Vertex D p R → Vertex D p R → Prop where
  | old {x y} (e : ColorGraph.graph hD p x y) : Link hD i p R (.inl x) (.inl y)
  | empty : Link hD i p R baseB (.inl (ColorGraph.X ⟨∅,(hD.pair _ _ hD.root).2.1⟩))
  | lxw (j) : Link hD i p R (node j 0) (node j 1)
  | lwd (j) : Link hD i p R (node j 1) (node j 2)
  | lxd (j) : Link hD i p R (node j 0) (node j 2)
  | lxa (j) : Link hD i p R (node j 0) baseA
  | lwb (j) : Link hD i p R (node j 1) baseB
  | ldc (j) : Link hD i p R (node j 2) baseC
  | rxw (j) : Link hD i p R (node j 3) (node j 4)
  | rwd (j) : Link hD i p R (node j 4) (node j 5)
  | rxd (j) : Link hD i p R (node j 3) (node j 5)
  | rxa (j) : Link hD i p R (node j 3) baseA
  | rwb (j) : Link hD i p R (node j 4) baseB
  | rdc (j) : Link hD i p R (node j 5) baseC
  | cy (j) : Link hD i p R baseC (node j 6)
  | dy (j) : Link hD i p R (node j 5) (node j 6)
  | xy (j) : Link hD i p R (node j 0) (node j 6)
  | yz (j) : Link hD i p R (node j 6) (node j 7)
  | xz (j) : Link hD i p R (node j 0) (node j 7)
  | left (j : Fin R) : Link hD i p R (node j 0) (pd i j.val)
  | right (j : Fin R) : Link hD i p R (node j 3) (pd i j.val)
  | parent (j : Fin R) : Link hD i p R (node j 7) (px i j.val)
  | le (j) : Link hD i p R (node j 1) (node j 3)
  | ge (j) : Link hD i p R (node j 4) (node j 0)

def graph (hD : D.Good) (i : ↥D.names) (p R : ℕ) (x y : Vertex D p R) :=
  Link hD i p R x y ∨ Link hD i p R y x

/-! ### The chain in an arbitrary weighted coloring -/

section Weighted

open ColorControls

variable {χ : Coloring (Vertex D p R) β ℚ}

/-- Restriction to the original dictionary exposes exactly the old
edges and the extra empty edge, on the same weighted palette. -/
def front (g : ∀ {x y}, graph hD i p R x y → χ.edge x y) : ColorReading.Image hD p χ where
  map := Sum.inl
  edge e := g (.inl (.old e))
  empty := g (.inl .empty)

theorem forget (g : ∀ {x y}, AddEdge (graph hD i p R) baseB (tip i R) x y → χ.edge x y)
    {x y} (e : graph hD i p R x y) : χ.edge x y := g (.inl e)

def image (g : ∀ {x y}, AddEdge (graph hD i p R) baseB (tip i R) x y → χ.edge x y) :
    ColorReading.Image hD p χ := front (forget g)

variable (g : ∀ {x y}, graph hD i p R x y → χ.edge x y)

private def first (j : Fin R) : Signal (front g).base :=
  ⟨⟨node j 0,node j 1,node j 2,g (.inl (.lxw j)),g (.inl (.lwd j)),g (.inl (.lxd j))⟩,
    g (.inl (.lxa j)),g (.inl (.lwb j)),g (.inl (.ldc j))⟩

private def second (j : Fin R) : Signal (front g).base :=
  ⟨⟨node j 3,node j 4,node j 5,g (.inl (.rxw j)),g (.inl (.rwd j)),g (.inl (.rxd j))⟩,
    g (.inl (.rxa j)),g (.inl (.rwb j)),g (.inl (.rdc j))⟩

private def path : ℕ → Signal (front g).base
  | 0 => (front g).raw i
  | j+1 => if hj : j < R then first g ⟨j,hj⟩ else (front g).raw i

private theorem path_x (j : ℕ) : (path g j).t.x = px i j := by
  cases j with
  | zero => rfl
  | succ j => simp only [path,px,atRow]; split <;> rfl

private theorem path_d (j : ℕ) : (path g j).t.d = pd i j := by
  cases j with
  | zero => rfl
  | succ j => simp only [path,pd,atRow]; split <;> rfl

private theorem halves (j : ℕ) (hj : j < R) : (path g j).Half (path g (j+1)) := by
  rw [path,dite_eq_left hj]
  let k : Fin R := ⟨j,hj⟩
  refine ⟨second g k,⟨⟨?_,?_,⟨node k 6,g (.inl (.cy k)),g (.inl (.dy k))⟩,
    node k 7,g (.inl (.xy k)),g (.inl (.yz k)),g (.inl (.xz k)),?_⟩⟩,
    g (.inl (.le k)),g (.inl (.ge k))⟩
  · unfold Signal.Incl
    rw [path_d]
    exact g (.inl (.left k))
  · unfold Signal.Incl
    rw [path_d]
    exact g (.inl (.right k))
  · rw [path_x]
    exact g (.inl (.parent k))

variable [Fintype β] [DecidableEq β]

omit [Fintype β] in
private theorem path_size (a : ℕ) :
    (path g a).size = χ.mass (χ.atV baseB ∩ χ.atV (px i a)) := by
  change χ.mass (χ.atV (path g a).t.x ∩ χ.atV baseB) = _
  rw [path_x,inter_comm]

/-- Stop the weighted loss calculation at an arbitrary row. This uses
only the original edges, leaving the overlap at this row unrestricted. -/
theorem front_bound {a : ℕ} (ha : a ≤ R) :
    ((front g).lamp.s i.val).size ≤ 2^a * χ.mass (χ.atV baseB ∩ χ.atV (px i a)) +
      3 * (2^a - 1) * χ.δ := by
  have aux (j : ℕ) (hj : j ≤ R) :
      (path g 0).size + 3 * χ.δ ≤ 2^j * ((path g j).size + 3 * χ.δ) := by
    induction j with
    | zero => simp
    | succ j ih =>
      apply (ih (by omega)).trans
      rw [pow_succ,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (pow_pos (by norm_num) _).le
      linarith only [(halves g j hj).sharp]
  have h0 : path g 0 = (front g).lamp.s i.val := (front g).raw_eq i
  rw [← h0,← path_size g a]
  linarith only [aux a ha]

/-- The named initial signal and every fresh halving lie in a single
weighted coloring. The inserted edge forces the last signal empty. -/
theorem chain (e : ∀ {x y}, AddEdge (graph hD i p R) baseB (tip i R) x y → χ.edge x y) :
    ∃ P : ℕ → Signal (image e).base, P 0 = (image e).lamp.s i.val ∧
      (∀ j < R, (P j).Half (P (j+1))) ∧ (P R).Empty := by
  refine ⟨path (forget e),(image e).raw_eq i,halves (forget e),?_⟩
  unfold Signal.Empty
  rw [path_x]
  exact e (.inr (.inr ⟨rfl,rfl⟩))

/-- The loss along a finite chain on the actual weighted graph. -/
theorem chain_bound (e : ∀ {x y}, AddEdge (graph hD i p R) baseB (tip i R) x y → χ.edge x y) :
    ((image e).lamp.s i.val).size ≤ 3 * (2^R - 1) * χ.δ := by
  obtain ⟨P,hp,steps,last⟩ := chain e
  rw [← hp]
  exact ColorControls.chain P steps last

/-- Give each natural-number label in the finite palette weight 1/t.
The image and chain lemmas then apply to every multiple coloring. -/
theorem weighted_of_colouring {V : Type} {G : V → V → Prop}
    {k t : ℕ} {F : V → Finset ℕ} (ht : 0 < t) (h : Colouring G k t F) :
    ∃ χ : Coloring V ↥(range k) ℚ, χ.δ = (k : ℚ) / t - 3 ∧
      (∀ {u v}, G u v → χ.edge u v) ∧
      ∀ u v, χ.mass (χ.atV u ∩ χ.atV v) = ((F u ∩ F v).card : ℚ) / t := by
  let E := range k
  let e : ↥E ↪ ℕ := Function.Embedding.subtype (fun n => n ∈ E)
  let H (x : V) := (F x).subtype (fun n => n ∈ E)
  have hmap (x) : (H x).map e = F x := subtype_map_of_mem (fun _ hn => h.1 x hn)
  have hs (x) : (H x).card = t := by rw [← card_map e,hmap,h.2.1]
  refine ⟨Coloring.ofMulti H ht hs,?_,?_,?_⟩
  · rw [Coloring.ofMulti_delta]
    simp
  · intro x y e'
    change Disjoint (H x) (H y)
    rw [← disjoint_map e,hmap,hmap]
    exact h.2.2 x y e'
  · intro u v
    have eq : (H u ∩ H v).card = (F u ∩ F v).card := by
      rw [← card_map e,map_inter,hmap,hmap]
    rw [Coloring.ofMulti_mass]
    exact congrArg (fun m : ℕ => (m : ℚ) / t) eq


end Weighted

/-! ### Connectivity, the common cover, and an ordinary four-coloring -/

private theorem connected (hD : D.Good) (i : ↥D.names) (x y : Vertex D p R) :
    Relation.ReflTransGen (graph hD i p R) x y := by
  let H (z : Vertex D p R) := Relation.ReflTransGen (graph hD i p R) baseB z ∧
    Relation.ReflTransGen (graph hD i p R) z baseB
  have join {u v} (hu : H u) (e : graph hD i p R u v) : H v :=
    ⟨hu.1.tail e,hu.2.head e.symm⟩
  have old (u v : ColorGraph.Vertex D p) :
      Relation.ReflTransGen (graph hD i p R) (.inl u) (.inl v) :=
    Relation.ReflTransGen.lift (r := ColorGraph.graph hD p) (p := graph hD i p R)
      Sum.inl (fun _ _ e => .inl (.old e)) u v ((ColorGraph.built hD i p).connected u v)
  have prefix_vertex (u : ColorGraph.Vertex D p) : H (.inl u) :=
    ⟨old _ _,old _ _⟩
  have hub (z : Vertex D p R) : H z := by
    rcases z with u|⟨j,k⟩
    · exact prefix_vertex _
    fin_cases k
    · exact join (prefix_vertex _) (.inr (.lxa j))
    · exact join (prefix_vertex _) (.inr (.lwb j))
    · exact join (prefix_vertex _) (.inr (.ldc j))
    · exact join (prefix_vertex _) (.inr (.rxa j))
    · exact join (prefix_vertex _) (.inr (.rwb j))
    · exact join (prefix_vertex _) (.inr (.rdc j))
    · exact join (prefix_vertex _) (.inl (.cy j))
    · exact join (join (prefix_vertex _) (.inr (.lxa j))) (.inl (.xz j))
  exact (hub x).2.trans (hub y).1

private theorem cover (hD : D.Good) (i : ↥D.names) (p R : ℕ) :
    ∃ S : Finset (Vertex D p R), S.card ≤ 3 + 4*D.names.card + D.splits.card + 8*R ∧
      ∀ x y, AddEdge (graph hD i p R) baseB (tip i R) x y → x ∈ S ∨ y ∈ S := by
  let e : ColorGraph.Controls D ↪ ColorGraph.Vertex D p := ⟨Sum.inl,Sum.inl_injective⟩
  let S : Finset (Vertex D p R) := (univ.map e).disjSum univ
  have mem (z : ColorGraph.Controls D) : Sum.inl (Sum.inl z) ∈ S :=
    inl_mem_disjSum.mpr (mem_map.mpr ⟨z,mem_univ _,rfl⟩)
  have fresh (j k) : node j k ∈ S := inr_mem_disjSum.mpr (mem_univ _)
  have prior {u v} (a : ColorGraph.Link hD p u v) : Sum.inl u ∈ S := by
    cases a <;> exact mem _
  have link {u v} (l : Link hD i p R u v) : u ∈ S ∨ v ∈ S := by
    cases l with
    | old a => exact a.imp (fun e => prior e) (fun e => prior e)
    | empty => exact .inl (mem _)
    | cy j => exact .inr (fresh j 6)
    | _ => exact .inl (fresh _ _)
  refine ⟨S,?_,?_⟩
  · simp [S,ColorGraph.Controls,Fintype.card_sum,Fintype.card_prod,add_assoc,mul_comm R]
  · rintro x y ((a|a)|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact link a
    · exact (link a).symm
    · exact .inl (mem _)
    · exact .inr (mem _)

private def label (k : Fin 8) : ℕ :=
  if k = 0 ∨ k = 3 then 2 else if k = 2 ∨ k = 5 then 1 else if k = 7 then 3 else 0

private def plain : Vertex D p R → ℕ
  | .inl x => ColorGraph.plain x
  | .inr (_,k) => label k

omit [Fintype α] [DecidableEq α] in
private theorem plain_x (i : ↥D.names) (j : ℕ) :
    plain (px i j : Vertex D p R) = 2 := by
  cases j with
  | zero => rfl
  | succ j => simp only [px,atRow]; split <;> rfl

omit [Fintype α] [DecidableEq α] in
private theorem plain_d (i : ↥D.names) (j : ℕ) :
    plain (pd i j : Vertex D p R) = 1 := by
  cases j with
  | zero => rfl
  | succ j => simp only [pd,atRow]; split <;> rfl

private theorem plain_link {x y} (e : Link hD i p R x y) : plain x ≠ plain y := by
  cases e with
  | old a =>
    exact a.elim (fun l => ColorGraph.plain_link l) (fun l => (ColorGraph.plain_link l).symm)
  | left j => rw [plain_d]; exact show (2:ℕ) ≠ 1 by decide
  | right j => rw [plain_d]; exact show (2:ℕ) ≠ 1 by decide
  | parent j => rw [plain_x]; exact show (3:ℕ) ≠ 2 by decide
  | _ =>
    simp [plain,node,baseA,baseB,baseC,label,ColorGraph.plain,ColorGraph.A,
      ColorGraph.B,ColorGraph.C,ColorGraph.X]

private theorem four (hD : D.Good) (i : ↥D.names) (p R : ℕ) :
    Colouring (AddEdge (graph hD i p R) baseB (tip i R)) 4 1 (fun x => {plain x}) := by
  refine ⟨?_,fun _ => card_singleton _,?_⟩
  · rintro (x|⟨j,k⟩)
    · exact (ColorGraph.four hD i p).1 x
    · apply singleton_subset_iff.mpr
      apply mem_range.mpr
      simp only [plain,label]
      split_ifs <;> decide
  intro x y e
  have ne : plain x ≠ plain y := by
    rcases e with (a|a)|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact plain_link a
    · exact (plain_link a).symm
    · rw [tip,plain_x]; exact show (1:ℕ) ≠ 2 by decide
    · rw [tip,plain_x]; exact show (2:ℕ) ≠ 1 by decide
  simpa using ne

/-- One common choice of four colors puts B in color 1 and all X
vertices along this chain (including the last) in color 2. -/
theorem four_at (hD : D.Good) (i : ↥D.names) (p R : ℕ) :
    ∃ F, Colouring (AddEdge (graph hD i p R) baseB (tip i R)) 4 1 F ∧
      F baseB = {1} ∧ ∀ a : ℕ, F (px i a) = {2} := by
  refine ⟨_,four hD i p R,rfl,fun a => ?_⟩
  rw [plain_x]

/-! ### Decoding at exact cost three -/

section Exact

open ColorControls

private theorem triangle_cover {F : Vertex D p R → Finset ℕ}
    (h : Colouring (graph hD i p R) (3*t) t F) {x y z : Vertex D p R}
    (xy : graph hD i p R x y) (yz : graph hD i p R y z) (xz : graph hD i p R x z) :
    F x ∪ (F y ∪ F z) = range (3*t) := by
  apply eq_of_subset_of_card_le (union_subset (h.1 _) (union_subset (h.1 _) (h.1 _)))
  rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨h.2.2 _ _ xy,h.2.2 _ _ xz⟩),
    card_union_of_disjoint (h.2.2 _ _ yz),h.2.1,h.2.1,h.2.1,card_range]
  omega

private theorem row_cover {F : Vertex D p R → Finset ℕ}
    (h : Colouring (graph hD i p R) (3*t) t F) (a : ℕ) (ha : a ≤ R) :
    F baseB ⊆ F (px i a) ∪ (F (pw i a) ∪ F (pd i a)) ∧ Disjoint (F baseB) (F (pw i a)) := by
  have edges : graph hD i p R (px i a) (pw i a) ∧ graph hD i p R (pw i a) (pd i a) ∧
      graph hD i p R (px i a) (pd i a) ∧ graph hD i p R (pw i a) baseB := by
    cases a with
    | zero =>
      exact ⟨.inl (.old (.inl (.xw i))),.inl (.old (.inl (.wr i))),
        .inl (.old (.inl (.xr i))),.inl (.old (.inl (.wb i)))⟩
    | succ a =>
      let j : Fin R := ⟨a,ha⟩
      simp only [px,pw,pd,atRow,dite_eq_left (show a < R from ha)]
      exact ⟨.inl (.lxw j),.inl (.lwd j),.inl (.lxd j),.inl (.lwb j)⟩
  obtain ⟨xw,wd,xd,wb⟩ := edges
  refine ⟨?_,(h.2.2 _ _ wb).symm⟩
  rw [triangle_cover h xw wd xd]
  exact h.1 _

/-- Exact cost forces label inclusion, even when different colorings
of the chain have the same cardinalities. The preceding triangle has
no holes, and the two unwanted vertices are both excluded by edges. -/
theorem tip_subset {F : Vertex D p R → Finset ℕ}
    (h : Colouring (graph hD i p R) (3*t) t F) {a : ℕ} (ha : a ≤ R) :
    F baseB ∩ F (tip i R) ⊆ F (px i a) := by
  induction ha using Nat.decreasingInduction with
  | self => exact inter_subset_right
  | of_succ a ha ih =>
    have e : graph hD i p R (px i (a+1)) (pd i a) := by
      rw [px,atRow,dite_eq_left ha]
      exact .inl (.left ⟨a,ha⟩)
    obtain ⟨cover,disj⟩ := row_cover h a ha.le
    intro z hz
    have hb := (mem_inter.mp hz).1
    rcases mem_union.mp (cover hb) with hx|hw
    · exact hx
    rcases mem_union.mp hw with hw|hd
    · exact False.elim (disjoint_left.mp disj hb hw)
    · exact False.elim (disjoint_left.mp (h.2.2 _ _ e) (ih hz) hd)

/-- In the C palette the inclusion runs in the other direction.
A label of the parent in C misses the mirror by its edge to C and
misses Z by its edge to the parent. The split triangle places it in
the first child, and hence it persists all the way to the tip. -/
theorem outside_subset {F : Vertex D p R → Finset ℕ}
    (h : Colouring (graph hD i p R) (3*t) t F) {a : ℕ} (ha : a ≤ R) :
    F (px i a) ⊆ F baseB ∪ F (tip i R) := by
  have base : F baseA ∪ (F baseB ∪ F baseC) = range (3*t) :=
    triangle_cover h (.inl (.old (.inl .ab))) (.inl (.old (.inl .bc))) (.inl (.old (.inl .ac)))
  induction ha using Nat.decreasingInduction with
  | self => exact subset_union_right
  | of_succ a ha ih =>
    let j : Fin R := ⟨a,ha⟩
    have xa : graph hD i p R (px i a) baseA := by
      cases a with
      | zero => exact .inl (.old (.inl (.xa i)))
      | succ a =>
        rw [px,atRow,dite_eq_left (by omega : a < R)]
        exact .inl (.lxa _)
    have split := triangle_cover h (.inl (.xy j)) (.inl (.yz j)) (.inl (.xz j))
    intro z hz
    have all := h.1 _ hz
    have abc : z ∈ F baseA ∪ (F baseB ∪ F baseC) := by rw [base]; exact all
    have bc := (mem_union.mp abc).resolve_left (disjoint_left.mp (h.2.2 _ _ xa) hz)
    rcases mem_union.mp bc with hb|hc
    · exact mem_union_left _ hb
    apply ih
    rw [px,atRow,dite_eq_left ha]
    apply (mem_union.mp (show z ∈ F (node j 0) ∪ (F (node j 6) ∪ F (node j 7))
      by rw [split]; exact all)).resolve_right
    intro hyz
    rcases mem_union.mp hyz with hy|hZ
    · exact disjoint_left.mp (h.2.2 _ _ (.inl (.cy j))) hc hy
    · exact disjoint_left.mp (h.2.2 _ _ (.inl (.parent j))) hZ hz

/-- Count the exact overlap at any row by retaining the remaining
halvings. The zero-multiplicity case has empty palettes. -/
theorem overlap_card {F : Vertex D p R → Finset ℕ}
    (h : Colouring (graph hD i p R) (3*t) t F) {a : ℕ} (ha : a ≤ R) :
    (F baseB ∩ F (px i a)).card = 2^(R-a) * (F baseB ∩ F (tip i R)).card := by
  rcases Nat.eq_zero_or_pos t with ht|ht
  · have he := card_eq_zero.mp ((h.2.1 baseB).trans ht)
    simp [he]
  obtain ⟨χ,hδ,g,inter⟩ := weighted_of_colouring ht h
  have hd : χ.δ = 0 := by
    rw [hδ,Nat.cast_mul,Nat.cast_ofNat,mul_div_cancel_right₀ _ (Nat.cast_pos.mpr ht).ne',
      sub_self]
  have out := ColorControls.chain_exact (fun j => path g (a+j)) (R := R-a) hd
    (fun j hj => halves g (a+j) (by omega))
  simp only [Nat.add_zero,Nat.add_sub_of_le ha,path_size g,inter,div_eq_mul_inv] at out
  rw [← mul_assoc] at out
  have hne : (t : ℚ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_pos.mpr ht).ne'
  have eq := mul_right_cancel₀ hne out
  unfold tip
  exact_mod_cast eq

private theorem exact_chain {F : Vertex D p R → Finset ℕ}
    (h : Colouring (graph hD i p R) (3*t) t F) :
    (F baseB ∩ F (.inl (ColorGraph.X i))).card = 2^R * (F baseB ∩ F (tip i R)).card :=
  overlap_card h (Nat.zero_le R)

private theorem read {F : Vertex D p R → Finset ℕ}
    (h : Colouring (graph hD i p R) (3*t) t F) :
    ∃ f, Reads D (F baseB) f ∧ (f i.val).card = 2^R * (F baseB ∩ F (tip i R)).card := by
  have prior : Colouring (ColorGraph.graph hD p) (3*t) t (fun x => F (.inl x)) :=
    ⟨fun _ => h.1 _,fun _ => h.2.1 _,fun _ _ e => h.2.2 _ _ (.inl (.old e))⟩
  obtain ⟨f,hf,he⟩ := (ColorGraph.built hD i p).read prior
  exact ⟨f,hf,(congrArg card he).trans (exact_chain h)⟩

end Exact

/-! ### Exact and enlarged palettes on the same graph -/

section Extend

open ColorTail

variable {F : ColorGraph.Vertex D p → Finset ℕ}

private theorem step_bound {H : Vertex D p R → Finset ℕ} {e : ℕ}
    (h : Colouring (graph hD i p R) (3*t+e) t H) (j : ℕ) (hj : j < R) :
    (H baseB ∩ H (px i j)).card ≤ 2 * (H baseB ∩ H (px i (j+1))).card + 3*e := by
  rcases Nat.eq_zero_or_pos t with ht|ht
  · have he := card_eq_zero.mp ((h.2.1 baseB).trans ht)
    simp [he]
  obtain ⟨χ,hδ,g,inter⟩ := weighted_of_colouring ht h
  have bound := (halves g j hj).sharp
  rw [path_size g,path_size g,inter,inter,hδ] at bound
  push_cast at bound
  have pos : (0:ℚ) < t := Nat.cast_pos.mpr ht
  field_simp at bound
  have out : ((H baseB ∩ H (px i j)).card : ℚ) ≤
      2 * ((H baseB ∩ H (px i (j+1))).card : ℚ) + 3*e := by
    linarith only [bound]
  exact_mod_cast out

/-- A sharp initial cost and fixed terminal overlap force the whole
sequence of overlaps. First propagate the upper bounds backwards,
then propagate equality forwards. -/
private theorem all_rows {H : Vertex D p R → Finset ℕ} {m e : ℕ}
    (h : Colouring (graph hD i p R) (3*t+e) t H)
    (start : (H baseB ∩ H (px i 0)).card = need R m e)
    (last : (H baseB ∩ H (tip i R)).card = m) :
    ∀ a ≤ R, (H baseB ∩ H (px i a)).card = need (R-a) m e := by
  have upper (a : ℕ) (ha : a ≤ R) :
      (H baseB ∩ H (px i a)).card ≤ need (R-a) m e := by
    induction ha using Nat.decreasingInduction with
    | self => rw [Nat.sub_self,need_zero]; exact last.le
    | of_succ a ha ih =>
      rw [show R-a = R-(a+1)+1 by omega,need_succ]
      exact (step_bound h a ha).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ ih) _)
  intro a ha
  induction a with
  | zero => exact start
  | succ a ih =>
    have top := ih (by omega)
    rw [show R-a = R-(a+1)+1 by omega,need_succ] at top
    have lo := step_bound h a ha
    have up := upper (a+1) ha
    omega

private def join (F : ColorGraph.Vertex D p → Finset ℕ) (v : ℕ → Row) :
    Vertex D p R → Finset ℕ
  | .inl u => F u
  | .inr (j,k) => v j.val k

omit [Fintype α] [DecidableEq α] in
private theorem at_row (u : ColorGraph.Vertex D p) (v : ℕ → Row)
    (k : Fin 8) {j : ℕ} (hj : j ≤ R) :
    join F v (atRow u k j : Vertex D p R) = prev (F u) v k j := by
  cases j with
  | zero => rfl
  | succ j =>
    rw [atRow,dite_eq_left (by omega : j < R)]
    rfl

private theorem link_coloring (hf : Colouring (ColorGraph.graph hD p) (3*t) t F)
    (v : ℕ → Row)
    (ok : ∀ j : Fin R, Block t (F ColorGraph.A) (F ColorGraph.B) (F ColorGraph.C)
      (join F v (px i j.val : Vertex D p R)) (join F v (pd i j.val : Vertex D p R)) (v j.val))
    {x y} (e : Link hD i p R x y) : Disjoint (join F v x) (join F v y) := by
  cases e with
  | old a => exact hf.2.2 _ _ a
  | empty =>
    obtain ⟨f,hr,he⟩ :=
      (ColorGraph.built hD ⟨∅,(hD.pair _ _ hD.root).2.1⟩ p).read hf
    exact disjoint_iff_inter_eq_empty.mpr (he.symm.trans hr.zero)
  | lxw j => exact (ok j).first.1.2.2.2.1
  | lwd j => exact (ok j).first.1.2.2.2.2.1
  | lxd j => exact (ok j).first.1.2.2.2.2.2
  | lxa j => exact (ok j).first.2.1
  | lwb j => exact (ok j).first.2.2.1
  | ldc j => exact (ok j).first.2.2.2
  | rxw j => exact (ok j).second.1.2.2.2.1
  | rwd j => exact (ok j).second.1.2.2.2.2.1
  | rxd j => exact (ok j).second.1.2.2.2.2.2
  | rxa j => exact (ok j).second.2.1
  | rwb j => exact (ok j).second.2.2.1
  | rdc j => exact (ok j).second.2.2.2
  | cy j => exact (ok j).mirror.2.2.2.2.2
  | dy j => exact (ok j).mirror.2.2.2.2.1
  | xy j => exact (ok j).split.2.2.2.1
  | yz j => exact (ok j).split.2.2.2.2.1
  | xz j => exact (ok j).split.2.2.2.2.2
  | left j => exact (ok j).left
  | right j => exact (ok j).right
  | parent j => exact (ok j).parent
  | le j => exact (ok j).le
  | ge j => exact (ok j).ge

private theorem extend_ends (hf : Colouring (ColorGraph.graph hD p) (3*t) t F)
    (i : ↥D.names) (R m e : ℕ)
    (hp : (F ColorGraph.B ∩ F (ColorGraph.X i)).card = need R m e) :
    ∃ H, Colouring (graph hD i p R) (3*t+e) t H ∧
      (H baseB ∩ H (px i 0)).card = need R m e ∧ (H baseB ∩ H (tip i R)).card = m := by
  let J := range (3*t+e) \ range (3*t)
  have inc : range (3*t) ⊆ range (3*t+e) := range_mono (by omega)
  have count : J.card = e := by
    unfold J
    rw [card_sdiff_of_subset inc,card_range,card_range]
    omega
  have extra (x) : Disjoint (F x) J := disjoint_sdiff.mono_left (hf.1 x)
  have frame : Frame t (F ColorGraph.A) (F ColorGraph.B) (F ColorGraph.C) J :=
    ⟨⟨hf.2.1 _,hf.2.1 _,hf.2.1 _,hf.2.2 _ _ (.inl .ab),hf.2.2 _ _ (.inl .bc),
      hf.2.2 _ _ (.inl .ac)⟩,extra _,extra _,extra _⟩
  have ready : Ready t (F ColorGraph.A) (F ColorGraph.C) J
      (F (ColorGraph.X i)) (F (ColorGraph.R i)) :=
    ⟨hf.2.1 _,hf.2.2 _ _ (.inl (.xa i)),hf.2.2 _ _ (.inl (.xr i)),
      hf.2.2 _ _ (.inl (.rc i)),extra _⟩
  obtain ⟨v,hv,htip⟩ := fill (r := R) (m := m) frame ready (by rw [count,inter_comm,hp])
  have ok (j : Fin R) : Block t (F ColorGraph.A) (F ColorGraph.B) (F ColorGraph.C)
      (join F v (px i j.val : Vertex D p R)) (join F v (pd i j.val : Vertex D p R)) (v j.val) := by
    rw [px,pd,at_row _ _ _ j.isLt.le,at_row _ _ _ j.isLt.le]
    exact (hv _ j.isLt).1
  refine ⟨join F v,⟨?_,?_,?_⟩,hp,?_⟩
  · rintro (u|⟨j,k⟩)
    · exact (hf.1 u).trans inc
    · have old (w) := (hf.1 w).trans inc
      exact ((hv j.val j.isLt).2 k).trans (union_subset
        (union_subset (union_subset (old _) (old _)) (old _)) sdiff_subset)
  · rintro (u|⟨j,k⟩)
    · exact hf.2.1 u
    · exact (ok j).size k
  · rintro x y (e'|e')
    · exact link_coloring hf v ok e'
    · exact (link_coloring hf v ok e').symm
  · rw [tip,px,at_row _ _ _ le_rfl,inter_comm]
    exact htip

/-- The initial coloring can be arbitrary at cost three. In particular,
the same auxiliary order of values in C need not persist between rows. -/
theorem extend (hf : Colouring (ColorGraph.graph hD p) (3*t) t F)
    (i : ↥D.names) (R m e : ℕ)
    (hp : (F ColorGraph.B ∩ F (ColorGraph.X i)).card = need R m e) :
    ∃ H, Colouring (graph hD i p R) (3*t+e) t H ∧
      (H baseB ∩ H (tip i R)).card = m := by
  obtain ⟨H,hh,_,htip⟩ := extend_ends hf i R m e hp
  exact ⟨H,hh,htip⟩

private theorem paint (hD : D.Good) (i : ↥D.names) (p R : ℕ)
    (hi : i.val.card = 2^R) :
    ∃ H, Colouring (graph hD i p R) (3*Fintype.card α) (Fintype.card α) H ∧
      (H baseB ∩ H (tip i R)).card = 1 := by
  obtain ⟨F,hf,he⟩ := (ColorGraph.built hD i p).paint
  simpa only [Nat.add_zero] using extend hf i R 1 0 (by simp [he,hi,need])

/-- The enlarged palette realizes the sharp overlap at any prescribed
ancestor while making the last signal disjoint from B. -/
theorem upper_at (hD : D.Good) (i : ↥D.names) (p R : ℕ) (hi : i.val.card = 2^R)
    (a : ℕ) (ha : a ≤ R) :
    ∃ H, Colouring (AddEdge (graph hD i p R) baseB (tip i R))
      (3*mult (Fintype.card α) R + 2^R) (mult (Fintype.card α) R) H ∧
      (H baseB ∩ H (px i a)).card = 3*(2^(R-a)-1)*2^R := by
  obtain ⟨F,hf,he⟩ := (ColorGraph.built hD i p).paint
  let k := 3*(2^R-1)
  obtain ⟨Q,hq,ho⟩ := repeat_overlap hf k ColorGraph.B (ColorGraph.X i)
  have eq : Fintype.card α * k = mult (Fintype.card α) R := by unfold mult k; ring
  rw [Nat.mul_assoc,eq] at hq
  obtain ⟨H,hh,hroot,htip⟩ := extend_ends hq i R 0 (2^R) (by rw [ho,he,hi]; unfold need k; ring)
  have row := all_rows hh hroot htip a ha
  simp only [need,mul_zero,zero_add] at row
  have d : Disjoint (H baseB) (H (tip i R)) :=
    disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp htip)
  refine ⟨H,⟨hh.1,hh.2.1,?_⟩,row⟩
  rintro x y (e|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact hh.2.2 x y e
  · exact d
  · exact d.symm

/-- Repeat the old coloring 3(2^R-1) times and add 2^R fresh colors.
The new edge sees zero overlap. -/
theorem upper (hD : D.Good) (i : ↥D.names) (p R : ℕ) (hi : i.val.card = 2^R) :
    ∃ H, Colouring (AddEdge (graph hD i p R) baseB (tip i R))
      (3*mult (Fintype.card α) R + 2^R) (mult (Fintype.card α) R) H := by
  obtain ⟨H,hh,_⟩ := upper_at hD i p R hi 0 (Nat.zero_le _)
  exact ⟨H,hh⟩

end Extend

private theorem pow_more (hr : 0 < R) : 1 < (2:ℕ)^R := by
  cases R with
  | zero => omega
  | succ R =>
    have hp : 0 < (2:ℕ)^R := Nat.pow_pos (by decide)
    rw [pow_succ]
    omega

theorem mult_pos {q : ℕ} (hq : 0 < q) (hr : 0 < R) : 0 < mult q R :=
  Nat.mul_pos (Nat.mul_pos (by decide) hq) (Nat.sub_pos_of_lt (pow_more hr))

/-- Cost of the explicit coloring in units of the multiplicity. -/
theorem upper_cost {q : ℕ} (hq : 0 < q) (hr : 0 < R) :
    ((3*mult q R + 2^R : ℕ) : ℚ) / mult q R =
      3 + 1 / (3 * (q : ℚ) * (1 - ((2 : ℚ)^R)⁻¹)) := by
  have hp : 1 < (2 : ℚ)^R := by exact_mod_cast pow_more hr
  have ht : 0 < (q : ℚ) := Nat.cast_pos.mpr hq
  have hd := sub_pos.mpr hp
  have he : 0 < 1 - ((2 : ℚ)^R)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hp)
  simp only [mult,Nat.cast_mul,Nat.cast_add,Nat.cast_sub (pow_more hr).le,
    Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
  field_simp

/-- Concrete dictionary graph, padded by p leaves, with a fresh
R-step chain. The very same terminals occur in all the conclusions. -/
theorem build (hD : D.Good) (i : ↥D.names) (p R : ℕ) (hr : 0 < R)
    (hi : i.val.card = 2^R) : Built D i.val R (graph hD i p R) baseB (tip i R) := by
  obtain ⟨F,hf,he⟩ := paint hD i p R hi
  exact {
    symmetric := fun e => e.symm
    loopless := by rintro x (e|e) <;> exact plain_link e rfl
    connected := connected hD i
    triangle := ⟨baseA,baseB,baseC,.inl (.old (.inl .ab)),.inl (.old (.inl .bc)),
      .inl (.old (.inl .ac))⟩
    cover := cover hD i p R
    ne := by
      cases R with
      | zero => omega
      | succ r => simp [baseB,tip,px,atRow,node]
    nonedge := by
      intro e
      have h0 := card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp (hf.2.2 _ _ e))
      omega
    four := ⟨_,four hD i p R⟩
    paint := ⟨F,hf,he⟩
    read := fun h => read h
    upper := upper hD i p R hi }

theorem build_at (hD : D.Good) (i : ↥D.names) (hr : 0 < R)
    (hi : i.val.card = 2^R) {n : ℕ}
    (hn : 3 + 4*D.names.card + D.splits.card + D.tests.card + 8*R ≤ n) :
    ∃ p, Fintype.card (Vertex D p R) = n ∧
      Built D i.val R (graph hD i p R) baseB (tip i R) := by
  refine ⟨n-(3 + 4*D.names.card + D.splits.card + D.tests.card + 8*R),?_,
    build hD i _ R hr hi⟩
  rw [order]
  omega

end Theory.ColorChain
end
end
