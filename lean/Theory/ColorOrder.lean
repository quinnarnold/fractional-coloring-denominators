module
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.Infix
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Range
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Pow

@[expose] public section
namespace Theory.ColorOrder

/-!
# Ordering mask tuples and counting directed tests

The traversal and its directed products depend only on Mathlib.
The Walsh expansion and the graph realization are separate arguments.

* `mask_group` constructs the order within one group. On each axis
  the variable bits are numbered as a fixed-weight tail, free suffix
  orientation pairs, and the unanimous pair. Relabeling the bits and
  restoring the fixed inspected positions are external to the module.
* `GroupOrder.private_bits` proves that every axis changes by one or
  two swaps. `GroupOrder.triangular` treats any tuple obtained by
  choosing one endpoint on each axis and possibly deleting bits.
  It assumes the shared earlier orientation vectors, their lack of
  unanimity and the reading of the designated marker. The conclusion
  gives lower weight or loss of unanimity through this marker.
* `Tiles` partitions the directed steps into products of ordered
  axis pairs. `Tiles.count` gives the sum of products for any local
  predicates. The lists have no repetitions, so a directed pair
  in the order accounts for exactly one test.
* `discard_bounds` gives the two finite estimates on the inspected
  strings and the orientation tables under integer size hypotheses.
  `ColorFamilies` applies these estimates to the full grid, sorts
  the families, counts the groups and selects the parameters.
-/

variable {A B : Type}

/-- Ordered consecutive entries of a list. -/
def Step (l : List A) (x y : A) : Prop := [x, y] <:+: l

namespace Step

variable {l : List A} {x y : A}

theorem left (h : Step l x y) : x ∈ l := List.IsInfix.subset h (by simp)
theorem right (h : Step l x y) : y ∈ l := List.IsInfix.subset h (by simp)

theorem ne (h : Step l x y) (hn : l.Nodup) : x ≠ y := by
  simpa using List.IsInfix.nodup h hn

theorem rel {R : A → A → Prop} (h : Step l x y) (hr : l.IsChain R) : R x y :=
  List.isChain_pair.mp (hr.infix h)

@[simp] theorem nil : ¬ Step [] x y := by
  intro h
  exact List.not_mem_nil h.left

@[simp] theorem single {a : A} : ¬ Step [a] x y := by
  intro h
  exact h.ne (by simp) ((List.mem_singleton.mp h.left).trans (List.mem_singleton.mp h.right).symm)

@[simp] theorem rev : Step l.reverse x y ↔ Step l y x := by
  simpa [Step] using (List.reverse_infix (l₁ := [y, x]) (l₂ := l))

theorem append {s t : List A} :
    Step (s ++ t) x y ↔ Step s x y ∨ Step t x y ∨
      s.getLast? = some x ∧ t.head? = some y := by
  constructor
  · intro h
    apply h.rel
    rw [List.isChain_append]
    exact ⟨(List.isChain_isInfix s).imp (fun _ _ h => .inl h),
      (List.isChain_isInfix t).imp (fun _ _ h => .inr (.inl h)),
      fun _ hx _ hy => .inr (.inr ⟨hx,hy⟩)⟩
  · have a := List.isChain_append.mp (List.isChain_isInfix (s ++ t))
    rintro (h|h|⟨hx,hy⟩)
    · exact h.rel a.1
    · exact h.rel a.2.1
    · exact a.2.2 _ hx _ hy

theorem cons {a : A} :
    Step (a :: l) x y ↔ Step l x y ∨ a = x ∧ l.head? = some y := by
  simpa using (append (s := [a]) (t := l) (x := x) (y := y))

theorem map {f : A → B} {u v : B} :
    Step (l.map f) u v ↔ ∃ a b, Step l a b ∧ f a = u ∧ f b = v := by
  constructor
  · intro h
    apply h.rel
    rw [List.isChain_map]
    exact (List.isChain_isInfix l).imp (fun a b h => ⟨a,b,h,rfl,rfl⟩)
  · rintro ⟨a,b,h,rfl,rfl⟩
    exact List.IsInfix.map f h

end Step

/-- List the full inner row, reverse it for the next outer entry,
and continue. -/
def snake : List A → List B → List (A × B)
  | [], _ => []
  | a :: l, t => t.map (a, ·) ++ snake l t.reverse

@[simp] theorem mem_snake {a : A} {x : B} {l : List A} {t : List B} :
    (a,x) ∈ snake l t ↔ a ∈ l ∧ x ∈ t := by
  induction l generalizing t with
  | nil => simp [snake]
  | cons b l ih =>
    simp [snake, ih]
    grind

theorem nodup_snake {l : List A} {t : List B} (hl : l.Nodup) (ht : t.Nodup) :
    (snake l t).Nodup := by
  induction l generalizing t with
  | nil => simp [snake]
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp hl
    rw [snake,List.nodup_append]
    refine ⟨ht.map (fun _ _ h => (Prod.mk.inj h).2), ih hl (List.nodup_reverse.mpr ht), ?_⟩
    intro u hu v hv eq
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hu
    subst v
    exact ha (mem_snake.mp hv).1

theorem head_snake {l : List A} {t : List B} (ht : t ≠ []) {a : A} {x : B} :
    (snake l t).head? = some (a,x) ↔ l.head? = some a ∧ t.head? = some x := by
  cases l with
  | nil => simp [snake]
  | cons b l =>
    cases t with
    | nil => contradiction
    | cons y t => simp [snake]

/-- True in rows traversed backward, with zero-based indexing. -/
def backward [DecidableEq A] : List A → A → Bool
  | [], _ => false
  | a :: l, b => if a = b then false else !backward l b

/-- The only steps between rows occur at the previous row's exit.
The exit is a fixed endpoint of the original inner list for each parity. -/
theorem step_snake [DecidableEq A] {l : List A} {t : List B}
    (hl : l.Nodup) (ht : t ≠ []) (a b : A) (x y : B) :
    Step (snake l t) (a,x) (b,y) ↔
      (a ∈ l ∧ a = b ∧ (if backward l a then Step t y x else Step t x y)) ∨
      (Step l a b ∧ x = y ∧
        (if backward l a then t.head? else t.getLast?) = some x) := by
  induction l generalizing t with
  | nil => simp [snake]
  | cons h l ih =>
    obtain ⟨hn,hl⟩ := List.nodup_cons.mp hl
    have hr : t.reverse ≠ [] := by simpa
    rw [snake, Step.append, Step.map, ih hl hr, head_snake hr, List.getLast?_map,
      List.head?_reverse, List.getLast?_reverse, Step.cons]
    have no : ¬ Step l h b := fun e => hn e.left
    by_cases ha : h = a
    · subst h
      simp [backward,hn,no]
      grind
    · cases hp : backward l a <;> simp [backward,ha,Ne.symm ha,hp]

/-! A box describes a Cartesian product of ordered pairs, with an
independent relation on each axis. Empty boxes are harmless. -/

variable {r : ℕ} {I : Type}

abbrev Point (r : ℕ) (A : Type) := Fin r → A
abbrev Box (r : ℕ) (A : Type) := Fin r → A → A → Prop

def Holds (C : Box r A) (x y : Point r A) : Prop := ∀ j, C j (x j) (y j)

structure Tiles (l : List (Point r A)) (R : I → Box r A) : Prop where
  cover : ∀ x y, Step l x y ↔ ∃ i, Holds (R i) x y
  unique : ∀ {x y i j}, Holds (R i) x y → Holds (R j) x y → i = j

/-- The tuple product, adding one outer axis. -/
def extend (l : List A) (t : List (Point r A)) : List (Point (r+1) A) :=
  (snake l t).map (Fin.consEquiv (fun _ : Fin (r+1) => A))

private theorem step_equiv {f : A ≃ B} {l : List A} {x y : B} :
    Step (l.map f) x y ↔ Step l (f.symm x) (f.symm y) := by
  rw [Step.map]
  simp [← Equiv.eq_symm_apply]

theorem step_extend {l : List A} {t : List (Point r A)} {x y : Point (r+1) A} :
    Step (extend l t) x y ↔ Step (snake l t) (x 0, Fin.tail x) (y 0, Fin.tail y) :=
  step_equiv

theorem mem_extend {l : List A} {t : List (Point r A)} {x : Point (r+1) A} :
    x ∈ extend l t ↔ x 0 ∈ l ∧ Fin.tail x ∈ t := by
  rw [extend, List.mem_map]
  simp only [← Equiv.eq_symm_apply, exists_eq_right]
  exact mem_snake

theorem nodup_extend {l : List A} {t : List (Point r A)} (hl : l.Nodup) (ht : t.Nodup) :
    (extend l t).Nodup :=
  (nodup_snake hl ht).map (Fin.consEquiv _).injective

section Lift
variable [DecidableEq A]

/-- An old box and its reversal, and one boundary box per parity. -/
def liftBoxes (l : List A) (u v : Point r A) (R : I → Box r A) :
    Bool × Option I → Box (r+1) A := fun k =>
  Fin.cons (fun x y => backward l x = k.1 ∧
      match k.2 with
      | some _ => x ∈ l ∧ x = y
      | none => Step l x y)
    (fun j x y =>
      match k.2 with
      | some i => if k.1 then R i j y x else R i j x y
      | none => x = y ∧ (if k.1 then u else v) j = x)

variable {l : List A} {u v : Point r A} {R : I → Box r A}
    {x y : Point (r+1) A}

private theorem lift_some (b : Bool) (i : I) :
    Holds (liftBoxes l u v R (b,some i)) x y ↔
      backward l (x 0) = b ∧ x 0 ∈ l ∧ x 0 = y 0 ∧
        (if b then Holds (R i) (Fin.tail y) (Fin.tail x)
              else Holds (R i) (Fin.tail x) (Fin.tail y)) := by
  cases b <;> simp [Holds, Fin.forall_fin_succ, liftBoxes, Fin.tail, and_assoc]

private theorem lift_none (b : Bool) :
    Holds (liftBoxes l u v R (b,none)) x y ↔
      backward l (x 0) = b ∧ Step l (x 0) (y 0) ∧ Fin.tail x = Fin.tail y ∧
      (if b then u else v) = Fin.tail x := by
  cases b <;> simp [Holds, Fin.forall_fin_succ, liftBoxes, Fin.tail, funext_iff,
    forall_and, and_assoc]

theorem Tiles.extend {t : List (Point r A)} (h : Tiles t R)
    (hl : l.Nodup) (hu : t.head? = some u) (hv : t.getLast? = some v) :
    Tiles (extend l t) (liftBoxes l u v R) := by
  have ht : t ≠ [] := by rintro rfl; contradiction
  constructor
  · intro x y
    rw [step_extend, step_snake hl ht, hu, hv]
    constructor
    · rintro (⟨ha,hab,hi⟩ | ⟨he,hxy,hx⟩)
      · cases hp : backward l (x 0)
        · obtain ⟨i,hi⟩ := (h.cover _ _).mp (show Step t (Fin.tail x) (Fin.tail y) by
            simpa [hp] using hi)
          exact ⟨(false,some i), (lift_some _ _).mpr ⟨hp,ha,hab,hi⟩⟩
        · obtain ⟨i,hi⟩ := (h.cover _ _).mp (show Step t (Fin.tail y) (Fin.tail x) by
            simpa [hp] using hi)
          exact ⟨(true,some i), (lift_some _ _).mpr ⟨hp,ha,hab,hi⟩⟩
      · refine ⟨(backward l (x 0),none), (lift_none _).mpr ⟨rfl,he,hxy,?_⟩⟩
        split <;> rename_i e <;> simpa [e] using hx
    · rintro ⟨⟨b,_|i⟩,hxy⟩
      · obtain ⟨hp,he,eq,hx⟩ := (lift_none _).mp hxy
        refine .inr ⟨he,eq,?_⟩
        cases b <;> simpa [hp] using hx
      · obtain ⟨hp,ha,hab,hi⟩ := (lift_some _ _).mp hxy
        refine .inl ⟨ha,hab,?_⟩
        cases b <;> simp [hp,h.cover] <;> exact ⟨i,hi⟩
  · rintro x y ⟨b,_|i⟩ ⟨c,_|j⟩ h₁ h₂
    · exact Prod.ext (((lift_none _).mp h₁).1.symm.trans ((lift_none _).mp h₂).1) rfl
    · exact False.elim (((lift_none _).mp h₁).2.1.ne hl ((lift_some _ _).mp h₂).2.2.1)
    · exact False.elim (((lift_none _).mp h₂).2.1.ne hl ((lift_some _ _).mp h₁).2.2.1)
    · obtain ⟨hb,_,_,hi⟩ := (lift_some _ _).mp h₁
      obtain ⟨hc,_,_,hj⟩ := (lift_some _ _).mp h₂
      have hbc : b = c := hb.symm.trans hc
      rw [← hbc] at hj ⊢
      have hij : i = j := by cases b <;> exact h.unique hi hj
      rw [hij]

end Lift

/-- One axis advances along its list in either direction. -/
def OneMove (F : Fin r → List A) (x y : Point r A) : Prop :=
  ∃ i, (Step (F i) (x i) (y i) ∨ Step (F i) (y i) (x i)) ∧
    ∀ j, j ≠ i → x j = y j

theorem OneMove.symm {F : Fin r → List A} {x y : Point r A} (h : OneMove F x y) :
    OneMove F y x := by
  obtain ⟨i,s,e⟩ := h
  exact ⟨i,s.symm,fun j hj => (e j hj).symm⟩

/-- A Hamiltonian listing of the Cartesian product of the axis lists. -/
structure Traverses (F : Fin r → List A) (l : List (Point r A)) : Prop where
  nonempty : l ≠ []
  nodup : l.Nodup
  mem : ∀ x, x ∈ l ↔ ∀ i, x i ∈ F i
  moves : ∀ {x y}, Step l x y → OneMove F x y

theorem Traverses.extend {F : Fin (r+1) → List A} {t : List (Point r A)}
    (h : Traverses (Fin.tail F) t) (hn : F 0 ≠ []) (hd : (F 0).Nodup) :
    Traverses F (extend (F 0) t) := by
  classical
  constructor
  · have ex : ∃ a, a ∈ F 0 := List.exists_mem_of_ne_nil _ hn
    have ey : ∃ x, x ∈ t := List.exists_mem_of_ne_nil _ h.nonempty
    obtain ⟨a,ha⟩ := ex
    obtain ⟨x,hx⟩ := ey
    have hem : (Fin.cons a x : Point (r+1) A) ∈ Theory.ColorOrder.extend (F 0) t := by
      rw [mem_extend, Fin.cons_zero, Fin.tail_cons]
      exact ⟨ha,hx⟩
    exact List.ne_nil_of_mem hem
  · exact nodup_extend hd h.nodup
  · intro x
    rw [mem_extend, h.mem, Fin.forall_fin_succ]
    rfl
  · intro x y he
    rw [step_extend, step_snake hd h.nonempty] at he
    rcases he with ⟨_,h0,hi⟩ | ⟨ho,ht,_⟩
    · have hm : OneMove (Fin.tail F) (Fin.tail x) (Fin.tail y) := by
        split at hi
        · exact (h.moves hi).symm
        · exact h.moves hi
      obtain ⟨i,hs,heq⟩ := hm
      refine ⟨i.succ,hs,?_⟩
      intro j
      cases j using Fin.cases with
      | zero => exact fun _ => h0
      | succ j => exact fun hj => heq j fun eq => hj (congrArg Fin.succ eq)
    · refine ⟨0,.inl ho,?_⟩
      intro j
      cases j using Fin.cases with
      | zero => exact fun h => False.elim (h rfl)
      | succ j => exact fun _ => congrFun ht j

/-- The reflected traversal admits a disjoint directed-step partition
into at most `2^(r+1) - 2` boxes, independent of all side lengths. -/
theorem tiled_traversal (F : Fin r → List A) (hn : ∀ i, F i ≠ [])
    (hd : ∀ i, (F i).Nodup) :
    ∃ (l : List (Point r A)) (I : Type) (f : Fintype I) (R : I → Box r A),
      Traverses F l ∧ @Fintype.card I f + 2 = 2^(r+1) ∧ Tiles l R := by
  classical
  induction r with
  | zero =>
    let z : Point 0 A := Fin.elim0
    refine ⟨[z],Empty,inferInstance,Empty.elim,?_,by simp,?_⟩
    · refine ⟨by simp,by simp,?_,fun {_ _} h => (Step.single h).elim⟩
      intro x
      have hx : x = z := Subsingleton.elim _ _
      simp [hx]
    · exact ⟨fun x y => by simp,fun {_ _ i _} => nomatch i⟩
  | succ r ih =>
    obtain ⟨t,I,f,R,h,card,tiles⟩ := ih (Fin.tail F) (fun i => hn i.succ)
      (fun i => hd i.succ)
    have ne := h.nonempty
    let u := t.head ne
    let v := t.getLast ne
    refine ⟨extend (F 0) t, Bool × Option I, inferInstance,
      liftBoxes (F 0) u v R, h.extend (hn 0) (hd 0), ?_, ?_⟩
    · rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_option, Nat.pow_succ]
      omega
    · apply tiles.extend (hd 0)
      · exact List.head?_eq_some_head ne
      · exact List.getLast?_eq_getLast_of_ne_nil ne

/-! Both orientations of the first unanimous marker at every point.
The same orientation is inserted on every axis. -/

def mark (b : Bool) (x : Point r A) : Point r (Bool × A) := fun i => (b,x i)

def strip (x : Point r (Bool × A)) : Point r A := fun i => (x i).2

@[simp] theorem strip_mark (b : Bool) (x : Point r A) : strip (mark b x) = x := rfl

theorem mark_inj (hr : 0 < r) {b c : Bool} {x y : Point r A}
    (h : mark b x = mark c y) : b = c ∧ x = y :=
  ⟨congrArg Prod.fst (congrFun h ⟨0,hr⟩), congrArg strip h⟩

def marked : List (Point r A) → List (Point r (Bool × A))
  | [] => []
  | x :: l => mark false x :: mark true x :: marked l

theorem mem_marked {l : List (Point r A)} {u : Point r (Bool × A)} :
    u ∈ marked l ↔ ∃ b x, x ∈ l ∧ u = mark b x := by
  induction l with
  | nil => simp [marked]
  | cons a l ih =>
    simp only [marked, List.mem_cons, ih]
    constructor
    · rintro (rfl|rfl|⟨b,x,hx,rfl⟩)
      · exact ⟨false,a,.inl rfl,rfl⟩
      · exact ⟨true,a,.inl rfl,rfl⟩
      · exact ⟨b,x,.inr hx,rfl⟩
    · rintro ⟨b,x,hx,rfl⟩
      rcases hx with rfl|hx
      · cases b <;> simp
      · exact .inr (.inr ⟨b,x,hx,rfl⟩)

theorem nodup_marked (hr : 0 < r) {l : List (Point r A)} (hl : l.Nodup) :
    (marked l).Nodup := by
  induction l with
  | nil => simp [marked]
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp hl
    have out (b : Bool) : mark b a ∉ marked l := by
      intro h
      obtain ⟨c,x,hx,h⟩ := mem_marked.mp h
      exact ha ((mark_inj hr h).2.symm ▸ hx)
    rw [marked,List.nodup_cons,List.nodup_cons,List.mem_cons]
    refine ⟨?_,out _,ih hl⟩
    rintro (h|h)
    · exact Bool.false_ne_true (mark_inj hr h).1
    · exact out _ h

private theorem head_marked {l : List (Point r A)} {u : Point r (Bool × A)} :
    (marked l).head? = some u ↔ ∃ a, l.head? = some a ∧ u = mark false a := by
  cases l with
  | nil => simp [marked]
  | cons a l => simp [marked,eq_comm]

theorem step_marked {l : List (Point r A)} {u v : Point r (Bool × A)} :
    Step (marked l) u v ↔
      (∃ x ∈ l, u = mark false x ∧ v = mark true x) ∨
        ∃ x y, Step l x y ∧ u = mark true x ∧ v = mark false y := by
  induction l with
  | nil => simp [marked]
  | cons a l ih =>
    rw [marked, Step.cons, Step.cons, ih, head_marked]
    simp only [List.mem_cons, List.head?_cons, Option.some.injEq, Step.cons]
    constructor
    · rintro (((⟨x,hx,hu,hv⟩|⟨x,y,he,hu,hv⟩)|⟨rfl,y,hy,rfl⟩)|⟨rfl,rfl⟩)
      · exact .inl ⟨x,.inr hx,hu,hv⟩
      · exact .inr ⟨x,y,.inl he,hu,hv⟩
      · exact .inr ⟨a,y,.inr ⟨rfl,hy⟩,rfl,rfl⟩
      · exact .inl ⟨a,.inl rfl,rfl,rfl⟩
    · rintro (⟨x,hx,rfl,rfl⟩|⟨x,y,he,rfl,rfl⟩)
      · rcases hx with rfl | hx
        · exact .inr ⟨rfl,rfl⟩
        · exact .inl (.inl (.inl ⟨x,hx,rfl,rfl⟩))
      · rcases he with he | ⟨rfl,hy⟩
        · exact .inl (.inl (.inr ⟨x,y,he,rfl,rfl⟩))
        · exact .inl (.inr ⟨rfl,y,hy,rfl⟩)

/-- The extra box consists of all forward marker changes with the
axis choices held fixed. All old boxes give reverse marker changes. -/
def markBoxes (F : Fin r → List A) (R : I → Box r A) : Option I → Box r (Bool × A)
  | none => fun j a b =>
      a.1 = false ∧ b.1 = true ∧ a.2 = b.2 ∧ a.2 ∈ F j
  | some k => fun j a b =>
      a.1 = true ∧ b.1 = false ∧ R k j a.2 b.2

variable {F : Fin r → List A} {l : List (Point r A)} {R : I → Box r A}

theorem Tiles.marked (h : Tiles l R) (hr : 0 < r) (p : Traverses F l) :
    Tiles (marked l) (markBoxes F R) := by
  constructor
  · intro u v
    rw [step_marked]
    constructor
    · rintro (⟨x,hx,rfl,rfl⟩|⟨x,y,he,rfl,rfl⟩)
      · exact ⟨none,fun j => ⟨rfl,rfl,rfl,(p.mem _).mp hx j⟩⟩
      · obtain ⟨i,hi⟩ := (h.cover _ _).mp he
        exact ⟨some i,fun j => ⟨rfl,rfl,hi j⟩⟩
    · rintro ⟨_|i,hxy⟩
      · refine .inl ⟨strip u,(p.mem _).mpr fun j => (hxy j).2.2.2,?_,?_⟩
        · exact funext fun j => Prod.ext (hxy j).1 rfl
        · exact funext fun j => Prod.ext (hxy j).2.1 (hxy j).2.2.1.symm
      · refine .inr ⟨strip u,strip v,(h.cover _ _).mpr ⟨i,fun j => (hxy j).2.2⟩,?_,?_⟩
        · exact funext fun j => Prod.ext (hxy j).1 rfl
        · exact funext fun j => Prod.ext (hxy j).2.1 rfl
  · rintro u v (_|i) (_|j) ha hb
    · rfl
    · exact False.elim (Bool.false_ne_true
        ((ha ⟨0,hr⟩).1.symm.trans (hb ⟨0,hr⟩).1))
    · exact False.elim (Bool.false_ne_true
        ((hb ⟨0,hr⟩).1.symm.trans (ha ⟨0,hr⟩).1))
    · exact congrArg some (h.unique (x := strip u) (y := strip v)
        (i := i) (j := j) (fun j => (ha j).2.2) (fun j => (hb j).2.2))

/-- The group order lists precisely the two unanimous versions of the
full grid without repetition. Every step flips the marker and changes
at most one other axis along its original path. -/
structure GroupOrder (F : Fin r → List A) (L : List (Point r (Bool × A))) : Prop where
  nodup : L.Nodup
  mem : ∀ u, u ∈ L ↔ ∃ b x, (∀ j, x j ∈ F j) ∧ u = mark b x
  moves : ∀ {u v}, Step L u v →
    ∃ b x y, u = mark b x ∧ v = mark (!b) y ∧ (x = y ∨ OneMove F x y)

theorem Traverses.marked (h : Traverses F l) (hr : 0 < r) :
    GroupOrder F (marked l) := by
  refine ⟨nodup_marked hr h.nodup,?_,?_⟩
  · intro u
    simp only [mem_marked,h.mem]
  · intro u v he
    rcases step_marked.mp he with ⟨x,_,rfl,rfl⟩ | ⟨x,y,hedge,rfl,rfl⟩
    · exact ⟨false,x,x,rfl,rfl,.inl rfl⟩
    · exact ⟨true,x,y,rfl,rfl,.inr (h.moves hedge)⟩

/-- The directed steps of one group have a decomposition with at most
`2^(r+1) - 1` products, where boxes with no pairs may be discarded. -/
theorem tiled_group (hr : 0 < r) (hn : ∀ i, F i ≠ []) (hd : ∀ i, (F i).Nodup) :
    ∃ (L : List (Point r (Bool × A))) (I : Type) (f : Fintype I)
        (R : I → Box r (Bool × A)),
      GroupOrder F L ∧ @Fintype.card I f + 1 = 2^(r+1) ∧ Tiles L R := by
  obtain ⟨l,I,f,R,path,card,h⟩ := tiled_traversal F hn hd
  refine ⟨marked l,Option I,inferInstance, markBoxes F R,path.marked hr,?_,h.marked hr path⟩
  rw [Fintype.card_option]
  exact card

/-! A color satisfies the intersection test at a step precisely when
every ordered mask pair satisfies its own axis test. -/

abbrev Hits (l : List (Point r A)) (P : Box r A) :=
  {z : Point r A × Point r A // Step l z.1 z.2 ∧ Holds P z.1 z.2}

abbrev LocalHits (R : I → Box r A) (P : Box r A) (i : I) (j : Fin r) :=
  {z : A × A // R i j z.1 z.2 ∧ P j z.1 z.2}

def Tiles.assemble (h : Tiles l R) (P : Box r A) :
    (Σ i, ∀ j, LocalHits R P i j) → Hits l P
  | ⟨i,f⟩ =>
    ⟨(fun j => (f j).1.1, fun j => (f j).1.2),
      (h.cover _ _).mpr ⟨i,fun j => (f j).2.1⟩,fun j => (f j).2.2⟩

theorem Tiles.bijective (h : Tiles l R) (P : Box r A) : Function.Bijective (h.assemble P) := by
  constructor
  · rintro ⟨i,f⟩ ⟨k,g⟩ he
    have e₁ : (fun j => (f j).1.1) = fun j => (g j).1.1 :=
      congrArg (fun z : Hits l P => z.1.1) he
    have e₂ : (fun j => (f j).1.2) = fun j => (g j).1.2 :=
      congrArg (fun z : Hits l P => z.1.2) he
    have ei : i = k := by
      apply h.unique (x := fun j => (f j).1.1) (y := fun j => (f j).1.2)
      · exact fun j => (f j).2.1
      · rw [e₁,e₂]
        exact fun j => (g j).2.1
    subst k
    have ef : f = g := funext fun j =>
      Subtype.ext (Prod.ext (congrFun e₁ j) (congrFun e₂ j))
    rw [ef]
  · rintro ⟨⟨x,y⟩,he,hp⟩
    obtain ⟨i,hi⟩ := (h.cover x y).mp he
    exact ⟨⟨i,fun j => ⟨(x j,y j),hi j,hp j⟩⟩,rfl⟩

/-- Exact tabulation of the count contributed by a group to a fixed
color. Each axis can be tabulated separately. -/
theorem Tiles.count [Fintype I] (h : Tiles l R) (P : Box r A) :
    Nat.card (Hits l P) = ∑ i, ∏ j, Nat.card (LocalHits R P i j) := by
  classical
  let f (z : Hits l P) : ↥l.toFinset × ↥l.toFinset :=
    (⟨z.1.1,List.mem_toFinset.mpr z.2.1.left⟩,⟨z.1.2,List.mem_toFinset.mpr z.2.1.right⟩)
  have fin : Finite (Hits l P) := Finite.of_injective f (by
    intro z w hw
    exact Subtype.ext (Prod.ext (congrArg (fun p => p.1.val) hw)
      (congrArg (fun p => p.2.val) hw)))
  let e := Equiv.ofBijective _ (h.bijective P)
  have fs := e.finite_iff.mpr fin
  have ff (i : I) : Finite (∀ j, LocalHits R P i j) :=
    Finite.of_injective (Sigma.mk (β := fun k => ∀ j, LocalHits R P k j) i) sigma_mk_injective
  rw [← Nat.card_congr e, Nat.card_sigma]
  simp_rw [Nat.card_pi]

/-! The other corners of an ordered product step have a later first
unanimous marker, or no such marker at all. The earlier orientation
vectors are common to the group but need not be constant across axes. -/

def Unanimous (read : Fin r → A → ℕ → Bool) (x : Point r A) (j : ℕ) : Prop :=
  ∃ b, ∀ i, read i (x i) j = b

def FirstAt (read : Fin r → A → ℕ → Bool) (x : Point r A) (k : ℕ) : Prop :=
  Unanimous read x k ∧ ∀ j < k, ¬ Unanimous read x j

def corner (s : Fin r → Bool) (u v : Point r A) : Point r A :=
  fun i => if s i then u i else v i

/-- A mixed corner can only be discarded or precede the step in the
order of decreasing first agreement. This includes the step from one
suffix choice to the next, where the marker changes from true to false. -/
theorem GroupOrder.precedence {L : List (Point r (Bool × A))} (h : GroupOrder F L)
    {u v : Point r (Bool × A)} (e : Step L u v)
    (read : Fin r → Bool × A → ℕ → Bool) (pre : Fin r → ℕ → Bool) (k : ℕ)
    (earlier : ∀ i a j, j < k → read i a j = pre i j)
    (different : ∀ j < k, ¬ ∃ b, ∀ i, pre i j = b)
    (current : ∀ i a, read i a k = a.1)
    (s : Fin r → Bool) (left : ∃ i, s i = true) (right : ∃ j, s j = false) :
    FirstAt read u k ∧ FirstAt read v k ∧
      (∀ j ≤ k, ¬ Unanimous read (corner s u v) j) ∧
      (∀ j, FirstAt read (corner s u v) j → k < j) := by
  have early (w : Point r (Bool × A)) (j : ℕ) (hj : j < k) :
      ¬ Unanimous read w j := by
    rintro ⟨b,hb⟩
    exact different j hj ⟨b,fun i => (earlier i (w i) j hj).symm.trans (hb i)⟩
  obtain ⟨b,x,y,rfl,rfl,_⟩ := h.moves e
  have lost : ∀ j ≤ k, ¬ Unanimous read (corner s (mark b x) (mark (!b) y)) j := by
    intro j hj
    rcases Nat.lt_or_eq_of_le hj with lt|rfl
    · exact early _ _ lt
    rintro ⟨c,hc⟩
    obtain ⟨i,hi⟩ := left
    obtain ⟨p,hp⟩ := right
    have ha := hc i
    have hd := hc p
    simp only [current,corner,hi,hp, ite_true, Bool.false_eq_true,ite_false,mark] at ha hd
    cases b <;> simp_all
  exact ⟨⟨⟨b,fun i => current i _⟩, early _⟩,
    ⟨⟨!b,fun i => current i _⟩, early _⟩, lost,
    fun j hj => Nat.lt_of_not_ge fun hle => lost j hle hj.1⟩

/-! The reflected traversal of a fixed weight layer. Number the bits
from the least significant end, so the leading bit is inserted last. -/

open Finset

abbrev Mask := Finset ℕ

def Swap (X Y : Mask) : Prop :=
  ∃ (D : Mask) (a b : ℕ), a ≠ b ∧ a ∉ D ∧ b ∉ D ∧ X = insert a D ∧ Y = insert b D

variable {X Y : Mask} {s k : ℕ}

theorem Swap.symm (h : Swap X Y) : Swap Y X := by
  obtain ⟨D,a,b,hab,ha,hb,rfl,rfl⟩ := h
  exact ⟨D,b,a,hab.symm,hb,ha,rfl,rfl⟩

theorem Swap.add (h : Swap X Y) (hx : s ∉ X) (hy : s ∉ Y) :
    Swap (insert s X) (insert s Y) := by
  obtain ⟨D,a,b,hab,ha,hb,rfl,rfl⟩ := h
  simp only [mem_insert,not_or] at hx hy
  exact ⟨insert s D,a,b,hab,by simp [ha,Ne.symm hx.1],by simp [hb,Ne.symm hy.1],
    insert_comm _ _ _,insert_comm _ _ _⟩

def finish (s : ℕ) : ℕ → Mask
  | 0 => ∅
  | k+1 => insert (s-1) (range k)

/-- The junction joins the last word of the lower layer to a word
of the upper layer with the leading bit set. -/
theorem gray_junction (h : k+1 ≤ s) :
    Swap (finish s (k+1)) (insert s (finish s k)) := by
  cases k with
  | zero =>
    exact ⟨∅,s-1,s,by omega,by simp,by simp,by simp [finish],rfl⟩
  | succ k =>
    refine ⟨insert (s-1) (range k),k,s,by omega,?_,?_,?_,rfl⟩
    · simp [show k ≠ s-1 by omega]
    · simp [show s ≠ s-1 by omega,show ¬ s < k by omega]
    · rw [finish,range_add_one,insert_comm]

structure Gray (s k : ℕ) (l : List Mask) : Prop where
  nodup : l.Nodup
  mem : ∀ X, X ∈ l ↔ X ⊆ range s ∧ X.card = k
  start : l.head? = some (range k)
  stop : l.getLast? = some (finish s k)
  moves : ∀ {X Y}, Step l X Y → Swap X Y

namespace Gray
variable {u v : List Mask}

theorem nonempty (h : Gray s k u) : u ≠ [] := by
  intro hu
  have hs := h.start
  rw [hu] at hs
  contradiction

theorem fresh (h : Gray s k u) (hx : X ∈ u) : s ∉ X := by
  intro ha
  exact (Nat.lt_irrefl s) (mem_range.mp (((h.mem X).mp hx).1 ha))

theorem zero : Gray s 0 [∅] := by
  refine ⟨by simp,?_,by simp,by simp [finish],fun {_ _} h => (Step.single h).elim⟩
  intro X
  simp
  grind

theorem full : Gray s s [range s] := by
  refine ⟨by simp,?_,by simp,?_,fun {_ _} h => (Step.single h).elim⟩
  · intro X
    simp only [List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨Subset.rfl,card_range _⟩
    · rintro ⟨hs,hc⟩
      exact eq_of_subset_of_card_le hs (by rw [card_range,hc])
  · cases s <;> simp [finish,range_add_one]

theorem join (a : Gray s (k+1) u) (b : Gray s k v) (hk : k+1 ≤ s) :
    Gray (s+1) (k+1) (u ++ v.reverse.map (insert s)) := by
  have entry : (v.reverse.map (insert s)).head? = some (insert s (finish s k)) := by
    rw [List.head?_map, List.head?_reverse,b.stop]
    rfl
  have ne : v.reverse.map (insert s) ≠ [] := by simp [b.nonempty]
  constructor
  · rw [List.nodup_append]
    refine ⟨a.nodup, List.Nodup.map_on ?_ (List.nodup_reverse.mpr b.nodup), ?_⟩
    · intro x hx y hy he
      have h₁ := b.fresh (List.mem_reverse.mp hx)
      have h₂ := b.fresh (List.mem_reverse.mp hy)
      have eq := congrArg (fun z : Mask => z.erase s) he
      simpa [erase_insert h₁,erase_insert h₂] using eq
    · intro x hx y hy eq
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp hy
      exact a.fresh hx (eq.symm ▸ mem_insert_self s z)
  · intro x
    rw [List.mem_append,List.mem_map]
    constructor
    · rintro (hx|⟨y,hy,rfl⟩)
      · obtain ⟨hs,hc⟩ := (a.mem _).mp hx
        exact ⟨hs.trans (range_mono (Nat.le_succ s)),hc⟩
      · have hm := List.mem_reverse.mp hy
        obtain ⟨hs,hc⟩ := (b.mem _).mp hm
        rw [range_add_one,card_insert_of_notMem (b.fresh hm),hc]
        exact ⟨insert_subset_insert s hs,rfl⟩
    · rintro ⟨hs,hc⟩
      by_cases h : s ∈ x
      · refine .inr ⟨x.erase s, List.mem_reverse.mpr ((b.mem _).mpr ⟨?_,?_⟩), insert_erase h⟩
        · apply subset_range.mpr
          intro i hi
          have he := mem_erase.mp hi
          have lt := mem_range.mp (hs he.2)
          omega
        · rw [card_erase_of_mem h,hc,Nat.add_sub_cancel]
      · refine .inl ((a.mem _).mpr ⟨?_,hc⟩)
        apply subset_range.mpr
        intro i hi
        have lt := mem_range.mp (hs hi)
        have hn : i ≠ s := by rintro rfl; contradiction
        omega
  · exact (List.head?_append_of_ne_nil u a.nonempty).trans a.start
  · rw [List.getLast?_append_of_ne_nil _ ne,List.getLast?_map,List.getLast?_reverse,
      b.start,finish,Nat.add_sub_cancel]
    rfl
  · intro x y he
    rcases Step.append.mp he with he | he | ⟨hx,hy⟩
    · exact a.moves he
    · obtain ⟨x,y,hxy,rfl,rfl⟩ := Step.map.mp he
      have h := Step.rev.mp hxy
      exact (b.moves h).symm.add (b.fresh h.right) (b.fresh h.left)
    · rw [a.stop,Option.some.injEq] at hx
      rw [entry,Option.some.injEq] at hy
      rw [← hx,← hy]
      exact gray_junction hk

end Gray

/-- Every fixed-weight tail has a repetition-free one-swap traversal
with the two endpoint words required at the reflected junction. -/
theorem gray_exists (h : k ≤ s) : ∃ u, Gray s k u := by
  induction s generalizing k with
  | zero =>
    have hk : k = 0 := by omega
    subst k
    exact ⟨_,Gray.zero⟩
  | succ s ih =>
    rcases Nat.eq_or_lt_of_le h with eq | lt
    · subst k
      exact ⟨_,Gray.full⟩
    cases k with
    | zero => exact ⟨_,Gray.zero⟩
    | succ k =>
      obtain ⟨u,hu⟩ := ih (show k+1 ≤ s by omega)
      obtain ⟨v,hv⟩ := ih (show k ≤ s by omega)
      exact ⟨_,hu.join hv (by omega)⟩

/-! Append free marker pairs past the fixed-weight tail. The coordinates
here are the varying bits of an axis after relabeling. -/

/-- Pick one of the adjacent bit positions `s,s+1`. -/
def choice (s : ℕ) (b : Bool) := if b then s+1 else s

def put (s : ℕ) (z : Bool × Mask) : Mask := insert (choice s z.1) z.2

theorem choice_fresh (hx : X ⊆ range s) (b : Bool) : choice s b ∉ X := by
  intro h
  have hl := mem_range.mp (hx h)
  cases b <;> simp [choice] at hl

theorem choice_inj {b c : Bool} (he : choice s b = choice s c) : b = c := by
  cases b <;> cases c <;> simp [choice] at *

theorem put_inj {b c : Bool} (hx : X ⊆ range s) (hy : Y ⊆ range s)
    (eq : put s (b,X) = put s (c,Y)) : b = c ∧ X = Y := by
  change insert (choice s b) X = insert (choice s c) Y at eq
  have hm : choice s b ∈ insert (choice s c) Y := eq ▸ mem_insert_self _ _
  have hbc := choice_inj ((mem_insert.mp hm).resolve_right (choice_fresh hy b))
  subst c
  have he := congrArg (fun z : Mask => z.erase (choice s b)) eq
  exact ⟨rfl,by simpa [erase_insert (choice_fresh hx b),erase_insert (choice_fresh hy b)] using he⟩

/-- All words with `k` bits among the first `s` and one bit in
each of the next `m` consecutive pairs. -/
def Body (s k : ℕ) : ℕ → Mask → Prop
  | 0, X => X ⊆ range s ∧ X.card = k
  | m+1, X => ∃ b Y, Body s k m Y ∧ X = put (s+2*m) (b,Y)

variable {m : ℕ}

theorem Body.bounds (h : Body s k m X) :
    X ⊆ range (s+2*m) ∧ X.card = k + m := by
  induction m generalizing X with
  | zero => simpa [Body] using h
  | succ m ih =>
    obtain ⟨b,Y,hy,rfl⟩ := h
    obtain ⟨hs,hc⟩ := ih hy
    change insert (choice (s+2*m) b) Y ⊆ _ ∧ (insert (choice (s+2*m) b) Y).card = _
    rw [card_insert_of_notMem (choice_fresh hs b),hc]
    refine ⟨insert_subset ?_ (hs.trans (range_mono (by omega))), by omega⟩
    rw [mem_range]
    unfold choice
    split <;> omega

structure Axis (s k m : ℕ) (t : List Mask) : Prop where
  nonempty : t ≠ []
  nodup : t.Nodup
  mem : ∀ X, X ∈ t ↔ Body s k m X
  moves : ∀ {X Y}, Step t X Y → Swap X Y

theorem Axis.add {t : List Mask} (a : Axis s k m t) :
    Axis s k (m+1) ((snake [false,true] t).map (put (s+2*m))) := by
  have bound {x} (hx : x ∈ t) : x ⊆ range (s+2*m) := ((a.mem x).mp hx).bounds.1
  constructor
  · obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ a.nonempty
    exact List.ne_nil_of_mem (List.mem_map.mpr
      ⟨(false,x),mem_snake.mpr ⟨by simp,hx⟩,rfl⟩)
  · apply List.Nodup.map_on _ (nodup_snake (by simp) a.nodup)
    rintro ⟨b,x⟩ hx ⟨c,y⟩ hy eq
    have he := put_inj (bound (mem_snake.mp hx).2) (bound (mem_snake.mp hy).2) eq
    exact Prod.ext he.1 he.2
  · intro X
    rw [List.mem_map,Body]
    constructor
    · rintro ⟨⟨b,y⟩,hy,rfl⟩
      exact ⟨b,y,(a.mem y).mp (mem_snake.mp hy).2,rfl⟩
    · rintro ⟨b,y,hy,rfl⟩
      exact ⟨(b,y),mem_snake.mpr ⟨by cases b <;> simp,(a.mem y).mpr hy⟩,rfl⟩
  · intro X Y h
    obtain ⟨⟨b,x⟩,⟨c,y⟩,he,rfl,rfl⟩ := Step.map.mp h
    have hx := bound (mem_snake.mp he.left).2
    have hy := bound (mem_snake.mp he.right).2
    rw [step_snake (by simp) a.nonempty] at he
    rcases he with ⟨_,rfl,he⟩ | ⟨he,rfl,_⟩
    · have hs : Swap x y := by
        split at he
        · exact (a.moves he).symm
        · exact a.moves he
      exact hs.add (choice_fresh hx b) (choice_fresh hy b)
    · exact ⟨x,choice (s+2*m) b,choice (s+2*m) c,
        fun h => he.ne (by simp) (choice_inj h),choice_fresh hx b,choice_fresh hx c,rfl,rfl⟩

/-- A single list per axis, traversing the suffix orientations and all
fixed-weight tails together. -/
theorem axis_exists (h : k ≤ s) (m : ℕ) : ∃ t, Axis s k m t := by
  induction m with
  | zero =>
    obtain ⟨t,p⟩ := gray_exists h
    exact ⟨t,p.nonempty,p.nodup,p.mem,p.moves⟩
  | succ m ih =>
    obtain ⟨_,p⟩ := ih
    exact ⟨_,p.add⟩

theorem Swap.one (h : Swap X Y) : (X \ Y).card = 1 := by
  obtain ⟨D,a,b,hab,ha,_,rfl,rfl⟩ := h
  have he : insert a D \ insert b D = {a} := by
    ext i
    simp only [mem_sdiff,mem_insert,mem_singleton]
    grind
  rw [he,card_singleton]

theorem one_or_two {b c : Bool} (hbc : b ≠ c) (hx : X ⊆ range s) (hy : Y ⊆ range s)
    (move : X = Y ∨ Swap X Y) :
    let d := (put s (b,X) \ put s (c,Y)).card
    d = 1 ∨ d = 2 := by
  have ha := choice_fresh hx c
  have hb := choice_fresh hy b
  have hne : choice s b ≠ choice s c := fun e => hbc (choice_inj e)
  have he : put s (b,X) \ put s (c,Y) = insert (choice s b) (X \ Y) := by
    ext i
    simp only [put,mem_sdiff,mem_insert]
    grind
  have hm : choice s b ∉ X \ Y := fun h => choice_fresh hx b (mem_sdiff.mp h).1
  dsimp only
  rw [he,card_insert_of_notMem hm]
  rcases move with rfl|hs
  · simp
  · simp [hs.one]

variable {width weight : Fin r → ℕ} {axes : Fin r → List Mask}
    {L : List (Point r (Bool × Mask))} {u v : Point r (Bool × Mask)}

def masks (width : Fin r → ℕ) (m : ℕ) (x : Point r (Bool × Mask)) : Point r Mask :=
  fun i => put (width i + 2*m) (x i)

theorem GroupOrder.size (h : GroupOrder axes L)
    (a : ∀ i, Axis (width i) (weight i) m (axes i)) (hu : u ∈ L) (i : Fin r) :
    (masks width m u i).card = weight i + m + 1 := by
  obtain ⟨b,x,hx,rfl⟩ := (h.mem _).mp hu
  obtain ⟨hs,hc⟩ := ((a i).mem _ |>.mp (hx i)).bounds
  change (insert (choice (width i + 2*m) b) (x i)).card = _
  rw [card_insert_of_notMem (choice_fresh hs b),hc]

/-- The full weight on every axis is preserved. In each direction the
two masks have one or two private bits on *every* axis. -/
theorem GroupOrder.private_bits (h : GroupOrder axes L)
    (a : ∀ i, Axis (width i) (weight i) m (axes i)) (e : Step L u v) (i : Fin r) :
    let X := masks width m u i
    let Y := masks width m v i
    X.card = weight i + m + 1 ∧ Y.card = weight i + m + 1 ∧
      ((X \ Y).card = 1 ∨ (X \ Y).card = 2) ∧
      ((Y \ X).card = 1 ∨ (Y \ X).card = 2) := by
  refine ⟨h.size a e.left i,h.size a e.right i,?_⟩
  obtain ⟨b,x,y,rfl,rfl,move⟩ := h.moves e
  have inside {c : Bool} {z : Point r Mask} (hz : mark c z ∈ L) : z i ∈ axes i := by
    obtain ⟨d,w,hw,eq⟩ := (h.mem _).mp hz
    have ew : z = w := congrArg strip eq
    exact ew.symm ▸ hw i
  have hx := ((a i).mem _ |>.mp (inside e.left)).bounds.1
  have hy := ((a i).mem _ |>.mp (inside e.right)).bounds.1
  have hm : x i = y i ∨ Swap (x i) (y i) := by
    rcases move with rfl|⟨j,hj,he⟩
    · exact .inl rfl
    by_cases eq : i = j
    · subst j
      exact .inr (hj.elim (a i).moves (fun t => ((a i).moves t).symm))
    · exact .inl (he i eq)
  have diff : b ≠ !b := by cases b <;> decide
  exact ⟨one_or_two diff hx hy hm, one_or_two diff.symm hy hx (hm.imp Eq.symm Swap.symm)⟩

/-- A concrete group starting from arbitrary positive dimension, tail
widths, admissible tail weights, and a number of suffix markers. -/
theorem mask_group (hr : 0 < r) (hk : ∀ i, weight i ≤ width i) (m : ℕ) :
    ∃ (F : Fin r → List Mask) (L : List (Point r (Bool × Mask)))
        (I : Type) (f : Fintype I) (R : I → Box r (Bool × Mask)),
      (∀ i, Axis (width i) (weight i) m (F i)) ∧ GroupOrder F L ∧
        @Fintype.card I f + 1 = 2^(r+1) ∧ Tiles L R := by
  obtain ⟨F,a⟩ := Classical.axiomOfChoice fun i => axis_exists (hk i) m
  obtain ⟨L,I,f,R,p,card,t⟩ :=
    tiled_group hr (fun i => (a i).nonempty) (fun i => (a i).nodup)
  exact ⟨F,L,I,f,R,a,p,card,t⟩

def weightOf (x : Point r Mask) := ∑ i, (x i).card

/-- Triangularity of every other product term. Every axis takes
one endpoint of the step and may then delete bits. A term distinct
from both leading tuples either loses weight or is a mixed corner,
with no agreement through the group's marker. -/
theorem GroupOrder.triangular (h : GroupOrder axes L)
    (a : ∀ i, Axis (width i) (weight i) m (axes i)) (e : Step L u v)
    (read : Fin r → Bool × Mask → ℕ → Bool) (pre : Fin r → ℕ → Bool) (p : ℕ)
    (earlier : ∀ i x j, j < p → read i x j = pre i j)
    (different : ∀ j < p, ¬ ∃ b, ∀ i, pre i j = b)
    (current : ∀ i x, read i x p = x.1)
    (take : Fin r → Bool) (z : Point r Mask)
    (sub : ∀ i, z i ⊆ masks width m (corner take u v) i)
    (old : z ≠ masks width m u) (new : z ≠ masks width m v) :
    weightOf z < weightOf (masks width m u) ∨
      (weightOf z = weightOf (masks width m u) ∧
       z = masks width m (corner take u v) ∧
       ∀ j ≤ p, ¬ Unanimous read (corner take u v) j) := by
  have mass : weightOf (masks width m (corner take u v)) = weightOf (masks width m u) := by
    apply sum_congr rfl
    intro i _
    rw [h.size a e.left i]
    cases ht : take i
    · simpa [masks,corner,ht] using h.size a e.right i
    · simpa [masks,corner,ht] using h.size a e.left i
  by_cases heq : z = masks width m (corner take u v)
  · have left : ∃ i, take i = true := by
      by_contra! he
      apply new
      rw [heq]
      ext i
      simp [masks,corner,he]
    have right : ∃ i, take i = false := by
      by_contra! he
      apply old
      rw [heq]
      ext i
      simp [masks,corner,he]
    exact .inr ⟨(congrArg weightOf heq).trans mass, heq,
      (h.precedence e read pre p earlier different current take left right).2.2.1⟩
  · left
    rw [← mass]
    apply sum_lt_sum (fun i _ => card_le_card (sub i))
    obtain ⟨i,hi⟩ : ∃ i, z i ≠ masks width m (corner take u v) i := by
      by_contra! hx
      exact heq (funext hx)
    exact ⟨i,mem_univ _,card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub i,hi⟩)⟩

/-! Finite discard bounds. The two counts refer to disjoint pairs
of inspected bits and, separately, to freely chosen marker orientations
once their locations and the remaining bits have been fixed. -/

abbrev Pairs (n : ℕ) := Point n (Bool × Bool)

def eligible {n : ℕ} (x : Pairs n) : ℕ :=
  #{i | (x i).1 ≠ (x i).2}

def tooFew (n L : ℕ) : Finset (Pairs n) :=
  {x | eligible x < L}

private def factor (a : Bool × Bool) : ℕ := if a.1 = a.2 then 2 else 1

private theorem mass_pairs (n : ℕ) :
    (∑ x : Pairs n, ∏ i, factor (x i)) = 6^n := by
  have hf : ∑ p, factor p = 6 := by
    simp [Fintype.sum_prod_type,factor]
  rw [← Fintype.prod_sum (ι := Fin n) (fun _ p => factor p)]
  simp [hf]

/-- Integer form of the exponential-moment bound. Dividing by
`2^n * 4^n` gives `2^L * (3/4)^n` as a bound on the fraction discarded. -/
theorem marker_discard (n L : ℕ) : (tooFew n L).card * 2^n ≤ 2^L * 6^n := by
  have hx (x : Pairs n) (h : x ∈ tooFew n L) :
      2^n ≤ 2^L * ∏ i, factor (x i) := by
    have hl : eligible x < L := (mem_filter.mp h).2
    have hc := card_filter_add_card_filter_not (s := univ)
      (fun i => (x i).1 = (x i).2)
    simp only [card_univ,Fintype.card_fin] at hc
    simp only [eligible,Ne] at hl
    simp only [factor,prod_ite,prod_const,one_pow,mul_one,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ = ∑ _x ∈ tooFew n L, 2^n := by rw [sum_const,nsmul_eq_mul,Nat.cast_id]
    _ ≤ ∑ x ∈ tooFew n L, 2^L * ∏ i, factor (x i) := sum_le_sum hx
    _ ≤ ∑ x : Pairs n, 2^L * ∏ i, factor (x i) :=
      sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ = _ := by rw [← mul_sum,mass_pairs]

/-- Inspecting eight pairs per desired marker costs at most a
`4^(-L)` fraction of the possible inspected strings. -/
theorem eight_pairs (L : ℕ) : (tooFew (8*L) L).card * 4^L ≤ 4^(8*L) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (a := 2) (n := 8*L) (by decide))
  calc
    _ = (tooFew (8*L) L).card * 2^(8*L) * 4^L := by rw [Nat.mul_right_comm]
    _ ≤ (2^L * 6^(8*L)) * 4^L := Nat.mul_le_mul_right _ (marker_discard (8*L) L)
    _ = (2 * 6^8 * 4)^L := by rw [pow_mul,mul_pow,mul_pow]
    _ ≤ (4^8 * 2^8)^L := Nat.pow_le_pow_left (by decide) _
    _ = _ := by rw [mul_pow,pow_mul,pow_mul]

def Same (x : Point r Bool) : Prop := ∃ b, ∀ i, x i = b

abbrev Miss (r L : ℕ) :=
  {x : Fin L → Point r Bool // ∀ j, ¬ Same (x j)}

/-- Exact count of the orientation tables with no unanimous marker. -/
theorem misses (hr : 0 < r) (L : ℕ) : Nat.card (Miss r L) = (2^r-2)^L := by
  classical
  let f (b : Bool) : {x : Point r Bool // Same x} := ⟨fun _ => b,b,fun _ => rfl⟩
  have hf : Function.Bijective f := by
    constructor
    · exact fun x y h => congrArg (fun z => z.1 ⟨0,hr⟩) h
    · rintro ⟨x,b,hb⟩
      exact ⟨b,Subtype.ext (funext fun i => (hb i).symm)⟩
  have hn : Fintype.card {x : Point r Bool // Same x} = 2 := by
    rw [← Fintype.card_congr (Equiv.ofBijective _ hf), Fintype.card_bool]
  have hcard : Nat.card {x : Point r Bool // ¬ Same x} = 2^r - 2 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl,hn]
    simp [Point]
  let e : Miss r L ≃ (Fin L → {x : Point r Bool // ¬ Same x}) :=
    Equiv.subtypePiEquivPi (β := fun _ : Fin L => Point r Bool) (p := fun _ x => ¬ Same x)
  rw [Nat.card_congr e,Nat.card_fun,hcard,Nat.card_fin]


private theorem half_block (d : ℕ) (hd : 0 < d) :
    2 * (2*d-2)^d ≤ (2*d)^d := by
  let x := 2*d-2
  have h₁ : x + 2 = 2*d := by unfold x; omega
  have h₂ : x^d ≤ d * x^(d-1) * 2 := by
    calc
      _ = x^(d-1) * x := by rw [← pow_succ,Nat.sub_add_cancel hd]
      _ ≤ x^(d-1) * (d*2) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by rw [← mul_assoc,Nat.mul_comm (x^(d-1))]
  have h₃ := pow_add_mul_le_add_pow (a := x) (b := 2) (Nat.zero_le _) (Nat.zero_le _) d
  rw [Nat.cast_id,h₁] at h₃
  change 2 * x^d ≤ _
  omega

/-- Every block of `2^(r-1)` marker positions removes at least half
of all remaining tables without agreement. -/
theorem unanimous_discard (hr : 0 < r) {L b : ℕ} (hb : 2^(r-1)*b ≤ L) :
    Nat.card (Miss r L) * 2^b ≤ (2^r)^L := by
  let d := 2^(r-1)
  have hp : 2^r = 2*d := by unfold d; rw [← pow_succ',Nat.sub_add_cancel hr]
  have half : (2^r-2)^d * 2 ≤ (2^r)^d := by
    rw [hp,Nat.mul_comm]
    exact half_block d (Nat.pow_pos (by decide))
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hb
  rw [misses hr,pow_add,pow_add,Nat.mul_right_comm, pow_mul,pow_mul,← mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left half _) (Nat.pow_le_pow_left (Nat.sub_le _ _) _)

/-- For positive `h` both fractions are at most `1 / h^2`. The first
bound applies per axis. The second counts all orientation tables with
the locations fixed. In the paper the locations depend only on which
pairs have unequal bits, leaving both orientations available. -/
theorem discard_bounds (hr : 0 < r) {L b h : ℕ}
    (ha : h ≤ 2^L) (hb : h^2 ≤ 2^b) (hc : 2^(r-1)*b ≤ L) :
    (tooFew (8*L) L).card * h^2 ≤ 4^(8*L) ∧
      Nat.card (Miss r L) * h^2 ≤ (2^r)^L := by
  have hle : h^2 ≤ 4^L := by
    calc
      _ ≤ (2^L)^2 := Nat.pow_le_pow_left ha _
      _ = (2^2)^L := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
      _ = 4^L := rfl
  exact ⟨(Nat.mul_le_mul_left _ hle).trans (eight_pairs L),
    (Nat.mul_le_mul_left _ hb).trans (unanimous_discard hr hc)⟩

end Theory.ColorOrder
