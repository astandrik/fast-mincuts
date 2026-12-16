import WidthForest

namespace TwoForests

variable {V : Type*} [PartialOrder V]


open Relation

variable {x y z : V} {r : V → V → Prop}

theorem Parents.path_le (h : Parents r) (a : ReflTransGen r x y) : x ≤ y := by
  induction a with
  | refl => exact le_rfl
  | tail _ e ih => exact ih.trans (h.1 e).1.le

theorem Parents.chain (h : Parents r) (a : ReflTransGen r x y) (b : ReflTransGen r x z) :
    y ≤ z ∨ z ≤ y := by
  induction a using ReflTransGen.head_induction_on with
  | refl => exact .inl (h.path_le b)
  | @head u v e path ih =>
    rcases b.cases_head with rfl | ⟨w,ew,hz⟩
    · exact .inr ((h.1 e).1.le.trans (h.path_le path))
    obtain rfl := h.2 e ew
    exact ih hz

theorem necessary (f : Bool → V → V → Prop) (hf : ∀ b, Parents (f b))
    (h : Represents f) : LocalTwo V := by
  intro x a b c xa xb xc ab ac bc
  obtain ⟨i,ai⟩ := (h _ _).mp xa
  obtain ⟨j,bj⟩ := (h _ _).mp xb
  obtain ⟨k,ck⟩ := (h _ _).mp xc
  have diff : ∀ {u v l t}, ReflTransGen (f l) x u → ReflTransGen (f t) x v →
      Apart u v → l ≠ t := by
    rintro u v l t hu hv ap rfl
    exact ((hf l).chain hu hv).elim ap.1 ap.2
  exact diff bj ck bc (colors_equal (diff bj ai ab.rev) (diff ck ai ac.rev))

/-- A purely order-theoretic statement. Each colour uses only covers,
    with at most one outgoing edge per vertex in the child-to-parent direction. -/
theorem two_forests [Fintype V] :
    LocalTwo V ↔ ∃ f : Bool → V → V → Prop, (∀ b, Parents (f b)) ∧ Represents f := by
  constructor
  · intro h
    obtain ⟨d⟩ := painting_exists (somePriority V) h
    exact ⟨Edge d, parents d, representation d⟩
  · rintro ⟨f,hf,rep⟩
    exact necessary f hf rep

/-- The input arcs go down. Reachability, including length zero, gives the order. -/
def Induces (arc : V → V → Prop) : Prop :=
  ∀ x y, x ≤ y ↔ ReflTransGen arc y x

variable {arc : V → V → Prop}

theorem cover_is_arc (ind : Induces arc) (h : x ⋖ y) : arc y x := by
  have path := (ind x y).mp h.1.le
  induction path with
  | refl => exact (h.1.ne rfl).elim
  | @tail z u toz e ih =>
    have zy := (ind _ _).mpr toz
    have uz := (ind _ _).mpr (.single e)
    rcases uz.eq_or_lt with rfl | lt
    · exact ih h
    obtain rfl := zy.eq_or_lt.resolve_right (h.2 lt)
    exact e

/-- Graph version. In particular each of the two forests lies in the original
    DAG with its edges reversed, and a path never changes colour. -/
theorem dag_two_forests [Fintype V] (ind : Induces arc) :
    LocalTwo V ↔ ∃ f : Bool → V → V → Prop, (∀ b, Parents (f b)) ∧
      (∀ b x y, f b x y → arc y x) ∧
      ∀ x y, ReflTransGen arc y x ↔ ∃ b, ReflTransGen (f b) x y := by
  constructor
  · intro h
    obtain ⟨f,hf,rep⟩ := two_forests.mp h
    exact ⟨f,hf,fun b _ _ e => cover_is_arc ind ((hf b).1 e),
      fun x y => (ind x y).symm.trans (rep x y)⟩
  · rintro ⟨f,hf,_,rep⟩
    exact necessary f hf fun x y => (ind x y).trans (rep x y)

#print axioms TwoForests.dag_two_forests
#print axioms TwoForests.On.suffix
#print axioms TwoForests.path_iff

end TwoForests
