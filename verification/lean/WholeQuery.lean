import AnchorQuery

/-! The nonsplitting rule. The input to the strict-order case is one
    feasible oriented whole-cluster minimum; the tie case receives the
    equality of the two anchor profiles on the whole-cluster minima. -/
namespace FastCuts
open Set TwoForests
variable {V : Type*} [Fintype V] {E : Network V} {s x y u a b : V}
variable {m : Node E s} {A B : Set V}

def Unsplit (m : Node E s) (u x y : V) : Prop :=
  ∃ C, Optimal E s u C ∧ cluster m ⊆ C ∧ crosses C x y

theorem Whole.convert
    (low : Lowest (name E s x) (name E s y) m) (pr : m ≠ ⊤)
    (left : Anchor m x a) (right : Anchor m y b)
    (wa : Whole m A) (ia : a ∈ A) (ib : b ∉ A) :
    ∃ C, Whole m C ∧ x ∈ C ∧ y ∉ C := by
  obtain ⟨z,hz⟩ := in_cluster m
  have up : m ≤ name E s z := (show name E s z = m from hz).ge
  obtain ⟨C,best,xc,yc,eq,keep⟩ := convert_side (optimal_min (wa.optimal_for pr hz)) ia ib
    (as_region low up left right) (as_region low.rev up right left)
  have incl : cluster m ⊆ C := by
    intro v h
    have r : v ∈ cluster m ∩ A := ⟨h,wa.1 h⟩
    rw [← eq] at r
    exact r.2
  have ns := (best.1.resolve_left (fun e => e.2 (keep.mpr (wa.1 hz)))).2
  have c := min_from_optimal best ns
  have t := cluster_min pr hz
  exact ⟨C,⟨incl,ns,le_antisymm (c.2.2 _ t.1 t.2.1) (t.2.2 _ c.1 c.2.1)⟩,xc,yc⟩

theorem Whole.no_reverse (edge : (x,y) ∈ E ∨ (y,x) ∈ E)
    (low : Lowest (name E s x) (name E s y) m) (pr : m ≠ ⊤)
    (left : Anchor m x a) (right : Anchor m y b)
    (wa : Whole m A) (ia : a ∈ A) (ib : b ∉ A)
    (wb : Whole m B) (nb : a ∉ B) (yb : b ∈ B) : False := by
  obtain ⟨U,f,l,r⟩ := Whole.convert low pr left right wa ia ib
  obtain ⟨Z,g,k,j⟩ := Whole.convert low.rev pr right left wb yb nb
  obtain ⟨z,hz⟩ := in_cluster m
  have a0 := (f.optimal_for pr hz).2.2 (U ∩ Z) ⟨f.1 hz,g.1 hz⟩ (fun t => f.2.1 t.1)
  have b0 := (g.optimal_for pr hz).2.2 (U ∪ Z) (.inl (f.1 hz))
    (fun t => t.elim f.2.1 g.2.1)
  have bound := strict_cross edge l r j k
  omega

theorem lift_whole (edge : (x,y) ∈ E ∨ (y,x) ∈ E)
    (low : Lowest (name E s x) (name E s y) m) (pr : m ≠ ⊤)
    (left : Anchor m x a) (right : Anchor m y b) (above : m ≤ name E s u)
    (w : Unsplit m u x y) :
    ∃ C D, Optimal E s u C ∧ cluster m ⊆ C ∧ Whole m D ∧
      (a ∈ C ↔ a ∈ D) ∧ (b ∈ C ↔ b ∈ D) ∧ crosses C a b := by
  obtain ⟨C,o,t,e⟩ := w
  have z := restrict_whole pr above o t
  have ia : a ∈ m.val := member_down.mpr (left.between low.1).2
  have ib : b ∈ m.val := member_down.mpr (right.between low.2.1).2
  have p := as_region low above left right
  have q := as_region low.rev above right left
  refine ⟨C,_,o,t,z,⟨fun h => ⟨h,ia⟩,fun h => h.1⟩,⟨fun h => ⟨h,ib⟩,fun h => h.1⟩,?_⟩
  exact e.elim (fun h => .inl (forced edge o h.1 h.2 p q))
    (fun h => .inr (forced edge.symm o h.1 h.2 q p))

/-- If the whole-cluster order cannot distinguish the anchors, this
    branch answers false. This hypothesis differs from terminal equivalence. -/
theorem whole_tie (edge : (x,y) ∈ E ∨ (y,x) ∈ E)
    (low : Lowest (name E s x) (name E s y) m) (pr : m ≠ ⊤)
    (left : Anchor m x a) (right : Anchor m y b) (above : m ≤ name E s u)
    (equal : ∀ D, Whole m D → (a ∈ D ↔ b ∈ D)) : ¬Unsplit m u x y := by
  intro e
  obtain ⟨_,_,_,_,w,r,t,h⟩ := lift_whole edge low pr left right above e
  have eq := r.trans ((equal _ w).trans t.symm)
  exact h.elim (fun z => z.2 (eq.mp z.1)) (fun z => z.2 (eq.mpr z.1))

/-- A single oriented witness in the rank order suffices. -/
theorem whole_rule (edge : (x,y) ∈ E ∨ (y,x) ∈ E)
    (low : Lowest (name E s x) (name E s y) m) (pr : m ≠ ⊤)
    (left : Anchor m x a) (right : Anchor m y b) (above : m ≤ name E s u)
    (wa : Whole m A) (ia : a ∈ A) (ib : b ∉ A) :
    Unsplit m u x y ↔ Sep E s u (cluster m) {b} := by
  rw [← witness_iff]
  constructor
  · intro e
    obtain ⟨C,D,o,t,w,r,h,v⟩ := lift_whole edge low pr left right above e
    rcases v with z|z
    · exact ⟨C,o,t,by simpa using z.2⟩
    have no : a ∉ D := fun k => z.2 (r.mpr k)
    exact (Whole.no_reverse edge low pr left right wa ia ib w no (h.mp z.1)).elim
  · rintro ⟨C,o,t,k⟩
    have nc : b ∉ C := k b rfl
    have opt := (Whole.merge pr above wa o t).1
    obtain ⟨D,r,h,g,j,_⟩ := convert_side opt (.inr ia) (fun z => z.elim nc ib)
      (as_region low above left right) (as_region low.rev above right left)
    refine ⟨D,r,?_,.inl ⟨h,g⟩⟩
    intro v hv
    have m0 : v ∈ cluster m ∩ (C ∪ A) := ⟨hv,.inl (t hv)⟩
    rw [← j] at m0
    exact m0.2

#print axioms FastCuts.whole_tie
#print axioms FastCuts.whole_rule
end FastCuts
