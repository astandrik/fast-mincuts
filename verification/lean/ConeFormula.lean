import SplitQuery
import WholeQuery

/-! From the original edge list to the two branches of a query.
A node is a non-source lowest common ancestor, and the destination is in its cone.
The slots of the records are specified by graph cuts, before the space analysis. -/
namespace FastCuts.Trace
open Set TwoForests
noncomputable section
open Classical
variable {V : Type*} {G : Network V} {s u x y a b : V} {m : Node G s}
variable {U W A B D L H : Set V}

theorem gap_lifts [Fintype V] (proper : m ≠ ⊤)
    (ax : a ∈ m.val) (by' : b ∈ m.val) (o : Optimal G s u U) (d : Band m x y (tr m U)) :
    (¬CanOut m a (tr m U) → a ∈ U) ∧ (¬CanIn m b (tr m U) → b ∉ U) := by
  obtain ⟨D,t,e,_⟩ := d
  obtain ⟨W,w,l,g⟩ := restrict_cut proper o (split_transport e.symm t.1)
  exact ⟨fun no ↦ Classical.byContradiction fun p ↦ no ⟨W,w,l,fun i ↦ p ((g a ax).mp i)⟩,
    fun no p ↦ no ⟨W,w,l,(g b by').mpr p⟩⟩

variable [Fintype V]

theorem gap_suffices (edge : (x,y) ∈ G ∨ (y,x) ∈ G)
    (proper : m ≠ ⊤) (ax : a ∈ m.val) (by' : b ∈ m.val)
    (gap : Ask m u (Gap m x y a b) ∅ ∅) : Ask m u (Band m x y) {a} {b} := by
  obtain ⟨U,o,⟨p,n,g⟩,_⟩ := (ask_iff edge proper (gap_int proper)).mp gap
  obtain ⟨l,r⟩ := gap_lifts proper ax by' o p
  exact (ask_iff edge proper (all_int proper)).mpr
    ⟨U,o,p,by simpa [Oriented] using And.intro (l n) (r g)⟩

theorem no_common (edge : (x,y) ∈ G ∨ (y,x) ∈ G)
    (proper : m ≠ ⊤) (ax : a ∈ m.val) (by' : b ∈ m.val)
    (no : ¬ Ask m u (Common m x y a b) ∅ ∅) :
    Ask m u (Band m x y) {a} {b} ↔ Ask m u (Gap m x y a b) ∅ ∅ ∨
      Ask m u (Left m x y a) {a} ∅ ∨ Ask m u (Right m x y b) ∅ {b} := by
  have disj : ∀ U, Optimal G s u U → Band m x y (tr m U) →
      CanOut m a (tr m U) → ¬CanIn m b (tr m U) :=
    fun U o d l r ↦ no ((ask_iff edge proper (common_int proper)).mpr
      ⟨U,o,⟨d,l,r⟩,by simp [Oriented]⟩)
  constructor
  · rintro ok
    obtain ⟨U,o,d,g⟩ := (ask_iff edge proper (all_int proper)).mp ok
    by_cases l : CanOut m a (tr m U)
    · exact .inr (.inl ((ask_iff edge proper (left_int proper)).mpr
        ⟨U,o,⟨d,l⟩,g.1,by simp⟩))
    by_cases r : CanIn m b (tr m U)
    · exact .inr (.inr ((ask_iff edge proper (right_int proper)).mpr
        ⟨U,o,⟨d,r⟩,empty_subset _,g.2⟩))
    exact .inl ((ask_iff edge proper (gap_int proper)).mpr
      ⟨U,o,⟨d,l,r⟩,by simp [Oriented]⟩)
  · rintro (gap|xc|yc)
    · exact gap_suffices edge proper ax by' gap
    · obtain ⟨U,o,⟨d,l⟩,g⟩ := (ask_iff edge proper (left_int proper)).mp xc
      have out := (gap_lifts proper ax by' o d).2 (disj U o d l)
      exact (ask_iff edge proper (all_int proper)).mpr
        ⟨U,o,d,g.1,by simpa using out⟩
    · obtain ⟨U,o,⟨d,r⟩,g⟩ := (ask_iff edge proper (right_int proper)).mp yc
      have ins := (gap_lifts proper ax by' o d).1 fun k ↦ disj U o d k r
      exact (ask_iff edge proper (all_int proper)).mpr
        ⟨U,o,d,by simpa using ins,g.2⟩

/-- Four records suffice even when the band is empty or an anchor is a point. -/
theorem split_formula (edge : (x,y) ∈ G ∨ (y,x) ∈ G)
    (low : Lowest (name G s x) (name G s y) m) (proper : m ≠ ⊤)
    (left : Anchor m x a) (right : Anchor m y b) (above : m ≤ name G s u) :
    SplitQuery m u x y ↔ Formula m u x y a b := by
  have ax : a ∈ m.val := member_down.mpr (left.between low.1).2
  have by' : b ∈ m.val := member_down.mpr (right.between low.2.1).2
  rw [aligned edge low proper left right above]
  unfold Formula
  dsimp only
  by_cases hit : Ask m u (Common m x y a b) ∅ ∅
  · have eq := in_common edge low proper left right above hit
    exact ⟨fun h ↦ .inr (.inl ⟨hit,eq.mp h⟩),fun h ↦ h.elim
      (gap_suffices edge proper ax by') (fun z ↦ z.elim
        (fun k ↦ eq.mpr k.2) (fun k ↦ (k.1 hit).elim))⟩
  simpa only [hit,false_and,not_false_eq_true,true_and,false_or]
    using no_common edge proper ax by' hit

/-- A comparison of two whole-side profiles. -/
def Earlier (m : Node G s) (a b : V) := ∃ Z, Whole m Z ∧ a ∈ Z ∧ b ∉ Z

def WholeTest (m : Node G s) (u a b : V) :=
  (Earlier m a b ∧ Sep G s u (cluster m) {b}) ∨
  (Earlier m b a ∧ Sep G s u (cluster m) {a})

theorem whole_test (edge : (x,y) ∈ G ∨ (y,x) ∈ G)
    (low : Lowest (name G s x) (name G s y) m) (proper : m ≠ ⊤)
    (left : Anchor m x a) (right : Anchor m y b) (above : m ≤ name G s u) :
    Unsplit m u x y ↔ WholeTest m u a b := by
  have symm : Unsplit m u x y ↔ Unsplit m u y x := by
    constructor <;> rintro ⟨U,o,g,c⟩ <;> exact ⟨U,o,g,c.symm⟩
  constructor
  · intro q
    by_cases l : Earlier m a b
    · obtain ⟨Z,z,i,j⟩ := l
      exact .inl ⟨⟨Z,z,i,j⟩,(whole_rule edge low proper left right above z i j).mp q⟩
    by_cases r : Earlier m b a
    · obtain ⟨Z,z,i,j⟩ := r
      exact .inr ⟨⟨Z,z,i,j⟩,
        (whole_rule edge.symm low.rev proper right left above z i j).mp (symm.mp q)⟩
    have tie : ∀ Z, Whole m Z → (a ∈ Z ↔ b ∈ Z) :=
      fun Z z ↦ ⟨fun i ↦ Classical.byContradiction fun j ↦ l ⟨Z,z,i,j⟩,
        fun i ↦ Classical.byContradiction fun j ↦ r ⟨Z,z,i,j⟩⟩
    exact (whole_tie edge low proper left right above tie q).elim
  · rintro (⟨⟨Z,z,i,j⟩,k⟩|⟨⟨Z,z,i,j⟩,k⟩)
    · exact (whole_rule edge low proper left right above z i j).mpr k
    exact symm.mpr ((whole_rule edge.symm low.rev proper right left above z i j).mpr k)

def Query (m : Node G s) (u x y a b : V) := Formula m u x y a b ∨ WholeTest m u a b

theorem both_cases (edge : (x,y) ∈ G ∨ (y,x) ∈ G)
    (low : Lowest (name G s x) (name G s y) m) (proper : m ≠ ⊤)
    (left : Anchor m x a) (right : Anchor m y b) (above : m ≤ name G s u) :
    (∃ U, MinSide G s u U ∧ crosses U x y) ↔ Query m u x y a b := by
  unfold Query
  rw [← split_formula edge low proper left right above,
    ← whole_test edge low proper left right above]
  have flip : ∀ Z, crosses Z x y → crosses Zᶜ x y := by
    rintro Z (⟨i,j⟩|⟨i,j⟩)
    · exact .inr ⟨j,fun k ↦ k i⟩
    exact .inl ⟨j,fun k ↦ k i⟩
  constructor
  · rintro ⟨Z,o,c⟩
    by_cases keep : cluster m ⊆ Z
    · exact .inr ⟨Z,optimal_min o,keep,c⟩
    by_cases keep' : cluster m ⊆ Zᶜ
    · exact .inr ⟨Zᶜ,optimal_flip (optimal_min o),keep',flip Z c⟩
    obtain ⟨i,hi,zi⟩ := Set.not_subset.mp keep
    obtain ⟨j,hj,zj⟩ := Set.not_subset.mp keep'
    exact .inl ⟨Z,optimal_min o,⟨⟨j,hj,not_not.mp zj⟩,i,hi,zi⟩,c⟩
  · intro h
    obtain ⟨Z,o,c⟩ : ∃ Z, Optimal G s u Z ∧ crosses Z x y := by
      rcases h with ⟨Z,o,_,c⟩|⟨Z,o,_,c⟩ <;> exact ⟨Z,o,c⟩
    by_cases z : s ∈ Z
    · exact ⟨Zᶜ,min_from_optimal (optimal_flip o) (fun g ↦ g z),flip Z c⟩
    exact ⟨Z,min_from_optimal o z,c⟩

/-- Removing one copy, with no geometric certificate and no assumed equality of cut values. -/
theorem delete_cone {r t : ℕ} {M : Node ((x,y)::G) s}
    (before : Value ((x,y)::G) s u r) (after : Value G s u t)
    (low : Lowest (name ((x,y)::G) s x) (name ((x,y)::G) s y) M) (proper : M ≠ ⊤)
    (left : Anchor M x a) (right : Anchor M y b) (above : M ≤ name ((x,y)::G) s u) :
    t < r ↔ Query M u x y a b := by
  rw [removal before after]
  exact both_cases (.inl List.mem_cons_self) low proper left right above

end
end FastCuts.Trace

#print axioms FastCuts.Trace.split_formula
#print axioms FastCuts.Trace.whole_test
#print axioms FastCuts.Trace.both_cases
#print axioms FastCuts.Trace.delete_cone
