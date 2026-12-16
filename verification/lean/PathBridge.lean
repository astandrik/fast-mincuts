import ConeFormula

/-! Interface to the proper path supplied by the projection theorem.
All input fields quantify only over minimum cuts splitting the terminal set.
In particular there is no destination u, assumed record answer or barrier. -/
namespace FastCuts.Trace
open Set TwoForests
noncomputable section
open Classical
variable {V : Type*} {G : Network V} {s u x y a b : V} {m : Node G s}
variable {U W A B D L H : Set V}

/-- Directed terminal separation at a given pair of path ends. -/
def Faces (D L H : Set V) : Prop := Oriented D L H

/-- Zero-based edges. The anchor projections occupy [0,p) and [q,n).
A path certificate supplies the geometric input, independently of query sides. -/
structure Path (m : Node G s) (x y a b : V) where
  n : ℕ
  p : ℕ
  q : ℕ
  nonempty : 0 < n
  prefix_le : p ≤ n
  suffix_le : q ≤ n
  l : ℕ → Set V
  r : ℕ → Set V
  sides : ∀ i, i < n → l i ⊆ cluster m ∧ r i ⊆ cluster m ∧ (l i).Nonempty ∧ (r i).Nonempty
  hit : Set V → ℕ → Prop
  unique : ∀ D, Real m D → ∀ i j, i < n → j < n → hit D i → hit D j → i = j
  ends : ∀ D, Real m D → ∀ i j, i < j → j ≤ n →
    (Faces D (l i) (r (j-1)) ↔
      Faces D (l 0) (r (n-1)) ∧ ∃ e, i ≤ e ∧ e < j ∧ hit D e)
  direction : ∀ D, Real m D → (Band m x y D ↔ Faces D (l 0) (r (n-1)))
  x_path : ∀ D, Real m D → (CanIn m a D ∧ CanOut m a D ↔ ∃ i, i < p ∧ hit D i)
  y_path : ∀ D, Real m D → (CanIn m b D ∧ CanOut m b D ↔ ∃ i, q ≤ i ∧ i < n ∧ hit D i)

namespace Path
variable (F : Path m x y a b) {i j e : ℕ}

/-- The record on a subpath. Empty or reversed intervals are false. -/
def test (u : V) (i j : ℕ) (A B : Set V) :=
  i < j ∧ Sep G s u (A ∪ F.l i) (B ∪ F.r (j-1))

def formula (u : V) :=
  let M := F.test u F.p F.q ∅ ∅
  let O := F.test u F.q F.p ∅ ∅
  let X := F.test u 0 F.p {a} ∅
  let Y := F.test u F.q F.n ∅ {b}
  M ∨ (O ∧ X ∧ Y) ∨ (¬O ∧ (X ∨ Y))

/-- The ordered edge index, if present, is unique within the path. -/
def AtEdge (D : Set V) (e : ℕ) :=
  Band m x y D ∧ e < F.n ∧ F.hit D e

theorem locate (d : Band m x y D) : ∃ e, F.AtEdge D e := by
  have v := real_of_band d
  obtain ⟨_,e,_,l,h⟩ := (F.ends D v 0 F.n F.nonempty le_rfl).mp ((F.direction D v).mp d)
  exact ⟨e,d,l,h⟩

variable [Fintype V]

theorem labels (edge : (x,y) ∈ G ∨ (y,x) ∈ G)
    (low : Lowest (name G s x) (name G s y) m) (proper : m ≠ ⊤)
    (left : Anchor m x a) (right : Anchor m y b) (t : F.AtEdge D e) :
    (CanOut m a D ↔ e < F.p) ∧ (CanIn m b D ↔ F.q ≤ e) := by
  have d := real_of_band t.1
  obtain ⟨W,w,r,i,j⟩ := t.1
  obtain ⟨aw,bw⟩ := band_anchor edge low proper left right w i j
  have ia : CanIn m a D := ⟨W,w,r,aw⟩
  have ob : CanOut m b D := ⟨W,w,r,bw⟩
  constructor
  · constructor
    · intro l
      obtain ⟨z,g,h⟩ := (F.x_path D d).mp ⟨ia,l⟩
      exact (F.unique D d z e (g.trans_le F.prefix_le) t.2.1 h t.2.2) ▸ g
    exact fun lt ↦ ((F.x_path D d).mpr ⟨e,lt,t.2.2⟩).2
  · constructor
    · intro l
      obtain ⟨z,g,k,h⟩ := (F.y_path D d).mp ⟨l,ob⟩
      exact (F.unique D d z e k t.2.1 h t.2.2) ▸ g
    exact fun le ↦ ((F.y_path D d).mpr ⟨e,le,t.2.1,t.2.2⟩).1

theorem test_iff (proper : m ≠ ⊤) (bound : j ≤ F.n) :
    F.test u i j A B ↔
      ∃ U, Optimal G s u U ∧ (∃ e, F.AtEdge (tr m U) e ∧ i ≤ e ∧ e < j) ∧ Oriented U A B := by
  unfold test
  rw [← witness_iff]
  constructor
  · rintro ⟨lt,U,opt,t⟩
    obtain ⟨l,_,⟨v,hv⟩,_⟩ := F.sides i (lt.trans_le bound)
    obtain ⟨_,r,_,w,hw⟩ := F.sides (j-1) (by omega)
    have spl : Splits m U :=
      ⟨⟨v,l hv,t.1 (.inr hv)⟩,w,r hw,t.2 w (.inr hw)⟩
    obtain ⟨Z,z,eq,_⟩ := restrict_cut proper opt spl
    have real : Real m (tr m U) := ⟨Z,z,eq⟩
    have f : Faces (tr m U) (F.l i) (F.r (j-1)) :=
      ⟨fun _ g ↦ ⟨l g,t.1 (.inr g)⟩,fun _ g b ↦ t.2 _ (.inr g) b.2⟩
    obtain ⟨o,e,b1,b2,k⟩ := (F.ends _ real i j lt bound).mp f
    exact ⟨U,opt,⟨e,⟨(F.direction _ real).mpr o,b2.trans_le bound,k⟩,b1,b2⟩,
      fun _ g ↦ t.1 (.inl g),fun _ g ↦ t.2 _ (.inl g)⟩
  · rintro ⟨U,opt,⟨e,t,b1,b2⟩,o⟩
    have lt := b1.trans_lt b2
    have real := real_of_band t.1
    have f := (F.ends _ real i j lt bound).mpr
      ⟨(F.direction _ real).mp t.1,e,b1,b2,t.2.2⟩
    have s0 := (F.sides (j-1) (by omega)).2.1
    exact ⟨lt,U,opt,fun _ z ↦ z.elim (fun q ↦ o.1 q) (fun q ↦ (f.1 q).2),
      fun v z ↦ z.elim (o.2 v) (fun q r ↦ f.2 v q ⟨s0 q,r⟩)⟩

theorem agree {P : Set V → Prop} (edge : (x,y) ∈ G ∨ (y,x) ∈ G) (proper : m ≠ ⊤)
    (bound : j ≤ F.n) (interval : Interval m x y P)
    (same : ∀ D e, F.AtEdge D e → (P D ↔ i ≤ e ∧ e < j)) :
    Ask m u P A B ↔ F.test u i j A B := by
  rw [ask_iff edge proper interval,F.test_iff proper bound]
  constructor
  · rintro ⟨U,o,p,t⟩
    obtain ⟨e,k⟩ := F.locate (interval.1 _ p)
    exact ⟨U,o,⟨e,k,(same _ _ k).mp p⟩,t⟩
  rintro ⟨U,o,⟨e,k,i1,i2⟩,t⟩
  exact ⟨U,o,(same _ _ k).mpr ⟨i1,i2⟩,t⟩

/-- Literal subpaths match the trace-only decision for all four predicates. -/
theorem criterion (edge : (x,y) ∈ G ∨ (y,x) ∈ G)
    (low : Lowest (name G s x) (name G s y) m) (proper : m ≠ ⊤)
    (left : Anchor m x a) (right : Anchor m y b) (above : m ≤ name G s u) :
    SplitQuery m u x y ↔ F.formula u := by
  have desc {D e} (k : F.AtEdge D e) := F.labels edge low proper left right k
  have g : Ask m u (Gap m x y a b) ∅ ∅ ↔ F.test u F.p F.q ∅ ∅ := by
    apply F.agree edge proper F.suffix_le (gap_int proper)
    intro D e k
    rw [Gap,iff_true_intro k.1,(desc k).1,(desc k).2]
    simp
  have o : Ask m u (Common m x y a b) ∅ ∅ ↔ F.test u F.q F.p ∅ ∅ := by
    apply F.agree edge proper F.prefix_le (common_int proper)
    intro D e k
    rw [Common,iff_true_intro k.1,(desc k).1,(desc k).2]
    simp [and_comm]
  have l : Ask m u (Left m x y a) {a} ∅ ↔ F.test u 0 F.p {a} ∅ := by
    apply F.agree edge proper F.prefix_le (left_int proper)
    intro D e k
    rw [Left,iff_true_intro k.1,(desc k).1]
    simp
  have r : Ask m u (Right m x y b) ∅ {b} ↔ F.test u F.q F.n ∅ {b} := by
    apply F.agree edge proper le_rfl (right_int proper)
    intro D e k
    rw [Right,iff_true_intro k.1,(desc k).2]
    simp [k.2.1]
  rw [split_formula edge low proper left right above]
  unfold Formula formula
  dsimp only
  rw [g,o,l,r]

end Path
end
end FastCuts.Trace

#print axioms FastCuts.Trace.Path.labels
#print axioms FastCuts.Trace.Path.test_iff
#print axioms FastCuts.Trace.Path.criterion
