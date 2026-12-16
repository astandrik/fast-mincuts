import CutTraces

/-! The splitting query can use intervals of terminal traces. This module proves
the interval property for the whole band, each anchor and both middle regions. -/

namespace FastCuts.Trace
open Set TwoForests
noncomputable section
open Classical
variable {V : Type*} {G : Network V} {s u x y a b : V} {m : Node G s}
variable {U W A B D L H : Set V}

/-- In the directed band, the left anchor can also occur on the right. -/
def CanOut (m : Node G s) (a : V) (D : Set V) : Prop :=
  ∃ W, Terminal m W ∧ tr m W = D ∧ a ∉ W

/-- In the directed band, the right anchor can also occur on the left. -/
def CanIn (m : Node G s) (b : V) (D : Set V) : Prop :=
  ∃ W, Terminal m W ∧ tr m W = D ∧ b ∈ W

def Left (m : Node G s) (x y a : V) (D : Set V) :=
  Band m x y D ∧ CanOut m a D

def Right (m : Node G s) (x y b : V) (D : Set V) :=
  Band m x y D ∧ CanIn m b D

def Gap (m : Node G s) (x y a b : V) (D : Set V) :=
  Band m x y D ∧ ¬CanOut m a D ∧ ¬CanIn m b D

def Common (m : Node G s) (x y a b : V) (D : Set V) :=
  Band m x y D ∧ CanOut m a D ∧ CanIn m b D

/-- Convexity is relative to terminal traces that actually occur. -/
def Interval (m : Node G s) (x y : V) (P : Set V → Prop) :=
  (∀ D, P D → Band m x y D) ∧
  ∀ L H D, P L → P H → Real m D → L ⊆ D → D ⊆ H → P D

variable [Fintype V]

/-- The two new sides stay minimum and have the prescribed traces. -/
theorem uncross (proper : m ≠ ⊤) (p : Terminal m A) (q : Terminal m B)
    (t : tr m A ⊆ tr m B) :
    (Terminal m (A ∩ B) ∧ tr m (A ∩ B) = tr m A) ∧
    (Terminal m (A ∪ B) ∧ tr m (A ∪ B) = tr m B) := by
  have e : tr m (A ∩ B) = tr m A := by
    ext z
    exact ⟨fun i ↦ ⟨i.1,i.2.1⟩,fun i ↦ ⟨i.1,i.2,(t i).2⟩⟩
  have f : tr m (A ∪ B) = tr m B := by
    ext z
    constructor
    · rintro ⟨i,l|r⟩
      · exact t ⟨i,l⟩
      · exact ⟨i,r⟩
    exact fun i ↦ ⟨i.1,.inr i.2⟩
  have i := split_transport e p.1
  have j := split_transport f q.1
  have hi := split_lower proper i
  have hj := split_lower proper j
  have k := (inequalities G A B).1
  rw [p.2,q.2] at k
  exact ⟨⟨⟨i,by omega⟩,e⟩,⟨⟨j,by omega⟩,f⟩⟩

/-- The band has no holes among realized traces. Intersect with the high
witness to exclude y, then unite with the low witness to include x. -/
theorem band_between (proper : m ≠ ⊤) (l : Band m x y L) (r : Band m x y H)
    (d : Real m D) (lo : L ⊆ D) (hi : D ⊆ H) : Band m x y D := by
  obtain ⟨A,p,rfl,xa,ya⟩ := l
  obtain ⟨B,q,rfl,_,yb⟩ := r
  obtain ⟨W,z,rfl⟩ := d
  obtain ⟨i,e⟩ := (uncross proper z q hi).1
  obtain ⟨j,f⟩ := (uncross proper p i (show tr m A ⊆ tr m (W ∩ B) by rw [e]; exact lo)).2
  exact ⟨_,j,f.trans e,.inl xa,fun t ↦ t.elim ya (fun g ↦ yb g.2)⟩

theorem out_down (proper : m ≠ ⊤) (v : CanOut m a H)
    (d : Real m D) (hi : D ⊆ H) : CanOut m a D := by
  obtain ⟨B,q,rfl,ab⟩ := v
  obtain ⟨W,z,rfl⟩ := d
  obtain ⟨i,e⟩ := (uncross proper z q hi).1
  exact ⟨_,i,e,fun g ↦ ab g.2⟩

theorem in_up (proper : m ≠ ⊤) (v : CanIn m b L)
    (d : Real m D) (lo : L ⊆ D) : CanIn m b D := by
  obtain ⟨A,p,rfl,ba⟩ := v
  obtain ⟨W,z,rfl⟩ := d
  obtain ⟨i,e⟩ := (uncross proper p z lo).2
  exact ⟨_,i,e,.inl ba⟩

theorem all_int (proper : m ≠ ⊤) : Interval m x y (Band m x y) :=
  ⟨fun _ t ↦ t,fun _ _ _ p q ↦ band_between proper p q⟩

theorem left_int (proper : m ≠ ⊤) : Interval m x y (Left m x y a) :=
  ⟨fun _ t ↦ t.1,fun _ _ _ p q z g h ↦
    ⟨band_between proper p.1 q.1 z g h,out_down proper q.2 z h⟩⟩

theorem right_int (proper : m ≠ ⊤) : Interval m x y (Right m x y b) :=
  ⟨fun _ t ↦ t.1,fun _ _ _ p q z g h ↦
    ⟨band_between proper p.1 q.1 z g h,in_up proper p.2 z g⟩⟩

theorem gap_int (proper : m ≠ ⊤) : Interval m x y (Gap m x y a b) :=
  ⟨fun _ t ↦ t.1,fun _ _ _ p q z g h ↦
    ⟨band_between proper p.1 q.1 z g h,
      fun k ↦ p.2.1 (out_down proper k (real_of_band p.1) g),
      fun k ↦ q.2.2 (in_up proper k (real_of_band q.1) h)⟩⟩

theorem common_int (proper : m ≠ ⊤) : Interval m x y (Common m x y a b) :=
  ⟨fun _ t ↦ t.1,fun _ _ _ p q z g h ↦
    ⟨band_between proper p.1 q.1 z g h,out_down proper q.2.1 z h,in_up proper p.2.2 z g⟩⟩

end
end FastCuts.Trace

#print axioms FastCuts.Trace.uncross
#print axioms FastCuts.Trace.band_between
#print axioms FastCuts.Trace.gap_int
#print axioms FastCuts.Trace.common_int
