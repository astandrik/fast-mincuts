import CutCone
import AnchorMove
import LCAIndex

namespace FastCuts

open Set TwoForests
variable {V : Type*} [Fintype V] {E : Network V} {s x y u a b : V}
variable {m : Node E s}

/-- An endpoint itself, or any name above it and strictly below the LCA. -/
def Anchor (m : Node E s) (x a : V) : Prop :=
  a = x ∨ (name E s x ≤ name E s a ∧ name E s a < m)

def cluster (m : Node E s) := {v | name E s v = m}

omit [Fintype V] in
theorem Anchor.between (h : Anchor m x a) (l : name E s x ≤ m) :
    name E s x ≤ name E s a ∧ name E s a ≤ m := by
  rcases h with rfl | e
  · exact ⟨le_rfl,l⟩
  exact ⟨e.1,e.2.le⟩

theorem as_region (low : Lowest (name E s x) (name E s y) m)
    (above : m ≤ name E s u) (left : Anchor m x a) (right : Anchor m y b) :
    Region E s u (cluster m) x y a b := by
  rcases left with h | ⟨xa,am⟩
  · exact Or.inl h
  have no : ¬name E s y ≤ name E s a :=
    fun q => am.ne (low.2.2 _ xa q am.le)
  have fresh : a ≠ s := by rintro rfl; exact am.not_ge (topmost _)
  refine .inr ⟨envelope E s a,envelope_min _ fresh,name_iff.mp xa,?_,?_,?_,?_⟩
  · exact fun g => am.not_ge (above.trans (name_iff.mpr g))
  · exact fun g => no (name_iff.mpr g)
  · exact fun g => no ((right.between low.2.1).1.trans (name_iff.mpr g))
  · intro v hv h
    change name E s v = m at hv
    exact am.not_ge (hv.ge.trans (name_iff.mpr h))

/-- Both directions preserve the terminal trace, but the minimum cut may change. -/
theorem anchor_translation (edge : (x,y) ∈ E ∨ (y,x) ∈ E)
    (low : Lowest (name E s x) (name E s y) m)
    (above : m ≤ name E s u) (left : Anchor m x a) (right : Anchor m y b)
    (A : Set V) (inside : Prop) :
    (∃ C, Optimal E s u C ∧ x ∈ C ∧ y ∉ C ∧ cluster m ∩ C = A ∧ (u ∈ C ↔ inside)) ↔
    (∃ C, Optimal E s u C ∧ a ∈ C ∧ b ∉ C ∧ cluster m ∩ C = A ∧ (u ∈ C ↔ inside)) := by
  have p := as_region low above left right
  have q := as_region low.rev above right left
  constructor
  · rintro ⟨C,o,h,g,t,k⟩
    obtain ⟨r,z⟩ := forced edge o h g p q
    exact ⟨C,o,r,z,t,k⟩
  · rintro ⟨C,o,h,g,t,k⟩
    obtain ⟨D,r,e,f,l,w⟩ := convert_side o h g p q
    exact ⟨D,r,e,f,l.trans t,w.trans k⟩

omit [Fintype V] in
theorem in_cluster (m : Node E s) : (cluster m).Nonempty := represented m

omit [Fintype V] in
theorem same_envelope (a : cluster m) : envelope E s a.val = m.val :=
  congrArg (fun t : Node E s => t.val) a.property

omit [Fintype V] in
theorem in_down (m : Node E s) : cluster m ⊆ m.val := by
  intro z e
  rw [← same_envelope (m:=m) ⟨z,e⟩]
  exact belongs _ _ _

theorem member_down : x ∈ m.val ↔ name E s x ≤ m := by
  obtain ⟨t,rfl⟩ := represented m
  exact name_iff.symm

theorem cluster_min (proper : m ≠ ⊤) (h : x ∈ cluster m) : MinSide E s x m.val := by
  have e : x ≠ s := by
    intro t
    subst x
    exact proper (show name E s s = m from h).symm
  rw [← same_envelope (m:=m) ⟨x,h⟩]
  exact envelope_min E e

/-- A side containing the whole cluster and attaining its cut value. -/
def Whole (m : Node E s) (C : Set V) :=
  cluster m ⊆ C ∧ s ∉ C ∧ cost E C = cost E m.val

variable {C D : Set V}

theorem Whole.optimal_for (h : Whole m C) (proper : m ≠ ⊤) (i : x ∈ cluster m) :
    MinSide E s x C :=
  ⟨h.1 i,h.2.1,fun T ix sx => h.2.2.le.trans ((cluster_min proper i).2.2 T ix sx)⟩

theorem Whole.support (h : Whole m C) (proper : m ≠ ⊤) : C ⊆ m.val := by
  obtain ⟨z,hz⟩ := in_cluster m
  have a := below_envelope (h.optimal_for proper hz)
  rw [same_envelope (m:=m) ⟨z,hz⟩] at a
  exact a

theorem Whole.merge (proper : m ≠ ⊤) (above : m ≤ name E s u)
    (w : Whole m D) (cut : Optimal E s u C) (keep : cluster m ⊆ C) :
    Optimal E s u (C ∪ D) ∧ Whole m (C ∩ D) := by
  obtain ⟨z,hz⟩ := in_cluster m
  have full : cluster m ⊆ C ∩ D := fun _ t => ⟨keep t,w.1 t⟩
  have sc : s ∉ C ∩ D := fun t => w.2.1 t.2
  have valid : crosses (C ∪ D) s u := by
    rcases cut.1 with h | h
    · have no : u ∉ D := by
        intro e
        have le := member_down.mp (w.support proper e)
        exact h.2 (keep (show u ∈ cluster m from le_antisymm le above))
      exact .inl ⟨.inl h.1,fun k => k.elim h.2 no⟩
    exact .inr ⟨.inl h.1,fun k => k.elim h.2 w.2.1⟩
  have e := (inequalities E C D).1
  have f := (w.optimal_for proper hz).2.2 _ (full hz) sc
  have low := cut.2 _ valid
  have eq : cost E (C ∩ D) = cost E D := by omega
  exact ⟨⟨valid,fun W h => le_trans (by omega : cost E (C ∪ D) ≤ cost E C) (cut.2 W h)⟩,
    full,sc,eq.trans w.2.2⟩

/-- Restricting a nonsplitting witness oriented to contain the cluster. -/
theorem restrict_whole (proper : m ≠ ⊤) (above : m ≤ name E s u)
    (cut : Optimal E s u C) (keep : cluster m ⊆ C) :
    Whole m (C ∩ m.val) := by
  obtain ⟨z,hz⟩ := in_cluster m
  have w : Whole m m.val := ⟨in_down m,(cluster_min proper hz).2.1,rfl⟩
  exact (Whole.merge proper above w cut keep).2

#print axioms FastCuts.anchor_translation
#print axioms FastCuts.restrict_whole

end FastCuts
