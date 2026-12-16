import WidthSuffix

namespace TwoForests

variable {V : Type*} [PartialOrder V]
variable {K : Type*} [LinearOrder K]


/-- Forests point up, from a child to its parent. -/
def Parents (r : V → V → Prop) : Prop :=
  (∀ ⦃x y⦄, r x y → x ⋖ y) ∧ ∀ ⦃x y z⦄, r x y → r x z → y = z

variable {p : Priority V K} {d : Painting p} {b : Bool} {x y z : V}

def Edge (d : Painting p) (b : Bool) (x y : V) : Prop :=
  x ⋖ y ∧ On d b x y

theorem parents (d : Painting p) (b : Bool) : Parents (Edge d b) := by
  refine ⟨fun _ _ e => e.1,?_⟩
  intro x y z u v
  rcases u.2.chain v.2 with a | a
  · exact a.eq_or_lt.resolve_right (v.1.2 u.1.1)
  · exact (a.eq_or_lt.resolve_right (u.1.2 v.1.1)).symm

/-- Every gap has a same-colour vertex strictly inside it. If z is on the
    opposite side, any incomparability neighbour of z supplies the vertex. -/
theorem no_skip (u : On d b x y) (xz : x < z) (zy : z < y) :
    ∃ w, On d b x w ∧ x < w ∧ w < y := by
  by_cases a : d.color x z = b
  · exact ⟨z,⟨xz.le,fun _ => a⟩,xz,zy⟩
  by_cases hz : Active x z
  · obtain ⟨w,e⟩ := hz
    have wmem : On d b x w :=
      ⟨e.2.1,fun _ => colors_equal ((d.canonical x).1 xz.le e.2.1 e.2.2).symm (Ne.symm a)⟩
    have xw : x < w := lt_of_le_not_ge e.2.1 fun f => e.2.2.2 (f.trans xz.le)
    have ny : ¬y ≤ w := fun f => e.2.2.1 (zy.le.trans f)
    exact ⟨w,wmem,xw,lt_of_le_not_ge ((wmem.chain u).resolve_right ny) ny⟩
  exact ⟨z,⟨xz.le,fun i => (hz i).elim⟩,xz,zy⟩

variable [Fintype V]

theorem next_edge (u : On d b x y) (xy : x < y) :
    ∃ v, Edge d b x v ∧ v ≤ y := by
  classical
  let s := Finset.univ.filter fun v => On d b x v ∧ x < v ∧ v ≤ y
  have mem : ∀ v, v ∈ s ↔ On d b x v ∧ x < v ∧ v ≤ y := by intro v; simp [s]
  obtain ⟨v,iv,least⟩ := s.exists_min_image p.key ⟨y,(mem y).mpr ⟨u,xy,le_rfl⟩⟩
  obtain ⟨a,xv,vy⟩ := (mem v).mp iv
  refine ⟨v,⟨⟨xv,?_⟩,a⟩,vy⟩
  intro z xz zv
  obtain ⟨w,o,xw,wv⟩ := no_skip a xz zv
  have iw := (mem w).mpr ⟨o,xw,wv.le.trans vy⟩
  exact wv.ne (p.inj (le_antisymm (p.mono wv.le) (least _ iw)))

theorem path_iff :
    Relation.ReflTransGen (Edge d b) x y ↔ On d b x y := by
  constructor
  · intro path
    induction path with
    | refl => exact On.self _ _ _
    | tail _ e ih => exact ih.concat e.2
  · intro u
    classical
    let s := Finset.univ.filter fun v => Relation.ReflTransGen (Edge d b) x v ∧ v ≤ y
    have mem : ∀ v, v ∈ s ↔ Relation.ReflTransGen (Edge d b) x v ∧ v ≤ y := by
      intro v
      simp [s]
    obtain ⟨v,iv,high⟩ := s.exists_max_image p.key ⟨x,(mem x).mpr ⟨.refl,u.1⟩⟩
    obtain ⟨path,vy⟩ := (mem v).mp iv
    rcases vy.eq_or_lt with rfl | lt
    · exact path
    have a : On d b x v := by
      clear iv vy lt u high
      induction path with
      | refl => exact On.self _ _ _
      | tail _ e ih => exact ih.concat e.2
    obtain ⟨w,e,wy⟩ := next_edge ((On.suffix a).mpr ⟨u,vy⟩) lt
    have iw := (mem w).mpr ⟨.tail path e,wy⟩
    exact (e.1.1.ne (p.inj (le_antisymm (p.mono e.1.1.le) (high _ iw)))).elim

def Represents (f : Bool → V → V → Prop) : Prop :=
  ∀ x y, x ≤ y ↔ ∃ b, Relation.ReflTransGen (f b) x y

theorem representation (d : Painting p) : Represents (Edge d) := by
  intro x y
  constructor
  · intro h
    rcases On.cover d h with u | u
    · exact ⟨false,path_iff.mpr u⟩
    · exact ⟨true,path_iff.mpr u⟩
  · rintro ⟨_,h⟩
    exact (path_iff.mp h).1

end TwoForests
