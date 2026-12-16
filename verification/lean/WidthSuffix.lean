import WidthComponents

namespace TwoForests

variable {V : Type*} [PartialOrder V]
variable {K : Type*} [LinearOrder K]


structure Painting (p : Priority V K) where
  width : LocalTwo V
  color : V → V → Bool
  canonical : ∀ x, Canonical p x (color x)

theorem painting_exists [Fintype V] (p : Priority V K) (h : LocalTwo V) :
    Nonempty (Painting p) :=
  ⟨⟨h,fun x => (canonical_exists p (h x)).choose,
    fun x => (canonical_exists p (h x)).choose_spec⟩⟩

variable {p : Priority V K} (d : Painting p) {x v y z : V} {b : Bool}

def Active (x y : V) : Prop := ∃ z, Link x y z

/-- An isolated vertex is allowed on both paths. -/
def On (b : Bool) (x y : V) : Prop :=
  x ≤ y ∧ (Active x y → d.color x y = b)

variable {d}

theorem On.self (d : Painting p) (b : Bool) (x : V) : On d b x x := by
  refine ⟨le_rfl,?_⟩
  rintro ⟨z,h⟩
  exact (h.2.2.1 h.2.1).elim

theorem On.flip (u : On d b x y) (e : Link x y z) : On d (!b) x z := by
  refine ⟨e.2.1,fun _ => ?_⟩
  have ne := (d.canonical x).1 e.1 e.2.1 e.2.2
  rw [u.2 ⟨z,e⟩] at ne
  exact Bool.eq_not_of_ne ne.symm

theorem On.chain (u : On d b x y) (v : On d b x z) : y ≤ z ∨ z ≤ y := by
  by_contra h
  have a : Apart y z := ⟨fun f => h (.inl f),fun f => h (.inr f)⟩
  have e : Link x y z := ⟨u.1,v.1,a⟩
  exact (d.canonical x).1 u.1 v.1 a ((u.2 ⟨z,e⟩).trans (v.2 ⟨y,e.rev⟩).symm)

theorem On.cover (d : Painting p) (h : x ≤ y) :
    On d false x y ∨ On d true x y := by
  cases e : d.color x y
  · exact .inl ⟨h,fun _ => e⟩
  · exact .inr ⟨h,fun _ => e⟩

theorem On.both_iff (d : Painting p) (h : x ≤ y) :
    (On d false x y ∧ On d true x y) ↔ ¬ Active x y := by
  constructor
  · rintro ⟨u,v⟩ a
    exact Bool.false_ne_true ((u.2 a).symm.trans (v.2 a))
  · intro hn
    exact ⟨⟨h,fun a => (hn a).elim⟩,⟨h,fun a => (hn a).elim⟩⟩

theorem Active.enlarge (xv : x ≤ v) (a : Active v y) : Active x y := by
  obtain ⟨z,u,w,ap⟩ := a
  exact ⟨z,xv.trans u,xv.trans w,ap⟩

theorem shared_neighbor (u : On d b x v) (vy : v ≤ y) (e : Link x y z)
    (out : ¬ v ≤ z) : d.color x y = b := by
  have ap : Apart v z := ⟨out,fun f => e.2.2.2 (f.trans vy)⟩
  have act : Active x v := ⟨z,u.1,e.2.1,ap⟩
  exact (colors_equal ((d.canonical x).1 e.1 e.2.1 e.2.2)
    ((d.canonical x).1 u.1 e.2.1 ap)).trans (u.2 act)

variable [Fintype V]

/-- The two colour classes agree on every suffix starting in that class. -/
theorem On.suffix (u : On d b x v) : On d b v y ↔ On d b x y ∧ v ≤ y := by
  constructor
  · intro a
    refine ⟨⟨u.1.trans a.1,?_⟩,a.1⟩
    rintro ⟨z,e⟩
    by_cases vz : v ≤ z
    · have edge : Link v y z := ⟨a.1,vz,e.2.2⟩
      exact (stable_color (d.canonical x) (d.canonical v) (d.width x) u.1 edge).trans
        (a.2 ⟨z,edge⟩)
    exact shared_neighbor u a.1 e vz
  · rintro ⟨a,vy⟩
    refine ⟨vy,?_⟩
    rintro ⟨z,e⟩
    exact (stable_color (d.canonical x) (d.canonical v) (d.width x) u.1 e).symm.trans
      (a.2 (Active.enlarge u.1 ⟨z,e⟩))

theorem On.concat (u : On d b x v) (w : On d b v y) : On d b x y :=
  ((On.suffix u).mp w).1

end TwoForests
