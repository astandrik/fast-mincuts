import LCAIndex

namespace TwoForests

variable {V : Type*} [PartialOrder V]
variable {K : Type*} [LinearOrder K]


/-! Fork test. Paths is a specification of the already indexed cones.
The equivalence below does not assume a width promise for the new cone. -/

structure Paths (V : Type*) [PartialOrder V] where
  seen : Bool → V → V → Prop
  union : ∀ x y, x ≤ y ↔ seen false x y ∨ seen true x y
  comparable : ∀ {b x y z}, seen b x y → seen b x z → y ≤ z ∨ z ≤ y
  suffix : ∀ {b x y z}, seen b x y → (seen b y z ↔ seen b x z ∧ y ≤ z)

namespace Paths
variable (f : Paths V) {b : Bool} {p q a u : V}

def missing (b : Bool) (p u : V) := f.seen b p u ∧ ¬f.seen (!b) p u

def first (b : Bool) (p a : V) :=
  f.missing b p a ∧ ∀ u, f.missing b p u → a ≤ u

def test (b : Bool) (p q : V) :=
  ∀ a, f.first b p a → f.seen b q a

def feasible (p q : V) := ∀ z, p ≤ z ∨ q ≤ z → f.seen false p z ∨ f.seen true q z

variable {f}

theorem first_unique (x : f.first b p a) (y : f.first b p u) : a = u :=
  le_antisymm (x.2 _ y.1) (y.2 _ x.1)

theorem missing_first [Fintype V] (h : f.missing b p u) : ∃ a, f.first b p a := by
  classical
  let k := somePriority V
  let t := Finset.univ.filter (f.missing b p)
  have mem : ∀ z, z ∈ t ↔ f.missing b p z := by intro z; simp [t]
  obtain ⟨a,ia,m⟩ := t.exists_min_image k.key ⟨u,(mem u).mpr h⟩
  have h1 := (mem a).mp ia
  refine ⟨a,h1,?_⟩
  intro z z0
  rcases f.comparable h1.1 z0.1 with az | za
  · exact az
  exact (k.inj (le_antisymm (m _ ((mem _).mpr z0)) (k.mono za))).le

theorem test_all [Fintype V] (t : f.test b p q) (h : f.missing b p u) : f.seen b q u := by
  obtain ⟨a,e⟩ := missing_first h
  have au := (f.suffix e.1.1).mpr ⟨h.1,e.2 u h⟩
  exact ((f.suffix (t a e)).mp au).1

theorem exact_test [Fintype V] (f : Paths V) (p q : V) :
    f.feasible p q ↔ f.test true p q ∧ f.test false q p := by
  constructor
  · intro h
    constructor
    · intro a e
      have pa := (f.union _ _).mpr (.inr e.1.1)
      exact (h a (.inl pa)).resolve_left e.1.2
    · intro a e
      have qa := (f.union _ _).mpr (.inl e.1.1)
      exact (h a (.inr qa)).resolve_right e.1.2
  · rintro ⟨l,r⟩ z (e | e)
    · by_cases a : f.seen false p z
      · exact .inl a
      exact .inr (test_all l ⟨((f.union _ _).mp e).resolve_left a,a⟩)
    · by_cases a : f.seen true q z
      · exact .inr a
      exact .inl (test_all r ⟨((f.union _ _).mp e).resolve_right a,a⟩)

end Paths

variable {k : Priority V K} {d : Painting k} {x p q u v z : V} {b : Bool}

def previous [Fintype V] (d : Painting k) : Paths V where
  seen := On d
  union := fun _ _ => ⟨On.cover d,fun o => o.elim (fun a => a.1) (fun a => a.1)⟩
  comparable := On.chain
  suffix := On.suffix

def Fork (x p q : V) : Prop :=
  x ⋖ p ∧ x ⋖ q ∧ Apart p q ∧ ∀ z, x < z → p ≤ z ∨ q ≤ z

theorem Fork.rev (e : Fork x p q) : Fork x q p :=
  ⟨e.2.1,e.1,e.2.2.1.rev,fun z h => (e.2.2.2 z h).symm⟩

theorem Fork.link (e : Fork x p q) : Link x p q :=
  ⟨e.1.1.le,e.2.1.1.le,e.2.2.1⟩

variable [Fintype V]

theorem natural_assignment (e : Fork x p q) (r : On d false x p) :
    (previous d).feasible p q := by
  intro z h
  have blue : On d true x q := r.flip e.link
  have xz : x < z := h.elim (lt_of_lt_of_le e.1.1) (lt_of_lt_of_le e.2.1.1)
  rcases On.cover d xz.le with a | a
  · have low : p ≤ z := by
      rcases r.chain a with l | l
      · exact l
      exact (l.eq_or_lt.resolve_right (e.1.2 xz)).ge
    exact .inl ((On.suffix r).mpr ⟨a,low⟩)
  · have low : q ≤ z := by
      rcases blue.chain a with l | l
      · exact l
      exact (l.eq_or_lt.resolve_right (e.2.1.2 xz)).ge
    exact .inr ((On.suffix blue).mpr ⟨a,low⟩)

theorem fork_record (e : Fork x p q) (r : On d b x p) :
    (previous d).first b x p := by
  have f : On d (!b) x q := r.flip e.link
  constructor
  · exact ⟨r,fun h => ((On.chain h f).elim e.2.2.1.1 e.2.2.1.2)⟩
  rintro z ⟨a,miss⟩
  change On d b x z at a
  have lt : x < z := a.1.lt_of_ne (by rintro rfl; exact miss (On.self _ _ _))
  rcases r.chain a with l | l
  · exact l
  exact (l.eq_or_lt.resolve_right (e.1.2 lt)).ge

omit [Fintype V] in
theorem one_parent (h : x ⋖ p) (only : ∀ w, x < w → p ≤ w) (d : Painting k) (b : Bool) :
    On d b x p := by
  refine ⟨h.1.le,?_⟩
  rintro ⟨w,_,hw,ap⟩
  rcases hw.eq_or_lt with rfl | lt
  · exact (ap.2 h.1.le).elim
  exact (ap.1 (only w lt)).elim

theorem inherit_record (h : x ⋖ p) (only : ∀ w, x < w → p ≤ w) (d : Painting k) (b : Bool) :
    (previous d).first b x u ↔ (previous d).first b p u := by
  have step : ∀ z, (previous d).missing b x z ↔ (previous d).missing b p z := by
    intro z
    change (On d b x z ∧ ¬On d (!b) x z) ↔ (On d b p z ∧ ¬On d (!b) p z)
    rw [On.suffix (one_parent h only d b),On.suffix (one_parent h only d (!b))]
    constructor
    · rintro ⟨a,c⟩
      have lt := a.1.lt_of_ne (by rintro rfl; exact c (On.self _ _ _))
      exact ⟨⟨a,only _ lt⟩,fun e => c e.1⟩
    · rintro ⟨⟨a,k⟩,c⟩
      exact ⟨a,fun f => c ⟨f,k⟩⟩
  simp only [Paths.first,step]

#print axioms TwoForests.Paths.exact_test
#print axioms TwoForests.inherit_record

end TwoForests
