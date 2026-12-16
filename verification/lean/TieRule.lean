import ForkTest

namespace TwoForests

variable {V : Type*} [PartialOrder V]
variable {K : Type*} [LinearOrder K]


open Relation

variable {k : Priority V K} {d : Painting k} {x p q u v z a : V} {b : Bool}

def Private (p q a : V) := p ≤ a ∧ ¬q ≤ a

def Highest (p q a : V) :=
  Private p q a ∧ ∀ t, Private p q t → t ≤ a

theorem Private.cross (h : Private p q u) (g : Private q p v) : Apart u v :=
  ⟨fun f => g.2 (h.1.trans f),fun f => h.2 (g.1.trans f)⟩

variable [Fintype V]

def Tie (d : Painting k) (p q : V) :=
  (previous d).feasible p q ∧ (previous d).feasible q p

theorem Tie.rev (h : Tie d p q) : Tie d q p := h.symm

theorem Tie.both (h : Tie d p q) (r : Private p q u) :
    On d false p u ∧ On d true p u := by
  have l : On d false p u ∨ On d true q u := h.1 u (.inl r.1)
  have m : On d false q u ∨ On d true p u := h.2 u (.inr r.1)
  exact ⟨l.resolve_right (fun n => r.2 n.1),m.resolve_left (fun n => r.2 n.1)⟩

theorem Tie.before (h : Tie d p q) (r : Private p q u)
    (pv : p ≤ v) (qv : q ≤ v) : u ≤ v := by
  rcases On.cover d pv with m | m
  · exact ((h.both r).1.chain m).resolve_right (fun e => r.2 (qv.trans e))
  exact ((h.both r).2.chain m).resolve_right (fun e => r.2 (qv.trans e))

theorem Tie.old (h : Tie d p q) (e : Link p u v) : q ≤ u := by
  by_contra m
  exact (On.both_iff d e.1).mp (h.both ⟨e.1,m⟩) ⟨v,e⟩

theorem Tie.links (h : Tie d p q) (e : Link p u v) : Link q u v :=
  ⟨h.old e,h.old e.rev,e.2.2⟩

theorem Tie.walk (h : Tie d p q) (c : Connected p u v) : Connected q u v := by
  induction c with
  | refl => exact .refl
  | tail _ e ih => exact .tail ih (h.links e)

theorem Tie.colors (h : Tie d p q) (qv : q ≤ v) (pv : On d b p v) : On d b q v := by
  obtain ⟨r,hr⟩ := hub_exists k p v
  have other : Hub k q v r :=
    ⟨h.walk hr.1,fun z u => hr.2 z (h.rev.walk u)⟩
  have paint : Proper (p ≤ ·) (d.color q) := by
    intro r t pr pt u
    have x := h.links (show Link p r t from ⟨pr,pt,u⟩)
    exact (d.canonical q).1 x.1 x.2.1 x.2.2
  have eq := agrees (d.canonical p).1 paint (Connected.back hr.1)
    (((d.canonical p).2 _ _ hr).trans ((d.canonical q).2 _ _ other).symm)
  refine ⟨qv,?_⟩
  rintro ⟨z,e⟩
  exact eq.symm.trans (pv.2 ⟨z,h.rev.links e⟩)

/-- The two children of the red join expose the highest private vertices. -/
theorem Tie.child (h : Tie d p q) (j : Join (On d false) p q a)
    (pv : On d false p v) (e : Edge d false v a) : Highest p q v := by
  have m : Private p q v :=
    ⟨pv.1,fun qv => e.1.1.not_ge (j.2.2 v pv (h.colors qv pv))⟩
  refine ⟨m,?_⟩
  intro t pt
  have ta : t ≤ a := h.before pt j.1.1 j.2.1.1
  have neq : t ≠ a := by rintro rfl; exact pt.2 j.2.1.1
  rcases (h.both pt).1.chain pv with l | l
  · exact l
  exact (l.eq_or_lt.resolve_right (fun w => e.1.2 w (lt_of_le_of_ne ta neq))).ge

theorem Tie.component (h : Tie d p q) (f : Fork x p q) (e : Connected x p u) :
    Private p q u ∨ Private q p u := by
  induction e with
  | refl => exact .inl ⟨le_rfl,f.2.2.1.2⟩
  | @tail v z _ vz ih =>
    have lt : x < z := vz.2.1.lt_of_ne (by rintro rfl; exact vz.2.2.2 vz.1)
    have notBoth : ¬(p ≤ z ∧ q ≤ z) := by
      rintro ⟨pz,qz⟩
      exact vz.2.2.1 (ih.elim (fun v0 => h.before v0 pz qz) (fun v0 => h.rev.before v0 qz pz))
    rcases f.2.2.2 z lt with l | l
    · exact .inl ⟨l,fun qz => notBoth ⟨l,qz⟩⟩
    exact .inr ⟨l,fun pz => notBoth ⟨pz,l⟩⟩

theorem Tie.earliest (h : Tie d p q) (f : Fork x p q) (pu : Highest p q u)
    (qv : Highest q p v) (prior : k.key v ≤ k.key u) : On d false x p := by
  have b : Link x u q :=
    ⟨f.1.1.le.trans pu.1.1,f.2.1.1.le,pu.1.cross ⟨le_rfl,f.2.2.1.1⟩⟩
  have top : Hub k x p u := by
    refine ⟨.tail (.single f.link) b.rev,?_⟩
    intro z hz
    rcases h.component f hz with l | l
    · exact k.mono (pu.2 z l)
    exact (k.mono (qv.2 z l)).trans prior
  have eq := (d.canonical x).2 p u top
  have fixed := colors_equal ((d.canonical x).1 f.link.1 f.link.2.1 f.link.2.2)
    ((d.canonical x).1 b.1 b.2.1 b.2.2)
  exact ⟨f.1.1.le,fun _ => fixed.trans eq⟩

/-- Tie rule using the actual red tree join and its child witnesses. A larger
    priority always means earlier in the ancestor-first order. -/
theorem tie_rule (h : Tie d p q) (f : Fork x p q)
    (j : Join (On d false) p q a) (pu : On d false p u) (qv : On d false q v)
    (e : Edge d false u a) (g : Edge d false v a) :
    On d false x p ↔ k.key v < k.key u := by
  have l := h.child j pu e
  have r := h.rev.child j.rev qv g
  constructor
  · intro m
    apply lt_of_not_ge
    intro z
    have alt := h.rev.earliest f.rev r l z
    exact (m.chain alt).elim f.2.2.1.1 f.2.2.1.2
  · intro prior
    exact h.earliest f l r prior.le

#print axioms TwoForests.tie_rule

end TwoForests
