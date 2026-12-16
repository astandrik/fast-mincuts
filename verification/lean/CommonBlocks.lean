import TwoForests

namespace TwoForests

variable {V : Type*} [PartialOrder V]
variable {K : Type*} [LinearOrder K]


open Relation

variable {p : Priority V K} {d : Painting p} {x y z u v a t : V} {b : Bool}

def BothEdge (d : Painting p) (x y : V) : Prop :=
  Edge d false x y ∧ Edge d true x y

abbrev Both (d : Painting p) := ReflTransGen (BothEdge d)

/-- In the same tree of the forest of edges used in both colours. -/
def Together (d : Painting p) (x y : V) : Prop :=
  ∃ t, Both d x t ∧ Both d y t

theorem both_parents (d : Painting p) : Parents (BothEdge d) :=
  ⟨fun _ _ e => e.1.1,fun _ _ _ e f => (parents d false).2 e.1 f.1⟩

theorem Both.path (b : Bool) (h : Both d x y) : ReflTransGen (Edge d b) x y := by
  induction h with
  | refl => exact .refl
  | tail _ e ih =>
    apply ReflTransGen.tail ih
    cases b
    · exact e.1
    · exact e.2

theorem Both.same (h : Both d x y) : Together d x y := ⟨y,h,.refl⟩

theorem Together.rev (h : Together d x y) : Together d y x := by
  obtain ⟨t,a,b⟩ := h
  exact ⟨t,b,a⟩

private theorem tail_prefix {s : V → V → Prop} (hs : Parents s)
    (path : ReflTransGen s x y) (other : ReflTransGen s x z) (yz : y ≤ z) :
    ReflTransGen s y z := by
  induction path using ReflTransGen.head_induction_on with
  | refl => exact other
  | head e path ih =>
    rcases other.cases_head with rfl | ⟨w,ew,ww⟩
    · exact ((hs.1 e).1.not_ge ((hs.path_le path).trans yz)).elim
    obtain rfl := hs.2 e ew
    exact ih ww

theorem Together.join (h : Together d x y) (g : Together d y z) : Together d x z := by
  obtain ⟨a,xa,ya⟩ := h
  obtain ⟨b,yb,zb⟩ := g
  have par := both_parents d
  rcases par.chain ya yb with u | u
  · exact ⟨b,xa.trans (tail_prefix par ya yb u),zb⟩
  · exact ⟨a,xa,zb.trans (tail_prefix par yb ya u)⟩

/-- A path in a parent forest cannot leave its common-edge component and return. -/
theorem Both.prefix (h : Both d x t) (a : ReflTransGen (Edge d b) x y)
    (yt : y ≤ t) : Both d x y := by
  induction a using ReflTransGen.head_induction_on with
  | refl => exact .refl
  | @head m k e path ih =>
    rcases h.cases_head with rfl | ⟨w,ew,wt⟩
    · exact (e.1.1.not_ge (((parents d b).path_le path).trans yt)).elim
    have colored : Edge d b m w := by
      cases b
      · exact ew.1
      · exact ew.2
    obtain rfl := (parents d b).2 e colored
    exact .head ew (ih wt)

theorem Together.segment (h : Together d x y) (v : ReflTransGen (Edge d b) x y) :
    Both d x y := by
  obtain ⟨t,xt,yt⟩ := h
  exact Both.prefix xt v ((both_parents d).path_le yt)

variable [Fintype V]

theorem Both.on_color (h : Both d x y) (b : Bool) : On d b x y :=
  path_iff.mp (Both.path b h)

/-- If each red vertex through y is also blue, then every step is shared. -/
theorem shared_of_prefix (path : ReflTransGen (Edge d false) x y)
    (cond : ∀ z, On d false x z → z ≤ y → On d true x z) : Both d x y := by
  induction path with
  | refl => exact .refl
  | @tail u v path e ih =>
    have f := cond u (path_iff.mp path) e.1.1.le
    have g := cond v (path_iff.mp (.tail path e)) le_rfl
    exact .tail (ih fun z q l => cond z q (l.trans e.1.1.le))
      ⟨e,e.1,(On.suffix f).mpr ⟨g,e.1.1.le⟩⟩

/-- First vertex of a colour path in the component containing a. -/
def Entry (d : Painting p) (b : Bool) (x a u : V) : Prop :=
  On d b x u ∧ Together d u a ∧ ∀ z, On d b x z → Together d z a → u ≤ z

omit [Fintype V] in
theorem Entry.unique (h : Entry d b x a u) (g : Entry d b x a v) : u = v :=
  le_antisymm (h.2.2 v g.1 g.2.1) (g.2.2 u h.1 h.2.1)

theorem Entry.to_shared (h : Entry d b x a u) (g : On d b x v) (t : Together d v a) :
    Both d u v := by
  have uv := h.2.2 v g t
  exact (h.2.1.join t.rev).segment (path_iff.mpr ((On.suffix h.1).mpr ⟨g,uv⟩))

theorem entry_exists (h : On d b x v) (t : Together d v a) : ∃ u, Entry d b x a u := by
  classical
  let s := Finset.univ.filter (fun z => On d b x z ∧ Together d z a)
  have mem : ∀ z, z ∈ s ↔ On d b x z ∧ Together d z a := by intro z; simp [s]
  obtain ⟨u,iu,lo⟩ := s.exists_min_image p.key ⟨v,(mem v).mpr ⟨h,t⟩⟩
  obtain ⟨q,w⟩ := (mem u).mp iu
  refine ⟨u,q,w,?_⟩
  intro z v1 v2
  rcases q.chain v1 with uz | zu
  · exact uz
  exact le_of_eq (p.inj (le_antisymm (lo _ ((mem z).mpr ⟨v1,v2⟩)) (p.mono zu)))

end TwoForests
