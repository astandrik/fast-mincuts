import CommonBlocks

namespace TwoForests

variable {V : Type*} [PartialOrder V]
variable {K : Type*} [LinearOrder K]


open Relation

variable {p : Priority V K} {d : Painting p} {x y z u v a c r t : V} {b : Bool}

/-- The minimum among common vertices on two upward paths. -/
def Join (rel : V → V → Prop) (x y a : V) : Prop :=
  rel x a ∧ rel y a ∧ ∀ w, rel x w → rel y w → a ≤ w

def Lowest (x y r : V) : Prop :=
  x ≤ r ∧ y ≤ r ∧ ∀ w, x ≤ w → y ≤ w → w ≤ r → w = r

theorem Join.unique {rel : V → V → Prop} (h : Join rel x y a) (q : Join rel x y r) :
    a = r :=
  le_antisymm (h.2.2 _ q.1 q.2.1) (q.2.2 _ h.1 h.2.1)

theorem Join.rev {rel : V → V → Prop} (h : Join rel x y a) : Join rel y x a :=
  ⟨h.2.1,h.1,fun w m n => h.2.2 w n m⟩

theorem Lowest.rev (h : Lowest x y r) : Lowest y x r :=
  ⟨h.2.1,h.1,fun w m n => h.2.2 w n m⟩

theorem single_hit (h : Lowest x y r) (u : On d b x r) (v : On d b y r) :
    Join (On d b) x y r := by
  refine ⟨u,v,?_⟩
  intro w hw gw
  rcases u.chain hw with le | le
  · exact le
  exact le_of_eq (h.2.2 w hw.1 gw.1 le).symm

theorem tree_min [Fintype V] (q : Priority V K) {rel : V → V → Prop}
    (cmp : ∀ u v, rel x u → rel x v → u ≤ v ∨ v ≤ u)
    (xr : rel x r) (yr : rel y r) : ∃ a, Join rel x y a := by
  classical
  let s := Finset.univ.filter (fun w => rel x w ∧ rel y w)
  have mem : ∀ w, w ∈ s ↔ rel x w ∧ rel y w := by intro w; simp [s]
  obtain ⟨a,ia,lo⟩ := s.exists_min_image q.key ⟨r,(mem r).mpr ⟨xr,yr⟩⟩
  obtain ⟨u,v⟩ := (mem a).mp ia
  refine ⟨a,u,v,?_⟩
  intro w hw gw
  rcases cmp a w u hw with l | l
  · exact l
  exact le_of_eq (q.inj (le_antisymm (lo _ ((mem w).mpr ⟨hw,gw⟩)) (q.mono l)))

/-- The two cross-colour probes. The left argument uses red (false). -/
def Cross (d : Painting p) (x y r : V) : Prop :=
  ∃ a c u v, Join (On d false) x y a ∧ On d false x c ∧ Edge d false c a ∧
    Entry d false x c u ∧ Entry d true y c v ∧ Join (Both d) u v r

def Candidate (d : Painting p) (x y r : V) : Prop :=
  (∃ b, Join (On d b) x y r) ∨ Cross d x y r ∨ Cross d y x r

theorem red_child_unique (ac : Edge d b c a) (az : Edge d b z a)
    (u : On d b x c) (v : On d b x z) : c = z := by
  rcases u.chain v with m | m
  · exact m.eq_or_lt.resolve_right (fun g => ac.1.2 g az.1.1)
  exact (m.eq_or_lt.resolve_right (fun g => az.1.2 g ac.1.1)).symm

theorem Cross.unique (h : Cross d x y u) (g : Cross d x y v) : u = v := by
  obtain ⟨a,c,s,t,j,hc,ca,i,k,w⟩ := h
  obtain ⟨m,z,l,r,e,hz,za,f,b,q⟩ := g
  obtain rfl := j.unique e
  obtain rfl := red_child_unique ca za hc hz
  obtain rfl := i.unique f
  obtain rfl := k.unique b
  exact w.unique q

theorem Cross.common (g : Cross d x y r) : x ≤ r ∧ y ≤ r := by
  obtain ⟨_,_,_,_,_,_,_,a,b,j⟩ := g
  exact ⟨a.1.1.trans ((both_parents d).path_le j.1),
    b.1.1.trans ((both_parents d).path_le j.2.1)⟩

theorem Candidate.common (g : Candidate d x y r) : x ≤ r ∧ y ≤ r := by
  rcases g with ⟨_,h⟩ | h | h
  · exact ⟨h.1.1,h.2.1.1⟩
  · exact h.common
  · exact h.common.symm

variable [Fintype V]

/-- If r occurs on the red path from x, all vertices below the first common
    red vertex, starting at r, use shared edges. An old active vertex in this
    segment would also be red from y by stability on the r-cone. -/
theorem below_join (j : Join (On d false) x y a) (xr : On d false x r)
    (yr : y ≤ r) (rc : On d false r c) (ca : c < a) : Both d r c := by
  apply shared_of_prefix (path_iff.mpr rc)
  intro v rv lv
  refine ⟨rv.1,?_⟩
  rintro ⟨z,e⟩
  have xv := xr.concat rv
  have active : Active r v := ⟨z,e⟩
  have eqx := stable_color (d.canonical x) (d.canonical r) (d.width x) xr.1 e
  have eqy := stable_color (d.canonical y) (d.canonical r) (d.width y) yr e
  have yv : On d false y v :=
    ⟨yr.trans rv.1,fun _ => eqy.trans (eqx.symm.trans (xv.2 (active.enlarge xr.1)))⟩
  exact (ca.not_ge ((j.2.2 v xv yv).trans lv)).elim

theorem cross_complete (j : Join (On d false) x y a) (h : Lowest x y r)
    (xr : On d false x r) (yr : On d true y r) (miss : ¬ On d false y r) :
    Cross d x y r := by
  have ra : r < a := by
    have hn : ¬a ≤ r := by
      intro ar
      have eq := h.2.2 a j.1.1 j.2.1.1 ar
      exact miss (eq ▸ j.2.1)
    exact lt_of_le_not_ge ((xr.chain j.1).resolve_right hn) hn
  have step : On d false r a := (On.suffix xr).mpr ⟨j.1,ra.le⟩
  rcases (path_iff.mpr step).cases_tail with eq | ⟨c,rc,ca⟩
  · exact (ra.ne eq.symm).elim
  have cr := path_iff.mp rc
  have shared := Both.same (below_join j xr h.2.1 cr ca.1.1)
  obtain ⟨u,pu⟩ := entry_exists xr shared
  obtain ⟨v,pv⟩ := entry_exists yr shared
  have ur := pu.to_shared xr shared
  have vr := pv.to_shared yr shared
  obtain ⟨w,jw⟩ := tree_min p (fun _ _ l k => (both_parents d).chain l k) ur vr
  have xw := pu.1.1.trans ((both_parents d).path_le jw.1)
  have yw := pv.1.1.trans ((both_parents d).path_le jw.2.1)
  obtain rfl := h.2.2 w xw yw (jw.2.2 r ur vr)
  exact ⟨a,c,u,v,j,xr.concat cr,ca,pu,pv,jw⟩

end TwoForests
