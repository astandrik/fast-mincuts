import MixedLCA

namespace TwoForests

variable {V : Type*} [PartialOrder V]
variable {K : Type*} [LinearOrder K]


open Relation

variable {p : Priority V K} {d : Painting p} {x y r a v : V} {b : Bool}

variable [Fintype V]

/-- The red tree join exists after appending one universal artificial top
    before choosing the priority. It cannot be active in any cone. -/
theorem red_root [OrderTop V] (d : Painting p) (x y : V) :
    ∃ a, Join (On d false) x y a := by
  have top : ∀ u, On d false u ⊤ := by
    intro u
    refine ⟨le_top,?_⟩
    rintro ⟨_,e⟩
    exact (e.2.2.2 le_top).elim
  exact tree_min p (fun _ _ l k => l.chain k) (top x) (top y)

/-- Every lowest common ancestor is one of two one-colour joins or the
    unique result of one of the two ordered cross-colour probes. -/
theorem four_candidates [OrderTop V] (d : Painting p) (h : Lowest x y r) :
    Candidate d x y r := by
  obtain ⟨a,j⟩ := red_root d x y
  by_cases u : On d false x r
  · by_cases v : On d false y r
    · exact .inl ⟨false,single_hit h u v⟩
    exact .inr (.inl (cross_complete j h u ((On.cover d h.2.1).resolve_left v) v))
  have tr := (On.cover d h.1).resolve_left u
  by_cases v : On d false y r
  · exact .inr (.inr (cross_complete j.rev h.rev v tr u))
  exact .inl ⟨true,single_hit h tr ((On.cover d h.2.1).resolve_left v)⟩

theorem minimal_below (q : Priority V K) (xa : x ≤ a) (ya : y ≤ a) :
    ∃ r, Lowest x y r ∧ r ≤ a := by
  classical
  let s := Finset.univ.filter (fun z => x ≤ z ∧ y ≤ z ∧ z ≤ a)
  have mem : ∀ z, z ∈ s ↔ x ≤ z ∧ y ≤ z ∧ z ≤ a := by intro z; simp [s]
  obtain ⟨r,ir,lo⟩ := s.exists_min_image q.key ⟨a,(mem a).mpr ⟨xa,ya,le_rfl⟩⟩
  obtain ⟨xr,yr,ra⟩ := (mem r).mp ir
  refine ⟨r,⟨xr,yr,?_⟩,ra⟩
  intro z xz yz zr
  exact q.inj (le_antisymm (q.mono zr) (lo _ ((mem z).mpr ⟨xz,yz,zr.trans ra⟩)))

def Selected (d : Painting p) (x y r : V) : Prop :=
  Candidate d x y r ∧ ∀ z, Candidate d x y z → ¬z < r

theorem selected_iff [OrderTop V] (d : Painting p) :
    Selected d x y r ↔ Lowest x y r := by
  constructor
  · rintro ⟨c,h⟩
    refine ⟨c.common.1,c.common.2,?_⟩
    intro z xz yz zr
    obtain ⟨w,l,wz⟩ := minimal_below p xz yz
    exact zr.eq_or_lt.resolve_right fun lt =>
      h w (four_candidates d l) (lt_of_le_of_lt wz lt)
  · intro l
    exact ⟨four_candidates d l,fun z h g =>
      g.ne (l.2.2 z h.common.1 h.common.2 g.le)⟩

/-- A predecessor on any witnessing colour is a genuine child. -/
theorem actual_child {arc : V → V → Prop} (ind : Induces arc)
    (h : On d b x v) (ne : x ≠ v) :
    ∃ w, On d b x w ∧ Edge d b w v ∧ arc v w ∧ ReflTransGen arc w x := by
  rcases (path_iff.mpr h).cases_tail with eq | ⟨w,m,e⟩
  · exact (ne eq.symm).elim
  exact ⟨w,path_iff.mp m,e,cover_is_arc ind e.1,(ind _ _).mp (path_iff.mp m).1⟩

/-- Exact answer predicate for the augmented DAG, including both child witnesses.
    The auxiliary common top, if returned, is discarded in the original query. -/
theorem lca_index [OrderTop V] {arc : V → V → Prop} (ind : Induces arc)
    (d : Painting p) (x y r : V) :
    Selected d x y r ↔
      (ReflTransGen arc r x ∧ ReflTransGen arc r y ∧
      (∀ z, ReflTransGen arc z x → ReflTransGen arc z y → ReflTransGen arc r z → z = r) ∧
      (∀ a, a = x ∨ a = y → a ≠ r →
        ∃ b w, ReflTransGen (Edge d b) a w ∧ Edge d b w r ∧ arc r w ∧ ReflTransGen arc w a)) := by
  rw [selected_iff]
  constructor
  · intro h
    refine ⟨(ind _ _).mp h.1,(ind _ _).mp h.2.1,
      fun z xz yz zr => h.2.2 z ((ind _ _).mpr xz) ((ind _ _).mpr yz) ((ind _ _).mpr zr),?_⟩
    intro a ha ne
    have le : a ≤ r := ha.elim (fun e => e.le.trans h.1) (fun e => e.le.trans h.2.1)
    obtain ⟨b,g⟩ := (representation d _ _).mp le
    obtain ⟨w,pw,e,arcw,reach⟩ := actual_child ind (path_iff.mp g) ne
    exact ⟨b,w,path_iff.mpr pw,e,arcw,reach⟩
  · rintro ⟨l,k,m,_⟩
    exact ⟨(ind _ _).mpr l,(ind _ _).mpr k,
      fun z xz yz zr => m z ((ind _ _).mp xz) ((ind _ _).mp yz) ((ind _ _).mp zr)⟩

#print axioms TwoForests.lca_index
#print axioms TwoForests.four_candidates
#print axioms TwoForests.Cross.unique

end TwoForests
