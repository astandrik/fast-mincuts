import TraceRecords

/-! The splitting criterion, including the overlap, without a supplied
barrier, path or projection assumption. All four records refer to terminal traces
of the original multigraph. -/
namespace FastCuts.Trace
open Set TwoForests
noncomputable section
open Classical
variable {V : Type*} {G : Network V} {s u x y a b : V} {m : Node G s}
variable {U W A B D L H : Set V}

def SplitQuery (m : Node G s) (u x y : V) : Prop :=
  ∃ U, Optimal G s u U ∧ Splits m U ∧ crosses U x y

def Formula (m : Node G s) (u x y a b : V) : Prop :=
  let M := Ask m u (Gap m x y a b) ∅ ∅
  let O := Ask m u (Common m x y a b) ∅ ∅
  let X := Ask m u (Left m x y a) {a} ∅
  let Y := Ask m u (Right m x y b) ∅ {b}
  M ∨ (O ∧ X ∧ Y) ∨ (¬O ∧ (X ∨ Y))

variable [Fintype V]

theorem band_anchor (edge : (x,y) ∈ G ∨ (y,x) ∈ G)
    (low : Lowest (name G s x) (name G s y) m) (proper : m ≠ ⊤)
    (left : Anchor m x a) (right : Anchor m y b)
    (w : Terminal m W) (inside : x ∈ W) (outside : y ∉ W) :
    a ∈ W ∧ b ∉ W := by
  obtain ⟨v,hv,op⟩ := terminal_opt proper w
  have up : m ≤ name G s v := (show name G s v = m from hv).ge
  exact forced edge op inside outside (as_region low up left right)
    (as_region low.rev up right left)

theorem aligned (edge : (x,y) ∈ G ∨ (y,x) ∈ G)
    (low : Lowest (name G s x) (name G s y) m) (proper : m ≠ ⊤)
    (left : Anchor m x a) (right : Anchor m y b) (above : m ≤ name G s u) :
    SplitQuery m u x y ↔ Ask m u (Band m x y) {a} {b} := by
  rw [ask_iff edge proper (all_int proper)]
  have hx : x ∈ m.val := member_down.mpr low.1
  have hy : y ∈ m.val := member_down.mpr low.2.1
  have ax := as_region low above left right
  have by' := as_region low.rev above right left
  constructor
  · rintro ⟨U,o,c,e⟩
    obtain ⟨Z,z,f,xz,yz⟩ : ∃ Z, Optimal G s u Z ∧ Splits m Z ∧ x ∈ Z ∧ y ∉ Z := by
      rcases e with l|r
      · exact ⟨U,o,c,l⟩
      exact ⟨Uᶜ,optimal_flip o,split_flip c,r.2,fun i ↦ i r.1⟩
    obtain ⟨i,j⟩ := forced edge z xz yz ax by'
    obtain ⟨W,w,t,k⟩ := restrict_cut proper z f
    exact ⟨Z,z,⟨W,w,t,(k x hx).mpr xz,fun h ↦ yz ((k y hy).mp h)⟩,by
      simpa [Oriented] using And.intro i j⟩
  · rintro ⟨U,o,⟨W,w,t,_⟩,i,j⟩
    obtain ⟨Z,z,xz,yz,e,_⟩ := convert_side o (i rfl) (j b rfl) ax by'
    exact ⟨Z,z,split_transport e (split_transport t.symm w.1),.inl ⟨xz,yz⟩⟩

theorem value_bound (proper : m ≠ ⊤) (above : m ≤ name G s u)
    (c : crosses U s u) : cost G m.val ≤ cost G U := by
  have us : u ≠ s := by
    rintro rfl
    exact c.elim (fun i ↦ i.2 i.1) (fun i ↦ i.2 i.1)
  obtain ⟨v,hv⟩ := in_cluster m
  have vu : v ∈ envelope G s u :=
    name_iff.mp ((show name G s v = m from hv).le.trans above)
  exact le_trans ((cluster_min proper hv).2.2 _ vu (excludes G us))
    ((optimal_min (envelope_min G us)).2 U c)

/-- An overlap hit supplies two potentially distinct cuts. The terminal
witness with the same trace gives both anchor orientations and the barrier. -/
theorem in_common (edge : (x,y) ∈ G ∨ (y,x) ∈ G)
    (low : Lowest (name G s x) (name G s y) m) (proper : m ≠ ⊤)
    (left : Anchor m x a) (right : Anchor m y b) (above : m ≤ name G s u)
    (hit : Ask m u (Common m x y a b) ∅ ∅) :
    Ask m u (Band m x y) {a} {b} ↔
      Ask m u (Left m x y a) {a} ∅ ∧ Ask m u (Right m x y b) ∅ {b} := by
  obtain ⟨U,op,⟨d,l,r⟩,_⟩ := (ask_iff edge proper (common_int proper)).mp hit
  have le : Left m x y a (tr m U) := ⟨d,l⟩
  have ri : Right m x y b (tr m U) := ⟨d,r⟩
  obtain ⟨W,w,t,i,j⟩ := d
  obtain ⟨wa,wb⟩ := band_anchor edge low proper left right w i j
  have ne : ∃ D, Band m x y D := ⟨_,le.1⟩
  have nx : ∃ D, Left m x y a D := ⟨_,le⟩
  have ny : ∃ D, Right m x y b D := ⟨_,ri⟩
  have l' : lo m (Band m x y) ⊆ lo m (Right m x y b) := lo_mono fun _ h ↦ h.1
  have r' : cluster m \ hi m (Band m x y) ⊆ cluster m \ hi m (Left m x y a) :=
    fun _ g ↦ ⟨g.1,fun k ↦ g.2 (hi_mono (fun _ h ↦ h.1) k)⟩
  have ou := chain_oriented (narrow_lo (m:=m) ri)
    (narrow_hi (m:=m) le (sub (U:=U) (m:=m)))
  have ow : Oriented W (lo m (Right m x y b)) (cluster m \ hi m (Left m x y a)) := by
    apply chain_oriented
    · rw [t]
      exact narrow_lo ri
    rw [t]
    exact narrow_hi le sub
  have wall : Barrier G (lo m (Band m x y)) (cluster m \ hi m (Band m x y)) W := by
    refine ⟨⟨fun _ v ↦ ow.1 (l' v),fun _ v ↦ ow.2 _ (r' v)⟩,?_⟩
    obtain ⟨p,q⟩ := extremes edge proper (all_int proper) ne
    intro Z z
    rw [w.2]
    exact split_lower proper (span_split (real_of_band p) (real_of_band q) z)
  have cheap : ∀ Z, crosses Z s u → cost G W ≤ cost G Z := by
    rw [w.2]
    exact fun _ ↦ value_bound proper above
  simp only [Ask, ne, nx, ny, true_and, singleton_union, empty_union,
    left_outer edge proper nx, right_outer edge proper ny]
  exact overlap l' r' wall ow wa wb cheap ⟨U,op,ou⟩

end
end FastCuts.Trace

#print axioms FastCuts.Trace.aligned
#print axioms FastCuts.Trace.value_bound
#print axioms FastCuts.Trace.in_common
