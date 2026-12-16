import TripleCuts

/-! Uncrossing for the three different witnesses used in the overlap case.
    Sides here are oriented along the projection, and may contain the source.
    The two end sets and the overlap tests are the interface to the geometry. -/
namespace FastCuts

open Set

noncomputable section
open Classical
variable {V : Type*} {G : Network V} {s u X Y : V}
variable {L R L' R' W U : Set V}

def Optimal (G : Network V) (s u : V) (A : Set V) :=
  crosses A s u ∧ ∀ B, crosses B s u → cost G A ≤ cost G B

theorem cost_compl (G : Network V) (A : Set V) : cost G Aᶜ = cost G A := by
  induction G with
  | nil => simp [cost]
  | cons e g ih =>
    obtain ⟨x,y⟩ := e
    have c : crosses Aᶜ x y ↔ crosses A x y := by
      by_cases a : x ∈ A <;> by_cases b : y ∈ A <;> simp [crosses,a,b]
    simp only [cost_cons,ih,c]

theorem optimal_min (m : MinSide G s u U) : Optimal G s u U := by
  refine ⟨Or.inr ⟨m.1,m.2.1⟩,?_⟩
  rintro C (h|h)
  · rw [← cost_compl G C]
    exact m.2.2 _ h.2 (fun z => z h.1)
  exact m.2.2 _ h.1 h.2

theorem optimal_flip (m : Optimal G s u U) : Optimal G s u Uᶜ := by
  have c : crosses Uᶜ s u := by
    rcases m.1 with x|x
    · exact Or.inr ⟨x.2,fun q => q x.1⟩
    exact Or.inl ⟨x.2,fun q => q x.1⟩
  exact ⟨c,fun B h => (cost_compl _ _).le.trans (m.2 B h)⟩

theorem min_from_optimal (t : Optimal G s u U) (su : s ∉ U) : MinSide G s u U := by
  exact ⟨((t.1).resolve_left (fun h => su h.1)).1,su,fun C h q => t.2 C (.inr ⟨h,q⟩)⟩

/-- Separation with a named side, without fixing which side contains u. -/
def Witness (G : Network V) (s u : V) (L R : Set V) :=
  ∃ A, Optimal G s u A ∧ Oriented A L R

theorem witness_iff : Witness G s u L R ↔ Sep G s u L R := by
  constructor
  · rintro ⟨A,m,h⟩
    by_cases q : s ∈ A
    · exact ⟨Aᶜ,min_from_optimal (optimal_flip m) (fun z => z q),.inr
        ⟨fun v k => h.2 v k,fun _ k y => y (h.1 k)⟩⟩
    exact ⟨A,min_from_optimal m q,.inl h⟩
  · rintro ⟨A,m,h|h⟩
    · exact ⟨A,optimal_min m,h⟩
    exact ⟨Aᶜ,optimal_flip (optimal_min m),fun v k => h.2 v k,fun _ k y => y (h.1 k)⟩

/-- Minima containing L and avoiding R have capacity at least that of W.
    In the application L and R are nonempty subsets of the terminals. -/
def Barrier (G : Network V) (L R W : Set V) :=
  Oriented W L R ∧ ∀ Z, Oriented Z L R → cost G W ≤ cost G Z

theorem Barrier.meet (b : Barrier G L R W) (inside : s ∈ W ∧ u ∈ W)
    (f : Optimal G s u U) (side : Oriented U L R) : Optimal G s u (U ∩ W) := by
  have q := b.2 _ (side.union b.1)
  have e := (inequalities G U W).1
  have cut : crosses (U ∩ W) s u := by
    rcases f.1 with m|m
    · exact Or.inl ⟨⟨m.1,inside.1⟩,fun z => m.2 z.1⟩
    exact Or.inr ⟨⟨m.1,inside.2⟩,fun z => m.2 z.1⟩
  exact ⟨cut,fun Z h => le_trans (by omega : cost G (U ∩ W) ≤ cost G U) (f.2 Z h)⟩

theorem Barrier.join (b : Barrier G L R W) (outside : s ∉ W ∧ u ∉ W)
    (f : Optimal G s u U) (side : Oriented U L R) : Optimal G s u (U ∪ W) := by
  have q := b.2 (U ∩ W) ⟨fun _ m => ⟨side.1 m,b.1.1 m⟩,fun v k z => side.2 v k z.1⟩
  have e := (inequalities G U W).1
  have cut : crosses (U ∪ W) s u := by
    rcases f.1 with m|m
    · exact Or.inl ⟨Or.inl m.1,fun z => z.elim m.2 outside.2⟩
    exact Or.inr ⟨Or.inl m.1,fun z => z.elim m.2 outside.1⟩
  exact ⟨cut,fun Z h => le_trans (by omega : cost G (U ∪ W) ≤ cost G U) (f.2 Z h)⟩

/-- L, R are the two outer terminal sets. L' is the inner left set at
    the start of the y projection, R' the inner right set of the x projection.
    X,Y are the two anchors. No equality of witnesses is required. -/
theorem overlap (left : L ⊆ L') (right : R ⊆ R')
    (wall : Barrier G L R W) (nw : Oriented W L' R') (xw : X ∈ W) (yw : Y ∉ W)
    (cheap : ∀ Z, crosses Z s u → cost G W ≤ cost G Z)
    (overlapHit : Witness G s u L' R') :
    Sep G s u (insert X L) (insert Y R) ↔
      Sep G s u (insert X L) R' ∧ Sep G s u L' (insert Y R) := by
  rw [← witness_iff,← witness_iff,← witness_iff]
  have xside : Oriented W (insert X L) R' :=
    ⟨fun _ h => h.elim (fun e => e.symm ▸ xw) (fun k => nw.1 (left k)),nw.2⟩
  have yside : Oriented W L' (insert Y R) :=
    ⟨nw.1,fun z h => h.elim (fun e => e.symm ▸ yw) (fun m => nw.2 z (right m))⟩
  have full : Oriented W (insert X L) (insert Y R) := ⟨xside.1,yside.2⟩
  by_cases cross : crosses W s u
  · have opt : Optimal G s u W := ⟨cross,cheap⟩
    exact iff_of_true ⟨W,opt,full⟩ ⟨⟨W,opt,xside⟩,⟨W,opt,yside⟩⟩
  obtain ⟨V0,r,l⟩ := overlapHit
  have lo : Oriented V0 L R := ⟨fun _ m => l.1 (left m),fun z k => l.2 z (right k)⟩
  by_cases sW : s ∈ W
  · have m : s ∈ W ∧ u ∈ W :=
      ⟨sW,Classical.byContradiction (fun z => cross (.inl ⟨sW,z⟩))⟩
    have yy : Witness G s u L' (insert Y R) :=
      ⟨V0 ∩ W,wall.meet m r lo,fun _ h => ⟨l.1 h,yside.1 h⟩,fun z h e => yside.2 z h e.2⟩
    constructor
    · rintro ⟨A,a,k⟩
      have ka : Oriented A L R :=
        ⟨fun _ h => k.1 (.inr h),fun z j => k.2 z (.inr j)⟩
      exact ⟨⟨A ∩ W,wall.meet m a ka,fun _ h => ⟨k.1 h,xside.1 h⟩,
        fun z h e => nw.2 z h e.2⟩,yy⟩
    · rintro ⟨⟨A,a,k⟩,_⟩
      have ka : Oriented A L R :=
        ⟨fun _ h => k.1 (.inr h),fun z j => k.2 z (right j)⟩
      exact ⟨A ∩ W,wall.meet m a ka,fun _ h => ⟨k.1 h,xside.1 h⟩,
        fun z h e => yside.2 z h e.2⟩
  · have m : s ∉ W ∧ u ∉ W := ⟨sW,fun z => cross (.inr ⟨z,sW⟩)⟩
    have xx : Witness G s u (insert X L) R' :=
      ⟨V0 ∪ W,wall.join m r lo,fun _ h => .inr (xside.1 h),
       fun z h e => e.elim (l.2 z h) (nw.2 z h)⟩
    constructor
    · rintro ⟨A,a,k⟩
      have ka : Oriented A L R :=
        ⟨fun _ h => k.1 (.inr h),fun z j => k.2 z (.inr j)⟩
      exact ⟨xx,⟨A ∪ W,wall.join m a ka,fun _ h => .inr (nw.1 h),
        fun z h e => e.elim (k.2 z h) (yside.2 z h)⟩⟩
    · rintro ⟨_,⟨A,a,k⟩⟩
      have ka : Oriented A L R :=
        ⟨fun _ h => k.1 (left h),fun z j => k.2 z (.inr j)⟩
      exact ⟨A ∪ W,wall.join m a ka,fun _ h => .inr (xside.1 h),
        fun z h e => e.elim (k.2 z h) (yside.2 z h)⟩

end

#print axioms FastCuts.overlap
end FastCuts
