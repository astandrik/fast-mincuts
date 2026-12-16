import CutLogic

/-! A direct proof of the three-minimum-side intersection bound.
    Connectivity only enters through strict positivity on a nonempty side. -/
namespace FastCuts

open Set

variable {V : Type*} {E : Network V} {s a b c : V} {A B C P Q : Set V}

noncomputable section
open Classical

private def w (x y : Bool) : ℕ := if x = y then 0 else 1
private def one (x y z : Bool) := x && !y && !z
private def all (x y z : Bool) := x && y && z

private theorem single :
    ∀ a b c a' b' c' : Bool,
    w (one a b c) (one a' b' c') + w (one b a c) (one b' a' c') +
    w (one c a b) (one c' a' b') + w (all a b c) (all a' b' c') ≤
    w a a' + w b b' + w c c' := by decide +kernel

private def val (A : Set V) (x : V) := decide (x ∈ A)

private theorem delta (A : Set V) (x y : V) :
    (if crosses A x y then 1 else 0) = w (val A x) (val A y) := by
  by_cases i : x ∈ A <;> by_cases j : y ∈ A <;> simp [crosses,w,val,i,j]

private theorem one_eq (x : V) (A B C : Set V) :
    val (A \ (B ∪ C)) x = one (val A x) (val B x) (val C x) := by
  by_cases i : x ∈ A <;> by_cases j : x ∈ B <;> by_cases k : x ∈ C <;>
    simp [one,val,i,j,k]

private theorem all_eq (x : V) (A B C : Set V) :
    val (A ∩ B ∩ C) x = all (val A x) (val B x) (val C x) := by
  by_cases i : x ∈ A <;> by_cases j : x ∈ B <;> by_cases k : x ∈ C <;>
    simp [all,val,i,j,k]

theorem count_three (E : Network V) (A B C : Set V) :
    cost E (A \ (B ∪ C)) + cost E (B \ (A ∪ C)) +
    cost E (C \ (A ∪ B)) + cost E (A ∩ B ∩ C) ≤ cost E A + cost E B + cost E C := by
  induction E with
  | nil => simp [cost]
  | cons edge E ih =>
    obtain ⟨x,y⟩ := edge
    have h := single (val A x) (val B x) (val C x)
      (val A y) (val B y) (val C y)
    simp only [cost_cons,delta,one_eq,all_eq]
    omega

theorem three_minima (g : ConnectedAt E s) (ha : MinSide E s a A)
    (hb : MinSide E s b B) (hc : MinSide E s c C)
    (ua : a ∉ B ∪ C) (ub : b ∉ A ∪ C) (uc : c ∉ A ∪ B) :
    ¬(A ∩ B ∩ C).Nonempty := by
  intro nz
  have p := g _ (fun h => ha.2.1 h.1.1) nz
  have x := ha.2.2 (A \ (B ∪ C)) ⟨ha.1,ua⟩ (fun h => ha.2.1 h.1)
  have y := hb.2.2 (B \ (A ∪ C)) ⟨hb.1,ub⟩ (fun h => hb.2.1 h.1)
  have z := hc.2.2 (C \ (A ∪ B)) ⟨hc.1,uc⟩ (fun h => hc.2.1 h.1)
  have k := count_three E A B C
  omega

/-- Within a node all terminal values agree. -/
def EqualValues (E : Network V) (s : V) (T : Set V) : Prop :=
  ∀ ⦃a b : V⦄, a ∈ T → b ∈ T → ∀ ⦃A B : Set V⦄,
    MinSide E s a A → MinSide E s b B → cost E A = cost E B

def Hit (E : Network V) (s : V) (P Q : Set V) (a : V) : Prop :=
  ∃ A, MinSide E s a A ∧ Oriented A P Q

def Largest (E : Network V) (s : V) (P Q : Set V) (a : V) (A : Set V) : Prop :=
  MinSide E s a A ∧ Oriented A P Q ∧ ∀ B, MinSide E s a B → Oriented B P Q → B ⊆ A

theorem Oriented.union (h : Oriented A P Q) (k : Oriented B P Q) :
    Oriented (A ∪ B) P Q :=
  ⟨fun _ x => .inl (h.1 x),fun z x y => y.elim (h.2 z x) (k.2 z x)⟩

theorem largest_exists [Fintype V] (g : Hit E s P Q a) : ∃ A, Largest E s P Q a A := by
  classical
  let f := fun A : Set V => MinSide E s a A ∧ Oriented A P Q
  let s0 := Finset.univ.filter f
  have mem : ∀ A, A ∈ s0 ↔ f A := by intro A; simp [s0]
  obtain ⟨W,w,z⟩ := g
  let list := fun B : Set V => Finset.univ.filter (· ∈ B)
  have inside : ∀ x B, x ∈ list B ↔ x ∈ B := by intro x B; simp [list]
  obtain ⟨A,h,k⟩ := s0.exists_max_image (fun B => (list B).card)
    ⟨W,(mem W).mpr ⟨w,z⟩⟩
  obtain ⟨ha,hA⟩ := (mem A).mp h
  refine ⟨A,ha,hA,?_⟩
  intro B hb hB
  have um := (mem (A ∪ B)).mpr ⟨(min_inter_union ha hb hb.1).2,hA.union hB⟩
  have incl : list A ⊆ list (A ∪ B) := by
    intro x hx
    exact (inside x _).mpr (Or.inl ((inside x _).mp hx))
  have eq := Finset.eq_of_subset_of_card_le incl (k _ um)
  intro v hv
  apply (inside v A).mp
  rw [eq]
  exact (inside v _).mpr (.inr hv)

variable {T : Set V}

theorem Largest.absorb (q : EqualValues E s T) (at' : a ∈ T) (bt : b ∈ T)
    (ha : Largest E s P Q a A) (hb : Largest E s P Q b B) (ab : a ∈ B) :
    B ⊆ A := by
  have g := (min_inter_union ha.1 hb.1 ab).2
  have eq := q at' bt ha.1 g
  have union : MinSide E s a (A ∪ B) :=
    ⟨Or.inl ha.1.1,g.2.1,fun X aX sX => eq.ge.trans (ha.1.2.2 X aX sX)⟩
  exact fun _ h => ha.2.2 _ union (ha.2.1.union hb.2.1) (Or.inr h)

theorem covered_hit (q : EqualValues E s T) (at' : a ∈ T) (bt : b ∈ T)
    (ha : Largest E s P Q a A) (ba : b ∈ A) : Hit E s P Q b := by
  have eq : ∀ X, b ∈ X → s ∉ X → cost E A ≤ cost E X := by
    intro X bx sx
    by_contra bad
    have less := lt_of_not_ge bad
    have least : ∃ D, MinSide E s b D := by
      let good (n : ℕ) := ∃ C : Set V, b ∈ C ∧ s ∉ C ∧ cost E C = n
      have h : ∃ n, good n := ⟨_,X,bx,sx,rfl⟩
      obtain ⟨D,k,l,f⟩ := Nat.find_spec h
      exact ⟨D,k,l,fun U u v => f.le.trans (Nat.find_min' h ⟨U,u,v,rfl⟩)⟩
    obtain ⟨D,m⟩ := least
    exact less.not_ge ((q at' bt ha.1 m).le.trans (m.2.2 X bx sx))
  exact ⟨A,⟨ba,ha.1.2.1,eq⟩,ha.2.1⟩

def Mark (E : Network V) (s : V) (T P Q A : Set V) : Prop :=
  A = ∅ ∨ ∃ u ∈ T, Largest E s P Q u A

theorem Mark.sound (q : EqualValues E s T) (h : Mark E s T P Q A) (bt : b ∈ T)
    (ba : b ∈ A) : Hit E s P Q b := by
  rcases h with e | ⟨a,mem,large⟩
  · subst A
    exact ba.elim
  exact covered_hit q mem bt large ba

/-- At most two minimum sides suffice for one orientation in any equal-value
    class. No representative oracle is assumed. -/
theorem two_sides [Fintype V] (g : ConnectedAt E s) (p : P.Nonempty)
    (q : EqualValues E s T) (Q : Set V) :
    ∃ A B, Mark E s T P Q A ∧ Mark E s T P Q B ∧
      ∀ u ∈ T, Hit E s P Q u ↔ u ∈ A ∪ B := by
  have reverse : ∀ {A B : Set V}, Mark E s T P Q A → Mark E s T P Q B →
      ∀ u ∈ T, u ∈ A ∪ B → Hit E s P Q u :=
    fun {_ _} ha hb _ hu m => m.elim (ha.sound q hu) (hb.sound q hu)
  let H := fun v => v ∈ T ∧ Hit E s P Q v
  by_cases h : ∃ a, H a
  · obtain ⟨a,at',wa⟩ := h
    obtain ⟨A,ha⟩ := largest_exists wa
    have ma : Mark E s T P Q A := Or.inr ⟨a,at',ha⟩
    by_cases k : ∃ b, H b ∧ b ∉ A
    · obtain ⟨b,⟨bt,wb⟩,ba⟩ := k
      obtain ⟨B,hb⟩ := largest_exists wb
      have mb : Mark E s T P Q B := Or.inr ⟨b,bt,hb⟩
      refine ⟨A,B,ma,mb,fun c ct => ⟨?_,reverse ma mb c ct⟩⟩
      intro wc
      by_contra m
      obtain ⟨C,hc⟩ := largest_exists wc
      have ab : a ∉ B := fun e => ba (ha.absorb q at' bt hb e hb.1.1)
      have ac : a ∉ C := fun e => m (.inl (ha.absorb q at' ct hc e hc.1.1))
      have bc : b ∉ C := fun e => m (.inr (hb.absorb q bt ct hc e hc.1.1))
      obtain ⟨z,pz⟩ := p
      exact three_minima g ha.1 hb.1 hc.1 (fun v => v.elim ab ac)
        (fun v => v.elim ba bc) m ⟨z,⟨ha.2.1.1 pz,hb.2.1.1 pz⟩,hc.2.1.1 pz⟩
    refine ⟨A,A,ma,ma,fun b bt => ⟨?_,reverse ma ma b bt⟩⟩
    intro wb
    exact .inl (Classical.byContradiction fun e => k ⟨b,⟨bt,wb⟩,e⟩)
  have empty : Mark E s T P Q ∅ := .inl rfl
  exact ⟨∅,∅,empty,empty,fun x xt =>
    ⟨fun e => (h ⟨x,xt,e⟩).elim,reverse empty empty x xt⟩⟩

theorem four_sides [Fintype V] (g : ConnectedAt E s)
    (p : P.Nonempty) (q : Q.Nonempty) (t : EqualValues E s T) :
    ∃ A B C D, Mark E s T P Q A ∧ Mark E s T P Q B ∧
      Mark E s T Q P C ∧ Mark E s T Q P D ∧
      ∀ u ∈ T, Sep E s u P Q ↔ u ∈ (A ∪ B) ∪ (C ∪ D) := by
  obtain ⟨A,B,ha,hb,r⟩ := two_sides g p t Q
  obtain ⟨C,D,hc,hd,w⟩ := two_sides g q t P
  refine ⟨A,B,C,D,ha,hb,hc,hd,?_⟩
  intro u hu
  rw [Set.mem_union,← r _ hu,← w _ hu]
  constructor
  · rintro ⟨X,h,m|m⟩
    · exact .inl ⟨X,h,m⟩
    · exact .inr ⟨X,h,m⟩
  · rintro (⟨X,h,m⟩|⟨X,h,m⟩)
    · exact ⟨X,h,.inl m⟩
    · exact ⟨X,h,.inr m⟩

end

#print axioms FastCuts.three_minima
#print axioms FastCuts.four_sides

end FastCuts
