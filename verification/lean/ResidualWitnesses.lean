import CutTraces
import Mathlib.Data.Fintype.Option

/-! One fixed source-free terminal pattern, including the full pattern.
The small family preserves arbitrary exclusions and at most one positive
vertex request. Existence is proved by uncrossing, independently of flows.
The last lemma identifies the least sets given a closure representation. -/

namespace FastCuts.Trace
open Set TwoForests
noncomputable section
open Classical
variable {V : Type*} {G : Network V} {s u x y a b : V} {m : Node G s}
variable {U W A B D L H : Set V}

def Fiber (m : Node G s) (D U : Set V) :=
  tr m U = D ∧ s ∉ U ∧ cost G U = cost G m.val

def Want (i : Option V) (U : Set V) := ∀ z, i = some z → z ∈ U

def Match (m : Node G s) (D : Set V) (i : Option V) (U : Set V) :=
  Fiber m D U ∧ Want i U

variable [Fintype V]

theorem meet_fiber (proper : m ≠ ⊤) (d : D.Nonempty)
    (p : Fiber m D A) (q : Fiber m D B) :
    Fiber m D (A ∩ B) ∧ Fiber m D (A ∪ B) := by
  obtain ⟨v,e⟩ := d
  have va : v ∈ tr m A := p.1.symm ▸ e
  have vb : v ∈ tr m B := q.1.symm ▸ e
  have h := cluster_min proper va.1
  have ma : MinSide G s v A :=
    ⟨va.2,p.2.1,fun T j k ↦ p.2.2.le.trans (h.2.2 T j k)⟩
  have mb : MinSide G s v B :=
    ⟨vb.2,q.2.1,fun T j k ↦ q.2.2.le.trans (h.2.2 T j k)⟩
  obtain ⟨x,y⟩ := min_inter_union ma mb vb.2
  have value : ∀ Z, MinSide G s v Z → cost G Z = cost G m.val :=
    fun Z z ↦ le_antisymm (z.2.2 _ h.1 h.2.1) (h.2.2 Z z.1 z.2.1)
  have ia : ∀ z, z ∈ tr m A ↔ z ∈ D := fun _ ↦ by rw [p.1]
  have ib : ∀ z, z ∈ tr m B ↔ z ∈ D := fun _ ↦ by rw [q.1]
  refine ⟨⟨?_,x.2.1,value _ x⟩,⟨?_,y.2.1,value _ y⟩⟩
  · ext z
    exact ⟨fun j ↦ (ia z).mp ⟨j.1,j.2.1⟩,fun i ↦
      ⟨((ia z).mpr i).1,((ia z).mpr i).2,((ib z).mpr i).2⟩⟩
  · ext z
    exact ⟨fun j ↦ j.2.elim (fun l ↦ (ia z).mp ⟨j.1,l⟩)
      (fun r ↦ (ib z).mp ⟨j.1,r⟩),
      fun i ↦ ⟨((ia z).mpr i).1,.inl ((ia z).mpr i).2⟩⟩

theorem least_side (proper : m ≠ ⊤) (d : D.Nonempty) {i : Option V}
    (ne : ∃ U, Match m D i U) :
    ∃ W, Match m D i W ∧ ∀ U, Match m D i U → W ⊆ U := by
  let f := Finset.univ.filter (Match m D i)
  have mem : ∀ Z, Z ∈ f ↔ Match m D i Z := fun _ ↦ by simp [f]
  obtain ⟨A,u⟩ := ne
  obtain ⟨W,hw,small⟩ := Finset.exists_min_image f
    (fun z : Set V ↦ (Finset.univ.filter fun x ↦ x ∈ z).card) ⟨A,(mem A).mpr u⟩
  have w := (mem W).mp hw
  refine ⟨W,w,?_⟩
  intro U t
  have p : Match m D i (W ∩ U) :=
    ⟨(meet_fiber proper d w.1 t.1).1,fun v h ↦ ⟨w.2 v h,t.2 v h⟩⟩
  by_contra no
  have lt : ∀ {X Y : Set V}, X ⊂ Y →
      (Finset.univ.filter fun z ↦ z ∈ X).card < (Finset.univ.filter fun z ↦ z ∈ Y).card := by
    intro X Y q
    refine Finset.card_lt_card ?_
    simp only [Finset.ssubset_def]
    refine ⟨fun z g ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ z,q.1 (Finset.mem_filter.mp g).2⟩,?_⟩
    intro bad
    exact q.2 fun z k ↦ (Finset.mem_filter.mp (bad (Finset.mem_filter.mpr
      ⟨Finset.mem_univ z,k⟩))).2
  have strict : W ∩ U ⊂ W := ⟨inter_subset_left,fun g ↦ no fun _ h ↦ (g h).2⟩
  exact Nat.not_lt_of_le (small _ ((mem _).mpr p)) (lt strict)

/-- A single family works for all ordered pairs, both membership bits
and all implications used in ranking. Infeasible requests need no entry. -/
theorem samples (proper : m ≠ ⊤) (d : D.Nonempty) :
    ∃ f : Finset (Set V), f.card ≤ Fintype.card V + 1 ∧
      (∀ W ∈ f, Fiber m D W) ∧
      ∀ (i : Option V) (B : Set V),
        (∃ W, Fiber m D W ∧ Want i W ∧ ∀ z ∈ B, z ∉ W) ↔
        (∃ W ∈ f, Want i W ∧ ∀ z ∈ B, z ∉ W) := by
  let possible (i : Option V) := ∃ W, Match m D i W
  let slots := Finset.univ.filter possible
  have get : ∀ i, i ∈ slots ↔ possible i := fun _ ↦ by simp [slots]
  have pick : ∀ i : Option V, ∃ W, possible i →
      Match m D i W ∧ ∀ U, Match m D i U → W ⊆ U := by
    intro i
    by_cases h : possible i
    · obtain ⟨W,w⟩ := least_side proper d h
      exact ⟨W,fun _ ↦ w⟩
    exact ⟨∅,fun q ↦ (h q).elim⟩
  choose g hg using pick
  refine ⟨slots.image g,?_,?_,?_⟩
  · have t := Finset.card_le_univ slots
    rw [Fintype.card_option] at t
    exact le_trans Finset.card_image_le t
  · intro W k
    obtain ⟨i,h,rfl⟩ := Finset.mem_image.mp k
    exact (hg i ((get i).mp h)).1.1
  · intro i B
    constructor
    · rintro ⟨W,w,a,b⟩
      have q : possible i := ⟨W,w,a⟩
      exact ⟨g i,Finset.mem_image.mpr ⟨i,(get i).mpr q,rfl⟩,(hg i q).1.2,
        fun z k l ↦ b z k ((hg i q).2 W ⟨w,a⟩ l)⟩
    rintro ⟨W,k,o,r⟩
    obtain ⟨j,h,rfl⟩ := Finset.mem_image.mp k
    exact ⟨_,(hg j ((get j).mp h)).1.1,o,r⟩

end
end FastCuts.Trace

namespace FastCuts.Residual
open Set Relation
variable {V : Type*} {r : V → V → Prop} {A B U : Set V} {v : V}

def Closed (r : V → V → Prop) (A B U : Set V) :=
  A ⊆ U ∧ (∀ z ∈ B, z ∉ U) ∧ ∀ a b, a ∈ U → r a b → b ∈ U

def Reach (r : V → V → Prop) (A : Set V) := {z | ∃ x ∈ A, ReflTransGen r x z}

theorem least (h : Closed r A B U) :
    Closed r A B (Reach r A) ∧ Reach r A ⊆ U := by
  have low : Reach r A ⊆ U := by
    rintro z ⟨x,g,p⟩
    induction p with
    | refl => exact h.1 g
    | tail _ e ih => exact h.2.2 _ _ ih e
  refine ⟨⟨fun x a ↦ ⟨x,a,.refl⟩,fun v m j ↦ h.2.1 v m (low j),?_⟩, low⟩
  rintro a b ⟨x,g,t⟩ e
  exact ⟨x,g,.tail t e⟩

theorem with_vertex (h : Closed r A B U) (p : v ∈ U) :
    Closed r A B (Reach r A ∪ Reach r {v}) ∧
    v ∈ Reach r A ∪ Reach r {v} ∧ Reach r A ∪ Reach r {v} ⊆ U := by
  have t : Closed r (insert v A) B U :=
    ⟨fun z k ↦ k.elim (fun e ↦ e.symm ▸ p) (fun l ↦ h.1 l),h.2⟩
  have e : Reach r (insert v A) = Reach r A ∪ Reach r {v} := by
    ext w
    constructor
    · rintro ⟨x,hx,g⟩
      rcases hx with hv|ha
      · exact .inr ⟨x,hv,g⟩
      exact .inl ⟨x,ha,g⟩
    rintro (⟨x,a,g⟩|⟨x,i,g⟩)
    · exact ⟨x,.inr a,g⟩
    exact ⟨x,.inl i,g⟩
  rw [← e]
  obtain ⟨z,l⟩ := least t
  exact ⟨⟨fun _ k ↦ z.1 (.inr k),z.2⟩,z.1 (.inl rfl),l⟩

end FastCuts.Residual

#print axioms FastCuts.Trace.meet_fiber
#print axioms FastCuts.Trace.least_side
#print axioms FastCuts.Trace.samples
#print axioms FastCuts.Residual.least
#print axioms FastCuts.Residual.with_vertex
