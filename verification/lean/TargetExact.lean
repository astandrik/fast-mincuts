import TargetUpper

/-! Sharpness for antichain targets. Here we use exactly the roots, including
any harmless isolated vertices, and require coverage only to those targets. -/

namespace ForestCost.Targets
open Relation Finset Words
noncomputable section
open Classical

variable {V : Type*} {r : V → V → Prop} {n d h : ℕ}

def roots (r : V → V → Prop) [Fintype V] :=
  univ.filter fun x ↦ ∀ y, ¬r x y

theorem roots_anti [Fintype V] (r : V → V → Prop) : Anti r (roots r) := by
  intro x a y _ w
  exact w.cases_head.resolve_right fun ⟨z,e,_⟩ ↦ (mem_filter.mp a).2 z e

theorem graded_dag (g : Graded r h) :
    (∀ v, ¬r v v) ∧ ∀ a b, ReflTransGen r a b → ReflTransGen r b a → a = b := by
  obtain ⟨l,_,arc⟩ := g
  have dec : ∀ a b, ReflTransGen r a b → l b ≤ l a := by
    intro a b w
    induction w with
    | refl => exact le_rfl
    | tail _ e ih => have := arc _ _ e; omega
  constructor
  · intro v e
    have := arc _ _ e
    omega
  intro a b p q
  rcases p.cases_head with h|⟨x,e,u⟩
  · exact h
  have := arc _ _ e
  have lo := dec _ _ u
  have hi := dec _ _ q
  omega

theorem pad {R : Finset V} (le : d ≤ n)
    (c : ∃ f : Fin d → V → V → Prop, Serves r R f) :
    ∃ g : Fin n → V → V → Prop, Serves r R g := by
  obtain ⟨f,c⟩ := c
  let g := fun j x y ↦ ∃ i, Fin.castLE le i = j ∧ f i x y
  have sub : ∀ j, g j ≤ r := by
    rintro _ x y ⟨i,_,e⟩
    exact c.1 i x y e
  refine ⟨g,sub,?_,?_⟩
  · rintro _ x y z ⟨i,u,p⟩ ⟨k,v,q⟩
    have eq : i = k := Fin.ext (congrArg (@Fin.val n) (u.trans v.symm))
    subst k
    exact c.2.1 i x y z p q
  intro x y g0
  constructor
  · intro a
    obtain ⟨i,b⟩ := (c.2.2 _ _ g0).mp a
    exact ⟨Fin.castLE le i,ReflTransGen.mono (show f i ≤ g (Fin.castLE le i) from
      fun _ _ e ↦ ⟨i,rfl,e⟩) _ _ b⟩
  rintro ⟨j,b⟩
  exact ReflTransGen.mono (sub j) _ _ b

variable {A : Type} [LinearOrder A]
variable {a b : A} {p : List A} {f : Fin d → Vertex A h → Vertex A h → Prop}

theorem forced_parent (cover : ∀ i x y, f i x y → Step x y)
    (fresh : a ∉ p) (ne : a ≠ b) {i : Fin d} (t : i ∈ palette f (b::p) a) :
    i ∈ palette f p a ∧
      ∃ v u, v.val = Words.key (b::p) a ∧ u.val = Words.key p a ∧ f i v u := by
  obtain ⟨v,w,ev,ew,path⟩ := (mem_filter.mp t).2
  rcases path.cases_head with eq | ⟨u,e,wk⟩
  · subst w
    have k := size (b::p) a
    rw [← ev,ew] at k
    simp at k
  have g := cover i _ _ e
  have j : u.val = Words.key p a := by
    rcases choices ev g with k|k
    · exact k
    have a0 : a ∈ w.val := by rw [ew]; simp
    have mono : f i ≤ Step := cover i
    have c := support (ReflTransGen.mono mono _ _ wk) a a0
    rw [k,letters] at c
    exact (c.elim ne fresh).elim
  exact ⟨mem_filter.mpr ⟨mem_univ _,u,w,j,ew,wk⟩,v,u,ev,j,e⟩

theorem child_member {i : Fin d} {v w : Vertex A h}
    (ev : v.val = Words.key p a) (ew : w.val = [a])
    (reach : ReflTransGen (f i) v w) : i ∈ palette f p a :=
  mem_filter.mpr ⟨mem_univ _,v,w,ev,ew,reach⟩

theorem root_fork [Fintype (Vertex A h)] (cover : Serves Step (roots Step) f) :
    Fork (palette f) h := by
  constructor
  · intro p hp a _
    let v := atWord p a hp
    let w : Vertex A h := atWord [] a (Nat.zero_le h)
    have path : ReflTransGen Step v w := follow (a:=a) (p:=p) (q:=[]) rfl rfl List.nil_suffix
    have root : w ∈ roots Step := by
      refine mem_filter.mpr ⟨mem_univ _,fun y e ↦ ?_⟩
      have k := shorter e
      have t : w.val.length = 1 := rfl
      omega
    obtain ⟨i,walk⟩ := (cover.2.2 v w root).mp path
    exact ⟨i,child_member rfl rfl walk⟩
  · intro p _ a b pa pb ne
    refine ⟨fun _ z ↦ (forced_parent cover.1 pa ne z).1,
      fun _ z ↦ (forced_parent cover.1 pb ne.symm z).1,disjoint_left.mpr ?_⟩
    intro i ia ib
    obtain ⟨v,u,ev,eu,e⟩ := (forced_parent cover.1 pa ne ia).2
    obtain ⟨w,t,ew,et,g⟩ := (forced_parent cover.1 pb ne.symm ib).2
    have vw : v = w := Subtype.ext (ev.trans (swap.trans ew.symm))
    subst w
    have ut := cover.2.1 _ _ _ _ e g
    have x : a ∈ u.val := by rw [eu,letters]; exact .inl rfl
    rw [ut,et,letters] at x
    exact x.elim ne pa



theorem roots_exact (h : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (r : V → V → Prop),
      Graded r h ∧ Binary r ∧ Width r (h+1) ∧ Anti r (roots r) ∧
      ∀ d, (∃ f : Fin d → V → V → Prop, Serves r (roots r) f) ↔ 2^h ≤ d := by
  let L := Fin (loss (2^h-1) h + 1)
  let _ : Fintype (Vertex L h) := allWords L h
  let s : Vertex L h → Vertex L h → Prop := Step
  have g : Graded s h := graded
  refine ⟨Vertex L h,inferInstance,s,g,binary,width,roots_anti s,fun d ↦ ⟨?_,?_⟩⟩
  · intro f0
    by_contra! lt
    obtain ⟨f,c⟩ := pad (show d ≤ 2^h-1 by omega) f0
    have big : loss (2^h-1) h < Fintype.card L := by simp [L]
    have c' := palette_bound (root_fork c) big
    have pos := Nat.two_pow_pos h
    omega
  intro le
  obtain ⟨ir,ag⟩ := graded_dag g
  exact pad le (antichain ir ag (h:=h) width (roots_anti s))

end
end ForestCost.Targets
#print axioms ForestCost.Targets.graded_dag
#print axioms ForestCost.Targets.root_fork
#print axioms ForestCost.Targets.roots_exact
