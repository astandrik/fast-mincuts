import FanBudget
import WordCones

/-! The fork condition is a theorem about actual monochromatic paths.
The only inputs are the binary word DAG and a forest reachability cover. -/

namespace ForestCost.Words
open Finset Relation
noncomputable section
open Classical

variable {A : Type*} [LinearOrder A] {d h : ℕ} {a b : A} {p : List A}
variable {f : Fin d → Vertex A h → Vertex A h → Prop}

def palette (f : Fin d → Vertex A h → Vertex A h → Prop) (p : List A) (a : A) :=
  univ.filter fun i ↦ ∃ v w, v.val = key p a ∧ w.val = [a] ∧ ReflTransGen (f i) v w

theorem unique_parent (cover : Covers Step f)
    (fresh : a ∉ p) (ne : a ≠ b) {i : Fin d} (t : i ∈ palette f (b::p) a) :
    i ∈ palette f p a ∧
      ∃ v u, v.val = key (b::p) a ∧ u.val = key p a ∧ f i v u := by
  obtain ⟨v,w,ev,ew,path⟩ := (mem_filter.mp t).2
  rcases path.cases_head with eq | ⟨u,e,wk⟩
  · subst w
    have k := size (b::p) a
    rw [← ev,ew] at k
    simp at k
  have g := cover.1 i _ _ e
  have j : u.val = key p a := by
    rcases choices ev g with k|k
    · exact k
    have a0 : a ∈ w.val := by rw [ew]; simp
    have mono : f i ≤ Step := cover.1 i
    have c := support (ReflTransGen.mono mono _ _ wk) a a0
    rw [k,letters] at c
    exact (c.elim ne fresh).elim
  exact ⟨mem_filter.mpr ⟨mem_univ _,u,w,j,ew,wk⟩,v,u,ev,j,e⟩

theorem fork (cover : Covers Step f) : Fork (palette f) h := by
  constructor
  · intro p hp a _
    let v := atWord p a hp
    let w : Vertex A h := atWord [] a (Nat.zero_le h)
    have path : ReflTransGen Step v w := follow (a:=a) (p:=p) (q:=[]) rfl rfl List.nil_suffix
    obtain ⟨i,walk⟩ := (cover.2.2 v w).mp path
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,v,w,rfl,rfl,walk⟩⟩
  · intro p _ a b pa pb ne
    refine ⟨fun _ z ↦ (unique_parent cover pa ne z).1,
      fun _ z ↦ (unique_parent cover pb ne.symm z).1,disjoint_left.mpr ?_⟩
    intro i ia ib
    obtain ⟨v,u,ev,eu,e⟩ := (unique_parent cover pa ne ia).2
    obtain ⟨w,t,ew,et,g⟩ := (unique_parent cover pb ne.symm ib).2
    have vw : v = w := Subtype.ext (ev.trans (swap.trans ew.symm))
    subst w
    have ut := cover.2.1 _ _ _ _ e g
    have x : a ∈ u.val := by rw [eu,letters]; exact .inl rfl
    rw [ut,et,letters] at x
    exact x.elim ne pa

theorem bound [Fintype A] (big : loss d h < Fintype.card A)
    (cover : Covers Step f) : 2^h ≤ d :=
  palette_bound (fork cover) big

theorem fewer (h : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (r : V → V → Prop),
      Graded r h ∧ Binary r ∧ Width r (h+1) ∧
      ¬∃ f : Fin (2^h-1) → V → V → Prop, Covers r f := by
  let A := Fin (loss (2^h-1) h + 1)
  refine ⟨Vertex A h,allWords A h,Step,graded,binary,width,?_⟩
  rintro ⟨f,c⟩
  have big : loss (2^h-1) h < Fintype.card A := by simp [A]
  have r := bound big c
  have pos : 0 < 2^h := Nat.two_pow_pos h
  omega

end
end ForestCost.Words

#print axioms ForestCost.Words.unique_parent
#print axioms ForestCost.Words.fork
#print axioms ForestCost.Words.bound
#print axioms ForestCost.Words.fewer
