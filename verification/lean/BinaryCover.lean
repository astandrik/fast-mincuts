import WordLower
import Mathlib.Data.Fintype.BigOperators

/-! Sharp exponential dependence on height for binary DAGs. A level need
only decrease strictly, so input edges may skip levels in the upper bound. -/
namespace ForestCost
open Relation
variable {V : Type*} {h d n : ℕ} {r : V → V → Prop}

def Height (r : V → V → Prop) (h : ℕ) :=
  ∃ l : V → ℕ, (∀ x, l x ≤ h) ∧ ∀ x y, r x y → l y < l x

theorem Graded.height (p : Graded r h) : Height r h := by
  obtain ⟨l,b,g⟩ := p
  exact ⟨l,b,fun x y e ↦ by rw [g x y e]; exact Nat.lt_succ_self _⟩

/-- Extra colours can be empty forests. -/
theorem enlarge {I J : Type*} (φ : I → J) (inj : Function.Injective φ)
    {f : I → V → V → Prop} (c : Covers r f) : ∃ g : J → V → V → Prop, Covers r g := by
  let g := fun j x y ↦ ∃ i, φ i = j ∧ f i x y
  have sub : ∀ j, g j ≤ r := by
    rintro _ x y ⟨i,_,e⟩
    exact c.1 i x y e
  refine ⟨g,sub,?_,?_⟩
  · rintro _ x y z ⟨i,u,p⟩ ⟨k,v,q⟩
    obtain rfl := inj (u.trans v.symm)
    exact c.2.1 i x y z p q
  intro x y
  constructor
  · intro a
    obtain ⟨i,b⟩ := (c.2.2 _ _).mp a
    exact ⟨φ i,ReflTransGen.mono (show f i ≤ g (φ i) from
      fun _ _ e ↦ ⟨i,rfl,e⟩) _ _ b⟩
  rintro ⟨j,b⟩
  exact ReflTransGen.mono (sub j) _ _ b

theorem weaken (le : d ≤ n) (p : ∃ f : Fin d → V → V → Prop, Covers r f) :
    ∃ g : Fin n → V → V → Prop, Covers r g := by
  obtain ⟨f,c⟩ := p
  exact enlarge (Fin.castLE le) (fun _ _ k ↦ Fin.ext (congrArg (@Fin.val n) k)) c

theorem bit_cover (height : Height r h) (binary : Binary r) :
    ∃ f : (Fin h → Bool) → V → V → Prop, Covers r f := by
  obtain ⟨l,bound,lt⟩ := height
  choose a b par using binary
  let f := fun (c : Fin h → Bool) x y ↦ r x y ∧
    ∃ i, l x = i.val + 1 ∧ y = if c i then a x else b x
  have sub : ∀ c, f c ≤ r := fun _ _ _ k ↦ k.1
  have stable : ∀ (c z : Fin h → Bool) x y, ReflTransGen (f c) x y →
      (∀ i : Fin h, i.val < l x → c i = z i) → ReflTransGen (f z) x y := by
    intro c z x y p
    induction p using ReflTransGen.head_induction_on with
    | refl => exact fun _ ↦ .refl
    | @head x w e _ ih =>
      intro agree
      obtain ⟨arc,i,ix,k⟩ := e
      have dec := lt x w arc
      have eq := agree i (by omega)
      rw [eq] at k
      exact .head ⟨arc,i,ix,k⟩ (ih fun t j ↦ agree t (j.trans dec))
  refine ⟨f,sub,?_,?_⟩
  · rintro c x y z ⟨_,i,p,rfl⟩ ⟨_,j,q,rfl⟩
    have ij : i = j := Fin.ext (by omega)
    rw [ij]
  intro x y
  constructor
  · intro path
    induction path using ReflTransGen.head_induction_on with
    | refl => exact ⟨fun _ ↦ false,.refl⟩
    | @head x w e _ ih =>
      obtain ⟨c,t⟩ := ih
      have low := lt x w e
      have high := bound x
      let i : Fin h := ⟨l x - 1,by omega⟩
      have ix : l x = i.val+1 := by dsimp [i]; omega
      obtain ⟨v,hv⟩ : ∃ v : Bool, w = if v then a x else b x := by
        rcases par x w e with k|k
        · exact ⟨true,k⟩
        exact ⟨false,k⟩
      let z := Function.update c i v
      have iz : z i = v := Function.update_self _ _ _
      refine ⟨z,.head ⟨e,i,ix,by rw [iz]; exact hv⟩ (stable c z w y t ?_)⟩
      intro j hj
      have ne : j ≠ i := by rintro rfl; omega
      exact (Function.update_of_ne ne _ _).symm
  rintro ⟨c,xw⟩
  exact ReflTransGen.mono (sub c) _ _ xw

theorem binary_upper (height : Height r h) (binary : Binary r) :
    ∃ f : Fin (2^h) → V → V → Prop, Covers r f := by
  obtain ⟨f,c⟩ := bit_cover height binary
  have size : Fintype.card (Fin h → Bool) = 2^h := by
    rw [Fintype.card_pi_const,Fintype.card_bool]
  rw [← size]
  exact enlarge _ (Fintype.equivFin (Fin h → Bool)).injective c

/-- The graph itself is fixed before the number of colours is quantified. -/
theorem binary_exact (h : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (r : V → V → Prop),
      Graded r h ∧ Binary r ∧ Width r (h+1) ∧
      ∀ d, (∃ f : Fin d → V → V → Prop, Covers r f) ↔ 2^h ≤ d := by
  obtain ⟨V,fin,r,level,bin,w,no⟩ := Words.fewer h
  refine ⟨V,fin,r,level,bin,w,fun d ↦ ⟨?_,?_⟩⟩
  · intro k
    by_contra! lt
    exact no (weaken (by omega) k)
  exact fun le ↦ weaken le (binary_upper level.height bin)

end ForestCost

#print axioms ForestCost.enlarge
#print axioms ForestCost.binary_upper
#print axioms ForestCost.binary_exact
