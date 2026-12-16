import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Prod

/-! A counting argument for reachability covers. The colour sets attached to
siblings must shrink and become disjoint. A uniform bound on the exceptional
letters at each context replaces an infinite Ramsey argument. -/

namespace ForestCost
open Finset
open scoped BigOperators
noncomputable section
open Classical

variable {V : Type*} [Fintype V] {d h : ℕ}

theorem union_cap {I : Type*} {A : Type*} [DecidableEq A] (s : Finset I)
    (f : I → Finset A) (b : ℕ) (bound : ∀ i ∈ s, (f i).card ≤ b) :
    (s.biUnion f).card ≤ s.card * b := by
  have q := sum_le_card_nsmul s (fun i ↦ (f i).card) b bound
  exact card_biUnion_le.trans q

omit [Fintype V] in
/-- If every unordered pair is charged at least once and each vertex gets
at most b charges, the group has at most 2b+1 elements. -/
theorem charge (s : Finset V) (next : V → Finset V) (b : ℕ)
    (bound : ∀ i ∈ s, (next i).card ≤ b)
    (pair : ∀ a ∈ s, ∀ c ∈ s, a ≠ c → c ∈ next a ∨ a ∈ next c) :
    s.card ≤ 2*b+1 := by
  let f := fun i ↦ ({i} : Finset V) ×ˢ next i
  let p := s.biUnion f
  let diag := s.image fun a ↦ (a,a)
  have pb : p.card ≤ s.card * b :=
    union_cap s f b (fun i g ↦ by simpa [f] using bound i g)
  have sub : s ×ˢ s ⊆ (p ∪ p.image Prod.swap) ∪ diag := by
    rintro ⟨a,c⟩ k
    obtain ⟨u,v⟩ := mem_product.mp k
    by_cases e : a = c
    · subst c
      exact mem_union.mpr (.inr (mem_image.mpr ⟨a,u,rfl⟩))
    refine mem_union.mpr (.inl (mem_union.mpr ?_))
    rcases pair a u c v e with l|r
    · exact .inl (mem_biUnion.mpr ⟨a,u,mem_product.mpr ⟨mem_singleton_self a,l⟩⟩)
    exact .inr (mem_image.mpr ⟨(c,a),mem_biUnion.mpr
      ⟨c,v,mem_product.mpr ⟨mem_singleton_self c,r⟩⟩,rfl⟩)
  have z := (card_le_card sub).trans (card_union_le _ _)
  rw [card_product] at z
  have u := card_union_le p (p.image Prod.swap)
  have v : (p.image Prod.swap).card ≤ p.card := card_image_le
  have w : diag.card ≤ s.card := card_image_le
  by_cases e : s.card = 0
  · omega
  refine Nat.le_of_mul_le_mul_left (a:=s.card) (b:=2*b+1) (c:=s.card) ?_ (by omega)
  rw [Nat.mul_add,← Nat.mul_assoc, Nat.mul_comm s.card 2, Nat.mul_assoc, Nat.mul_one]
  omega

/-- The maximum number of letters with too few surviving colours. -/
def loss (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 2^d * (2 * loss d n + 1)

def Bad (S : List V → V → Finset (Fin d)) (p : List V) (i : ℕ) :=
  univ.filter fun a ↦ a ∉ p ∧ (S p a).card < 2^i

/-- Conditions at an arbitrary context. Only letters fresh in that context
are used. A colour preserving one branch cannot also preserve the other. -/
def Fork (S : List V → V → Finset (Fin d)) (h : ℕ) :=
  (∀ (p : List V), p.length ≤ h → ∀ a, a ∉ p → (S p a).Nonempty) ∧
  ∀ (p : List V), p.length < h → ∀ a b, a ∉ p → b ∉ p → a ≠ b →
    S (b :: p) a ⊆ S p a ∧ S (a :: p) b ⊆ S p b ∧
    Disjoint (S (b :: p) a) (S (a :: p) b)

theorem few_bad {S : List V → V → Finset (Fin d)} (ok : Fork S h) (i : ℕ)
    (p : List V) (length : p.length + i = h) :
    (Bad S p i).card ≤ loss d i := by
  induction i generalizing p with
  | zero =>
    rw [loss]
    suffices Bad S p 0 = ∅ by simp [this]
    apply Finset.eq_empty_of_forall_notMem
    intro a z
    obtain ⟨fresh,c⟩ := (mem_filter.mp z).2
    have v := card_pos.mpr (ok.1 p (by omega) a fresh)
    simp only [pow_zero] at c
    omega
  | succ i ih =>
    let grp := fun c : Finset (Fin d) ↦ (Bad S p (i+1)).filter fun a ↦ S p a = c
    have covered : Bad S p (i+1) ⊆ univ.biUnion grp := by
      intro a t
      exact mem_biUnion.mpr ⟨S p a,mem_univ _,mem_filter.mpr ⟨t,rfl⟩⟩
    have bound : ∀ c ∈ univ, (grp c).card ≤ 2 * loss d i + 1 := by
      intro c _
      apply charge (grp c) (fun a ↦ Bad S (a :: p) i) (loss d i)
      · exact fun a _ ↦ ih (a :: p) (by simp; omega)
      intro a u b v ne
      obtain ⟨ua,sa⟩ := mem_filter.mp u
      obtain ⟨ub,sb⟩ := mem_filter.mp v
      obtain ⟨fa,ka⟩ := (mem_filter.mp ua).2
      obtain ⟨fb,_⟩ := (mem_filter.mp ub).2
      obtain ⟨l,r,dis⟩ := ok.2 p (by omega) a b fa fb ne
      have one : S (b :: p) a ∪ S (a :: p) b ⊆ S p a :=
        union_subset l (by rw [sa]; exact sb ▸ r)
      have small := card_le_card one
      rw [card_union_of_disjoint dis] at small
      rw [pow_succ] at ka
      by_cases z : (S (a :: p) b).card < 2^i
      · exact .inl (mem_filter.mpr ⟨mem_univ _,by simp [fb,Ne.symm ne],z⟩)
      exact .inr (mem_filter.mpr ⟨mem_univ _,by simp [fa,ne],by omega⟩)
    have cap := union_cap univ grp _ bound
    rw [card_univ,Fintype.card_finset,Fintype.card_fin] at cap
    rw [loss]
    exact (card_le_card covered).trans cap

theorem palette_bound {S : List V → V → Finset (Fin d)} (ok : Fork S h)
    (size : loss d h < Fintype.card V) : 2^h ≤ d := by
  by_contra! lt
  have every : univ ⊆ Bad S [] h := by
    intro a u
    have cap := card_le_univ (S [] a)
    rw [Fintype.card_fin] at cap
    exact mem_filter.mpr ⟨u,by simp,lt_of_le_of_lt cap lt⟩
  have b := (card_le_card every).trans (few_bad ok h [] (by simp))
  rw [card_univ] at b
  omega

end
end ForestCost

#print axioms ForestCost.charge
#print axioms ForestCost.few_bad
#print axioms ForestCost.palette_bound
