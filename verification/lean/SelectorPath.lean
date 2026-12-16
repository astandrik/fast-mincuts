import Strata

/-! A colour selects a target at each vertex, then follows the fixed first
parent towards that target. The prefix lemma allows a second parameter to
be chosen after a width drop, without changing any earlier edge. -/
namespace ForestCost.Routing
open Finset Relation
noncomputable section
open Classical
variable {V : Type*} [PartialOrder V]
variable {R S A B H I : Finset V} {x y z v w : V} {k j t : ℕ}


def Progress (p : V → V → V) := ∀ v x, v < x → v < p v x ∧ p v x ≤ x
def Move (p : V → V → V) (f : V → V) (v w : V) := v < f v ∧ w = p v (f v)
abbrev Walk (p : V → V → V) (f : V → V) := ReflTransGen (Move p f)
variable {p : V → V → V} {f g : V → V}

theorem ordered (h : Progress p) (a : Walk p f v w) : v ≤ w := by
  induction a with
  | refl => exact le_rfl
  | tail _ e ih => exact ih.trans (e.2.symm ▸ (h _ _ e.1).1.le)

theorem follow_until (h : Progress p) (m : Walk p f v x) (D : V → Prop) :
    ∃ w, v ≤ w ∧ w ≤ x ∧ (w = x ∨ ¬D w) ∧
      ∀ g, (∀ z, v ≤ z → z < x → D z → g z = f z) → Walk p g v w := by
  induction m using ReflTransGen.head_induction_on with
  | refl => exact ⟨_,le_rfl,le_rfl,.inl rfl,fun _ _ ↦ .refl⟩
  | @head z u e t ih =>
    have zu : z < u := by rw [e.2]; exact (h _ _ e.1).1
    have zx := zu.trans_le (ordered h t)
    by_cases d : D z
    · obtain ⟨w,l,r,s,keep⟩ := ih
      refine ⟨w,zu.le.trans l,r,s,fun g same ↦ ?_⟩
      have step : Move p g z u := by
        unfold Move
        rw [same z le_rfl zx d]
        exact e
      exact .head step (keep g fun a b ↦ same a (zu.le.trans b))
    exact ⟨z,le_rfl,zx.le,.inr d,fun _ _ ↦ .refl⟩

theorem imitate (h : Progress p) (m : Walk p f v x)
    (same : ∀ z, v ≤ z → z < x → g z = f z) : Walk p g v x := by
  obtain ⟨w,_,_,d,k⟩ := follow_until h m (fun _ ↦ True)
  obtain rfl := d.resolve_right (fun n ↦ n trivial)
  exact k g fun z l t _ ↦ same z l t

abbrev Policy (V : Type*) (C : Type*) := Finset V → C → V → V

/-- A policy makes a valid choice even on colours not used for a given target.
This matters for the phase before the common entry vertex. -/
def Total {C : Type*} (f : Policy V C) :=
  ∀ R c v, (Seen R v).Nonempty → f R c v ∈ Seen R v

def Routes {C : Type*} (p : V → V → V) (f : Policy V C) (k : ℕ) :=
  ∀ R v, Cap (Seen R v) k → ∀ x ∈ Seen R v, ∃ c, Walk p (f R c) v x

def Sufficient (V : Type*) [PartialOrder V] (p : V → V → V) (k : ℕ) (C : Type*) :=
  ∃ f : Policy V C, Total f ∧ Routes p f k

variable [Fintype V]

theorem inevitable (h : Progress p) (a : v ≤ x)
    (inc : ∀ z, v ≤ z → z < x → z < f z ∧ f z ≤ x) : Walk p f v x := by
  let size := fun z : V ↦ (Seen univ z).card
  suffices aux : ∀ n, ∀ w, size w = n → v ≤ w → w ≤ x → Walk p f w x from
    aux (size v) v rfl le_rfl a
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w wn low hi
    rcases hi.eq_or_lt with rfl|lt
    · exact .refl
    obtain ⟨l,r⟩ := inc w low lt
    obtain ⟨e,u⟩ := h _ _ l
    have small : Seen univ (p w (f w)) ⊂ Seen univ w := by
      refine ⟨(seen_up e.le).1,fun g ↦ ?_⟩
      have z := seen_mem.mp (g (seen_mem.mpr ⟨mem_univ _,e⟩))
      exact lt_irrefl _ z.2
    have ne : size (p w (f w)) < n := by rw [← wn]; exact card_lt_card small
    exact .head ⟨l,rfl⟩ (ih _ ne _ rfl (low.trans e.le) (u.trans r))

omit [Fintype V] in
theorem cap_one (c : Cap S 1) (i : x ∈ S) (j : y ∈ S) : x ≤ y ∨ y ≤ x := by
  by_contra! n
  have b : Independent ({x,y} : Finset V) := by
    intro u g v t h
    simp only [mem_insert,mem_singleton] at g t
    rcases g with rfl|rfl <;> rcases t with rfl|rfl <;>
      first | rfl | exact (n.1 h).elim | exact (n.2 h).elim
  have bound := c _ (insert_subset i (singleton_subset_iff.mpr j)) b
  have eq := card_le_one.mp bound x (by simp) y (by simp)
  exact n.1 eq.le

def last (S : Finset V) (v : V) :=
  if h : S.Nonempty then (exists_min_image S priority h).choose else v

omit [Fintype V] in
theorem last_best (h : S.Nonempty) (v : V) :
    last S v ∈ S ∧ ∀ z ∈ S, priority (last S v) ≤ priority z := by
  rw [last,dif_pos h]
  exact (exists_min_image S priority h).choose_spec

theorem chain_routes (h : Progress p) : Sufficient V p 1 Unit := by
  refine ⟨fun R _ v ↦ last (Seen R v) v,fun _ _ v a ↦ (last_best a v).1,?_⟩
  intro R v c x i
  refine ⟨(),inevitable h (seen_mem.mp i).2.le ?_⟩
  intro z l t
  have xz := seen_mem.mpr ⟨(seen_mem.mp i).1,t⟩
  have ne : (Seen R z).Nonempty := ⟨x,xz⟩
  have m := (last_best ne z).1
  refine ⟨(seen_mem.mp m).2,?_⟩
  rcases cap_one (c.sub (seen_up l).1) m xz with b|b
  · exact b
  exact (p_inj (le_antisymm ((last_best ne z).2 x xz) (p_mono b))).le

end
end ForestCost.Routing

#print axioms ForestCost.Routing.follow_until
#print axioms ForestCost.Routing.inevitable
#print axioms ForestCost.Routing.chain_routes
