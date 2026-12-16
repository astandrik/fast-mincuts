import Synchronize
import TwoRoutes

/-! Every finite DAG of local width at most k admits a forest cover whose
size depends only on k. Edges point upwards in this file. -/

namespace ForestCost
open Relation

def limit : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | n+3 => 4 * ((n+3) * (limit (n+2) * limit (n+2)))

theorem limit_pos (k : ℕ) : 0 < limit k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 | 1 | 2 => decide
    | n+3 =>
      have a := ih (n+2) (by omega)
      rw [limit]
      exact Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (Nat.mul_pos a a))

namespace Routing
open Finset
variable {V : Type*} [PartialOrder V] [Fintype V] {k : ℕ} {p : V → V → V}

omit [Fintype V] in
theorem rename {C : Type*} [Fintype C] {d : ℕ} (size : Fintype.card C = d)
    (q : Sufficient V p k C) : Sufficient V p k (Fin d) := by
  obtain ⟨F,s,r⟩ := q
  let e := Fintype.equivFinOfCardEq size
  refine ⟨fun R i ↦ F R (e.symm i),fun R i ↦ s R _,?_⟩
  intro R v c x b
  obtain ⟨i,t⟩ := r R v c x b
  exact ⟨e i,by simpa using t⟩

theorem universal (progress : Progress p) (pos : 0 < k) :
    Sufficient V p k (Fin (limit k)) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => omega
    | 1 => exact rename (by simp [limit]) (chain_routes progress)
    | 2 => exact rename (by simp [limit]) (two_routes progress)
    | n+3 =>
      obtain ⟨F,m,q⟩ := ih (n+2) (by omega) (by omega)
      have s : Sufficient V p (n+3) (Colours (n+2) (Fin (limit (n+2)))) :=
        ⟨lift F,lifted_total,layer_routes progress (by omega) m q⟩
      exact rename (by rw [limit]; simp [Colours,Fintype.card_prod]) s

theorem on_graph (r : V → V → Prop) (pos : 0 < k)
    (ir : ∀ x, ¬r x x) (law : ∀ v y, v ≤ y ↔ ReflTransGen r v y) (w : Width r k) :
    ∃ f : Fin (limit k) → V → V → Prop, Covers r f := by
  have firstStep : ∀ v y, ∃ z, v < y → r v z ∧ v < z ∧ z ≤ y := by
    intro v y
    by_cases a : v < y
    · obtain ⟨z,e,t⟩ := ((law _ _).mp a.le).cases_head.resolve_left a.ne
      have ne : v ≠ z := by rintro rfl; exact ir v e
      exact ⟨z,fun _ ↦ ⟨e,lt_of_le_of_ne ((law _ _).mpr (.single e)) ne,(law _ _).mpr t⟩⟩
    exact ⟨v,fun z ↦ (a z).elim⟩
  choose p hp using firstStep
  have pr : Progress p := fun v y l ↦ (hp v y l).2
  obtain ⟨F,_,t⟩ := universal pr pos
  let f := fun i ↦ Move p (F univ i)
  have sub : ∀ i, f i ≤ r := by
    intro i x y e
    rw [e.2]
    exact (hp x _ e.1).1
  refine ⟨f,sub,fun _ _ _ _ a b ↦ a.2.trans b.2.symm,?_⟩
  intro v y
  constructor
  · intro path
    rcases ((law _ _).mpr path).eq_or_lt with e|l
    · subst y
      exact ⟨⟨0,limit_pos k⟩,.refl⟩
    have small : Cap (Seen univ v) k := by
      intro S q a
      exact w v S (fun x i ↦ (law v x).mp (seen_mem.mp (q i)).2.le)
        (fun x i z j h ↦ a x i z j ((law _ _).mpr h))
    exact t univ v small y (seen_mem.mpr ⟨mem_univ _,l⟩)
  rintro ⟨i,m⟩
  exact ReflTransGen.mono (sub i) _ _ m

end Routing

/-- No height, global-width, grading or degree assumption. There are no
shortcut arcs. Forests may share edges. -/
theorem height_free {V : Type*} [Fintype V] (r : V → V → Prop) {k : ℕ} (pos : 0 < k)
    (ir : ∀ x, ¬ r x x)
    (acyclic : ∀ x y, ReflTransGen r x y → ReflTransGen r y x → x = y)
    (localWidth : Width r k) : ∃ f : Fin (limit k) → V → V → Prop, Covers r f := by
  let _ : PartialOrder V := {
    le := ReflTransGen r
    le_refl := fun _ ↦ .refl
    le_trans := fun _ _ _ ↦ ReflTransGen.trans
    le_antisymm := acyclic
  }
  exact Routing.on_graph r pos ir (fun _ _ ↦ Iff.rfl) localWidth

end ForestCost

#print axioms ForestCost.Routing.universal
#print axioms ForestCost.Routing.on_graph
#print axioms ForestCost.height_free
