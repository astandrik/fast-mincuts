import StableFront
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Powerset

/-! Coding one target's successive ranks along a route by prefix popcounts.
The order used to rank the targets is fixed globally. -/
namespace ForestCost.Targets
open Finset Relation Routing
noncomputable section
open Classical

variable {V : Type*} {d h : ℕ} {r : V → V → Prop} {R S : Finset V} {v w x y : V}

/-- We still require input arcs and one parent per colour. The equation
for reachability is required only for pairs with their ancestor in R. -/
def Serves {I : Type*} (r : V → V → Prop) (R : Finset V) (f : I → V → V → Prop) :=
  (∀ i x y, f i x y → r x y) ∧
  (∀ i x y z, f i x y → f i x z → y = z) ∧
  ∀ v x, x ∈ R → (ReflTransGen r v x ↔ ∃ i, ReflTransGen (f i) v x)

def View (r : V → V → Prop) (R : Finset V) (v : V) :=
  R.filter fun x ↦ ReflTransGen r v x ∧ v ≠ x

theorem visible : x ∈ View r R v ↔ x ∈ R ∧ ReflTransGen r v x ∧ v ≠ x := mem_filter

def prefixSet (S : Finset V) := range (S.card - 1)

theorem prefix_mono (i : S ⊆ R) : prefixSet S ⊆ prefixSet R :=
  range_mono (Nat.sub_le_sub_right (card_le_card i) 1)

variable [Fintype V]

def key (x : V) := (Fintype.equivFin V) x
def smaller (R : Finset V) (x : V) := R.filter fun y ↦ key y < key x

theorem smaller_mono (i : S ⊆ R) : smaller S x ⊆ smaller R x :=
  fun _ k ↦ mem_filter.mpr ⟨i (mem_filter.mp k).1,(mem_filter.mp k).2⟩

theorem rank_lt (a : x ∈ S) : (smaller S x).card < S.card := by
  apply card_lt_card
  exact ⟨filter_subset _ _,fun i ↦ lt_irrefl _ (mem_filter.mp (i a)).2⟩

theorem rank_strict (a : x ∈ S) (le : key x < key y) :
    (smaller S x).card < (smaller S y).card := by
  have sub : smaller S x ⊆ smaller S y := fun _ i ↦
    mem_filter.mpr ⟨(mem_filter.mp i).1,((mem_filter.mp i).2).trans le⟩
  exact card_lt_card ⟨sub,fun bad ↦ lt_irrefl _
    (mem_filter.mp (bad (show x ∈ smaller S y from mem_filter.mpr ⟨a,le⟩))).2⟩

theorem unique_rank (a : x ∈ S) (b : y ∈ S)
    (e : (smaller S x).card = (smaller S y).card) : x = y := by
  rcases lt_trichotomy (key x) (key y) with p|p|p
  · exact ((rank_strict a p).ne e).elim
  · exact (Fintype.equivFin V).injective p
  exact ((rank_strict b p).ne e.symm).elim

/-- Equal-size successive views need no extra bits. -/
theorem extend (sub : S ⊆ R) (xS : x ∈ S) {bits : Finset ℕ}
    (space : bits ⊆ prefixSet S) (sz : bits.card = (smaller S x).card) :
    ∃ out : Finset ℕ, out ⊆ prefixSet R ∧ out.card = (smaller R x).card ∧
      out ∩ prefixSet S = bits := by
  have small : smaller R x \ smaller S x ⊆ R \ S := by
    intro y t
    obtain ⟨i,no⟩ := mem_sdiff.mp t
    exact mem_sdiff.mpr ⟨(mem_filter.mp i).1,
      fun j ↦ no (mem_filter.mpr ⟨j,(mem_filter.mp i).2⟩)⟩
  have cap := card_le_card small
  have inc := smaller_mono (x:=x) sub
  have m := card_le_card inc
  have hi := prefix_mono sub
  have pos := card_pos.mpr (show S.Nonempty from ⟨x,xS⟩)
  rw [card_sdiff_of_subset inc,card_sdiff_of_subset sub] at cap
  have need : (smaller R x).card - (smaller S x).card ≤
      (prefixSet R \ prefixSet S).card := by
    rw [card_sdiff_of_subset hi,prefixSet,prefixSet,card_range,card_range]
    omega
  obtain ⟨extra,out,n⟩ := exists_subset_card_eq need
  have dis : Disjoint bits extra := disjoint_left.mpr fun _ i z ↦ (mem_sdiff.mp (out z)).2 (space i)
  refine ⟨bits ∪ extra,union_subset (space.trans hi) (out.trans sdiff_subset),?_,?_⟩
  · rw [card_union_of_disjoint dis,sz,n]
    omega
  ext u
  constructor
  · intro t
    obtain ⟨l,r⟩ := mem_inter.mp t
    exact (mem_union.mp l).resolve_right (fun i ↦ (mem_sdiff.mp (out i)).2 r)
  exact fun k ↦ mem_inter.mpr ⟨mem_union.mpr (.inl k),space k⟩

end
end ForestCost.Targets
#print axioms ForestCost.Targets.unique_rank
#print axioms ForestCost.Targets.extend
