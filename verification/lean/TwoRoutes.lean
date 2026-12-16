import TwoTargets

/-! Route arbitrary designated targets of local width two. An isolated
vertex is available in both colours, even if it just became isolated. -/
namespace ForestCost.Routing
open Finset Relation
noncomputable section
open Classical
variable {V : Type*} [PartialOrder V]
variable {R S A B H I : Finset V} {x y z v w : V} {k j t : ℕ}

open TwoForests
open Base
variable [Fintype V]

def paintOf (S : Finset V) :=
  if h : Cap S 2 then (Base.paint (somePriority V) h).choose else fun _ ↦ false

theorem painted (h : Cap S 2) : Base.Painted (somePriority V) S (paintOf S) := by
  rw [paintOf,dif_pos h]
  exact (Base.paint _ h).choose_spec

def channel (S : Finset V) (b : Bool) :=
  S.filter fun x ↦ ∀ y ∈ S, Apart x y → paintOf S x = b

theorem channel_mem {b : Bool} :
    x ∈ channel S b ↔ x ∈ S ∧ ∀ y ∈ S, Apart x y → paintOf S x = b := mem_filter

theorem channel_stable {b : Bool} (c : Cap S 2) (sub : UpIn I S) (i : x ∈ I)
    (old : x ∈ channel S b) : x ∈ channel I b := by
  refine channel_mem.mpr ⟨i,?_⟩
  intro y j g
  have same := Base.stable_color (painted c) (painted (c.sub sub.1)) c sub
    (show Base.Adj I x y from ⟨i,j,g⟩)
  exact same.symm.trans ((channel_mem.mp old).2 y (sub.1 j) g)

theorem channel_chain {b : Bool} (c : Cap S 2) (i : x ∈ channel S b)
    (j : y ∈ channel S b) : x ≤ y ∨ y ≤ x := by
  by_contra! no
  obtain ⟨ix,a⟩ := channel_mem.mp i
  obtain ⟨jy,d⟩ := channel_mem.mp j
  have t : Apart x y := no
  exact (painted c).1 ix jy t ((a y jy t).trans (d x ix t.rev).symm)

def dual : Policy V Bool := fun R b v ↦
  let S := Seen R v
  let T := channel S b
  if T.Nonempty then last T v else last S v

theorem dual_total : Total (dual : Policy V Bool) := by
  intro R b v q
  by_cases ne : (channel (Seen R v) b).Nonempty
  · simp only [dual,if_pos ne]
    exact (channel_mem.mp (last_best ne v).1).1
  simp only [dual,if_neg ne]
  exact (last_best q v).1

theorem two_routes {p : V → V → V} (h : Progress p) : Sufficient V p 2 Bool := by
  refine ⟨dual,dual_total,?_⟩
  intro R v c x i
  let b := paintOf (Seen R v) x
  have old : x ∈ channel (Seen R v) b := channel_mem.mpr ⟨i,fun _ _ _ ↦ rfl⟩
  refine ⟨b,inevitable h (seen_mem.mp i).2.le ?_⟩
  intro z vz zx
  have n : x ∈ Seen R z := seen_mem.mpr ⟨(seen_mem.mp i).1,zx⟩
  have u := channel_stable c (seen_up vz) n old
  have ne : (channel (Seen R z) b).Nonempty := ⟨x,u⟩
  have j := last_best ne z
  simp only [dual,if_pos ne]
  refine ⟨(seen_mem.mp (channel_mem.mp j.1).1).2,?_⟩
  rcases channel_chain (c.sub (seen_up vz).1) j.1 u with le|ge
  · exact le
  exact (p_inj (le_antisymm (j.2 x u) (p_mono ge))).le

end
end ForestCost.Routing

#print axioms ForestCost.Routing.channel_stable
#print axioms ForestCost.Routing.two_routes
