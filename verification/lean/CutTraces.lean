import AnchorQuery

/-! Oriented terminal traces, directly on the original network.
Every trace is a subset of the actual terminal cluster. Membership of the
source in an oriented witness is unrestricted. -/

namespace FastCuts
namespace Trace
open Set TwoForests
noncomputable section
open Classical

variable {V : Type*} {G : Network V} {s u x y a b : V} {m : Node G s}
variable {U W A B D L H : Set V}

/-- Restriction to the non-source node. -/
def tr (m : Node G s) (U : Set V) := cluster m ∩ U

def Splits (m : Node G s) (U : Set V) : Prop :=
  (tr m U).Nonempty ∧ (cluster m \ U).Nonempty

/-- The capacity gate is incorporated in the definition. -/
def Terminal (m : Node G s) (U : Set V) : Prop :=
  Splits m U ∧ cost G U = cost G m.val

def Real (m : Node G s) (D : Set V) : Prop :=
  ∃ W, Terminal m W ∧ tr m W = D

/-- Directed separation is existential within one terminal trace. -/
def Band (m : Node G s) (x y : V) (D : Set V) : Prop :=
  ∃ W, Terminal m W ∧ tr m W = D ∧ x ∈ W ∧ y ∉ W

theorem sub : tr m U ⊆ cluster m := inter_subset_left

theorem split_flip (t : Splits m U) : Splits m Uᶜ := by
  obtain ⟨⟨v,hv,iv⟩,⟨w,hw,ow⟩⟩ := t
  exact ⟨⟨w,hw,ow⟩,⟨v,hv,fun k ↦ k iv⟩⟩

theorem split_transport (e : tr m W = tr m U) (t : Splits m U) : Splits m W := by
  obtain ⟨a,v,hv,nv⟩ := t
  exact ⟨e.symm ▸ a,v,hv,fun k ↦ nv ((show v ∈ tr m U from e ▸
    (show v ∈ tr m W from ⟨hv,k⟩)).2)⟩


theorem real_of_band (t : Band m x y D) : Real m D := by
  obtain ⟨W,h,k,_⟩ := t
  exact ⟨W,h,k⟩

theorem parts (t : Real m D) :
    D ⊆ cluster m ∧ D.Nonempty ∧ (cluster m \ D).Nonempty := by
  obtain ⟨W,⟨⟨p,v,hv,no⟩,_⟩,rfl⟩ := t
  exact ⟨sub,p,v,hv,fun i ↦ no i.2⟩

theorem chain_oriented (l : L ⊆ tr m U) (r : tr m U ⊆ H) :
    Oriented U L (cluster m \ H) :=
  ⟨fun _ p ↦ (l p).2,fun _ p q ↦ p.2 (r ⟨p.1,q⟩)⟩

theorem oriented_chain (hs : L ⊆ cluster m) (o : Oriented U L (cluster m \ H)) :
    L ⊆ tr m U ∧ tr m U ⊆ H :=
  ⟨fun _ v ↦ ⟨hs v,o.1 v⟩,fun _ e ↦
    Classical.byContradiction fun k ↦ o.2 _ ⟨e.1,k⟩ e.2⟩

theorem span_split (l : Real m L) (h : Real m H) (o : Oriented U L (cluster m \ H)) :
    Splits m U := by
  obtain ⟨z,hz⟩ := (parts l).2.1
  obtain ⟨w,hw⟩ := (parts h).2.2
  exact ⟨⟨z,(parts l).1 hz,o.1 hz⟩,w,hw.1,o.2 _ hw⟩

variable [Fintype V]

theorem split_lower (proper : m ≠ ⊤) (t : Splits m U) :
    cost G m.val ≤ cost G U := by
  obtain ⟨⟨v,hv,iv⟩,w,hw,ow⟩ := t
  by_cases z : s ∈ U
  · rw [← cost_compl G U]
    exact (cluster_min proper hw).2.2 _ ow (fun f ↦ f z)
  exact (cluster_min proper hv).2.2 _ iv z

theorem terminal_opt (proper : m ≠ ⊤) (w : Terminal m W) :
    ∃ z ∈ cluster m, Optimal G s z W := by
  obtain ⟨⟨v,hv,iv⟩,t,ht,ot⟩ := w.1
  by_cases z : s ∈ W
  · refine ⟨t,ht,.inl ⟨z,ot⟩,?_⟩
    rw [w.2]
    exact (optimal_min (cluster_min proper ht)).2
  refine ⟨v,hv,.inr ⟨iv,z⟩,?_⟩
  rw [w.2]
  exact (optimal_min (cluster_min proper hv)).2

/-- Restriction preserves every anchor membership, including for a cut facing the source. -/
theorem restrict_free (proper : m ≠ ⊤) (o : MinSide G s u U) (t : Splits m U) :
    Terminal m (U ∩ m.val) := by
  obtain ⟨v,hv,iv⟩ := t.1
  have a : MinSide G s v (U ∩ m.val) := by
    rw [inter_comm]
    exact (min_inter_union (cluster_min proper hv) o iv).1
  have e : tr m (U ∩ m.val) = tr m U := by
    ext z
    exact ⟨fun k ↦ ⟨k.1,k.2.1⟩,fun k ↦ ⟨k.1,k.2,in_down m k.1⟩⟩
  exact ⟨split_transport e t,le_antisymm (a.2.2 _ (in_down m hv)
    (cluster_min proper hv).2.1) ((cluster_min proper hv).2.2 _ a.1 a.2.1)⟩

theorem restrict_cut (proper : m ≠ ⊤) (o : Optimal G s u U) (t : Splits m U) :
    ∃ W, Terminal m W ∧ tr m W = tr m U ∧ ∀ v ∈ m.val, v ∈ W ↔ v ∈ U := by
  by_cases z : s ∈ U
  · have r := restrict_free proper (min_from_optimal (optimal_flip o)
      (fun k ↦ k z)) (split_flip t)
    have mem : ∀ v ∈ m.val, v ∈ (Uᶜ ∩ m.val)ᶜ ↔ v ∈ U :=
      fun _ v ↦ ⟨fun p ↦ Classical.byContradiction fun k ↦ p ⟨k,v⟩,fun k p ↦ p.1 k⟩
    refine ⟨_,⟨?_,?_⟩,?_,mem⟩
    · simpa using split_flip r.1
    · exact (cost_compl _ _).trans r.2
    · ext w
      exact ⟨fun k ↦ ⟨k.1,(mem w (in_down m k.1)).mp k.2⟩,
        fun k ↦ ⟨k.1,(mem w (in_down m k.1)).mpr k.2⟩⟩
  refine ⟨_,restrict_free proper (min_from_optimal o z) t,?_,?_⟩
  · ext v
    exact ⟨fun k ↦ ⟨k.1,k.2.1⟩,fun k ↦ ⟨k.1,k.2,in_down m k.1⟩⟩
  exact fun _ hv ↦ ⟨fun k ↦ k.1,fun k ↦ ⟨k,hv⟩⟩

/-- A present edge makes the directed terminal traces totally ordered. -/
theorem band_chain (edge : (x,y) ∈ G ∨ (y,x) ∈ G) (proper : m ≠ ⊤)
    (l : Band m x y L) (r : Band m x y H) : L ⊆ H ∨ H ⊆ L := by
  obtain ⟨A,t,rfl,xa,ya⟩ := l
  obtain ⟨B,q,rfl,xb,yb⟩ := r
  by_contra! bad
  obtain ⟨v,hv,nv⟩ := Set.not_subset.mp bad.1
  obtain ⟨w,hw,nw⟩ := Set.not_subset.mp bad.2
  have vb : v ∉ B := fun i ↦ nv ⟨hv.1,i⟩
  have wa : w ∉ A := fun i ↦ nw ⟨hw.1,i⟩
  have one := split_lower (U:=A ∩ Bᶜ) proper
    ⟨⟨v,hv.1,hv.2,vb⟩,w,hw.1,fun z ↦ wa z.1⟩
  have two := split_lower (U:=A ∪ Bᶜ) proper
    ⟨⟨v,hv.1,.inl hv.2⟩,w,hw.1,fun z ↦ z.elim wa (fun k ↦ k hw.2)⟩
  have k := strict_cross (B:=Bᶜ) edge xa ya (fun p ↦ p xb) yb
  rw [cost_compl,t.2,q.2] at k
  omega

end
end Trace
end FastCuts

#print axioms FastCuts.Trace.restrict_cut
#print axioms FastCuts.Trace.band_chain
