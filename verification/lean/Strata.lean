import StableFront

/-! Peel all targets whose own surviving cones have width at most k.
In any view of width bounded by k+1, layers two apart are completely ordered. -/
namespace ForestCost.Routing
open Finset Relation
noncomputable section
open Classical
variable {V : Type*} [PartialOrder V]
variable {R S A B H I : Finset V} {x y z v w : V} {k j t : ℕ}


def priority (x : V) := (TwoForests.somePriority V).key x

theorem p_mono : Monotone (priority : V → _) := (TwoForests.somePriority V).mono
theorem p_inj : Function.Injective (priority : V → _) := (TwoForests.somePriority V).inj

def first (S : Finset V) (v : V) :=
  if e : S.Nonempty then (exists_max_image S priority e).choose else v

theorem first_best (h : S.Nonempty) (v : V) :
    first S v ∈ S ∧ ∀ z ∈ S, priority z ≤ priority (first S v) := by
  rw [first,dif_pos h]
  exact (exists_max_image S priority h).choose_spec

theorem first_same (s : I ⊆ S) (q : S.Nonempty) (mem : first S v ∈ I) :
    first I w = first S v := by
  obtain ⟨m,b⟩ := first_best (show I.Nonempty from ⟨_,mem⟩) w
  exact p_inj (le_antisymm ((first_best q v).2 _ (s m)) (b _ mem))

theorem first_top (q : S.Nonempty) (u : y ∈ S) (le : first S v ≤ y) : y = first S v :=
  p_inj (le_antisymm ((first_best q v).2 _ u) (p_mono le))

def remain (R : Finset V) (k : ℕ) : ℕ → Finset V
  | 0 => R
  | i+1 => (remain R k i).filter fun y ↦ ¬Cap ((remain R k i).filter (y ≤ ·)) k

def level (R : Finset V) (k i : ℕ) :=
  (remain R k i).filter fun y ↦ Cap ((remain R k i).filter (y ≤ ·)) k

theorem retained {i : ℕ} :
    x ∈ remain R k (i+1) ↔ x ∈ remain R k i ∧ ¬Cap ((remain R k i).filter (x ≤ ·)) k := by
  rw [remain,mem_filter]

theorem layer {i : ℕ} :
    x ∈ level R k i ↔ x ∈ remain R k i ∧ Cap ((remain R k i).filter (x ≤ ·)) k :=
  mem_filter

theorem decreasing {i : ℕ} (e : i ≤ j) : remain R k j ⊆ remain R k i := by
  induction j,e using Nat.le_induction with
  | base => exact Subset.rfl
  | succ j _ ih => exact fun _ v ↦ ih (retained.mp v).1

theorem remain_sub : remain R k j ⊆ R := decreasing (i:=0) (Nat.zero_le j)
theorem level_sub : level R k j ⊆ R := fun _ a ↦ remain_sub (layer.mp a).1

theorem gone (e : x ∈ level R k j) : x ∉ remain R k (j+1) :=
  fun z ↦ (retained.mp z).2 (layer.mp e).2

theorem downclosed (u : x ∈ R) (g : y ∈ remain R k j) (l : x ≤ y) :
    x ∈ remain R k j := by
  induction j with
  | zero => exact u
  | succ j ih =>
    obtain ⟨v,h⟩ := retained.mp g
    refine retained.mpr ⟨ih v,fun c ↦ h (c.sub ?_)⟩
    intro a b
    obtain ⟨i,o⟩ := mem_filter.mp b
    exact mem_filter.mpr ⟨i,l.trans o⟩

theorem tiny (pos : 1 ≤ k) (q : S.Nonempty) (x : V) :
    Cap (S.filter (first S x ≤ ·)) k := by
  intro T i _
  refine le_trans (card_le_one.mpr ?_) pos
  have f : ∀ v ∈ T, v = first S x := by
    intro v h
    obtain ⟨j,e⟩ := mem_filter.mp (i h)
    exact first_top q j e
  exact fun a g b h ↦ (f a g).trans (f b h).symm

theorem exists_level (pos : 1 ≤ k) (rx : x ∈ R) : ∃ i, x ∈ level R k i := by
  by_contra no
  have stay : ∀ i, x ∈ remain R k i := by
    intro i
    induction i with
    | zero => exact rx
    | succ i ih => exact retained.mpr ⟨ih,fun p ↦ no ⟨i,layer.mpr ⟨ih,p⟩⟩⟩
  have bound : ∀ i, (remain R k i).card + i ≤ R.card := by
    intro i
    induction i with
    | zero => simp [remain]
    | succ i ih =>
      have ne : (remain R k i).Nonempty := ⟨x,stay i⟩
      have y : first (remain R k i) x ∈ level R k i :=
        layer.mpr ⟨(first_best ne x).1,tiny pos ne x⟩
      have strict : remain R k (i+1) ⊂ remain R k i :=
        ⟨decreasing (by omega),fun e ↦ gone y (e (layer.mp y).1)⟩
      have := card_lt_card strict
      omega
  have := bound (R.card+1)
  omega

theorem between_level (pos : 1 ≤ k) (l : j ≤ t)
    (p : x ∈ Seen (level R k t) v) : (Seen (level R k j) v).Nonempty := by
  let S := Seen (remain R k j) v
  have ne : S.Nonempty :=
    ⟨x,seen_mem.mpr ⟨decreasing l (layer.mp (seen_mem.mp p).1).1,(seen_mem.mp p).2⟩⟩
  obtain ⟨i,b⟩ := seen_mem.mp (first_best ne v).1
  refine ⟨first S v,seen_mem.mpr ⟨layer.mpr ⟨i,(tiny pos ne v).sub ?_⟩,b⟩⟩
  intro a e
  obtain ⟨z,f⟩ := mem_filter.mp e
  exact mem_filter.mpr ⟨seen_mem.mpr ⟨z,b.trans_le f⟩,f⟩

theorem ideal_sub {I R : Finset V} (s : I ⊆ R) : Seen I v ⊆ Seen R v :=
  fun _ j ↦ seen_mem.mpr ⟨s (seen_mem.mp j).1,(seen_mem.mp j).2⟩

theorem local_cap (c : Cap (Seen R v) (k+1)) :
    Cap (Seen (level R k j) v) (k+1) := c.sub (ideal_sub level_sub)

theorem two_apart (c : Cap (Seen R v) (k+1)) (gap : t + 2 ≤ j)
    (a : x ∈ Seen (level R k t) v) (b : y ∈ Seen (level R k j) v) : y < x := by
  obtain ⟨rx,vx⟩ := seen_mem.mp a
  obtain ⟨ry,vy⟩ := seen_mem.mp b
  have no := gone rx
  have y2 : y ∈ remain R k (t+2) := decreasing gap (layer.mp ry).1
  have sub : (remain R k (t+1)).filter (y ≤ ·) ⊆ Seen R v := by
    intro u p
    obtain ⟨g,l⟩ := mem_filter.mp p
    exact seen_mem.mpr ⟨remain_sub g,vy.trans_le l⟩
  obtain ⟨A,h⟩ := full (c.sub sub) (retained.mp y2).2
  have f : Wide (Seen R v) (k+1) A := ⟨h.1.trans sub,h.2⟩
  obtain ⟨z,u,kz⟩ := maximal c f (seen_mem.mpr ⟨level_sub rx,vx⟩)
  obtain ⟨zs,yz⟩ := mem_filter.mp (h.1 u)
  have nxz : ¬ x ≤ z := fun g ↦ no (downclosed (level_sub rx) zs g)
  exact lt_of_le_not_ge (yz.trans (kz.resolve_left nxz)) (fun i ↦ nxz (i.trans yz))

theorem miss (g : x ∈ Seen (level R k t) v) (w : Wide (Seen (level R k t) v) (k+1) A) :
    ∃ z ∈ A, ¬ x ≤ z := by
  by_contra! all
  have b := (layer.mp (seen_mem.mp g).1).2 A
  have sub : A ⊆ (remain R k t).filter (x ≤ ·) := fun z a ↦
    mem_filter.mpr ⟨(layer.mp (seen_mem.mp (w.1 a)).1).1,all z a⟩
  have := b sub w.2.1
  rw [w.2.2] at this
  omega

end
end ForestCost.Routing

#print axioms ForestCost.Routing.exists_level
#print axioms ForestCost.Routing.two_apart
#print axioms ForestCost.Routing.miss
