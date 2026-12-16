import SelectorPath

/-! Choose the highest occupied layer of the requested parity. Every second
eligible layer is used for synchronization. All choices are functions of the
vertex, the fixed target set and the fixed colour. -/
namespace ForestCost.Routing
open Finset Relation
noncomputable section
open Classical
variable {V : Type*} [PartialOrder V]
variable {R S A B H I : Finset V} {x y z v w : V} {k j t : ℕ}

variable {C : Type*} {F : Policy V C}

def number (R : Finset V) (k : ℕ) (x : V) :=
  if t : ∃ j, x ∈ level R k j then t.choose else 0

theorem number_eq (m : x ∈ level R k j) : number R k x = j := by
  have e : ∃ t, x ∈ level R k t := ⟨_,m⟩
  rw [number,dif_pos e]
  have w := e.choose_spec
  rcases lt_trichotomy e.choose j with lt|eq|lt
  · exact (gone w (decreasing lt (layer.mp m).1)).elim
  · exact eq
  exact (gone m (decreasing lt (layer.mp w).1)).elim

def indices (R : Finset V) (k : ℕ) (v : V) (e : Fin 4) :=
  ((Seen R v).image (number R k)).filter fun j ↦ j % 2 = e.val % 2

def top (R : Finset V) (k : ℕ) (v : V) (e : Fin 4) :=
  let S := indices R k v e
  if h : S.Nonempty then S.max' h else 0

theorem eligible {e : Fin 4} (pos : 1 ≤ k) :
    j ∈ indices R k v e ↔ (Seen (level R k j) v).Nonempty ∧ j % 2 = e.val % 2 := by
  constructor
  · intro l
    obtain ⟨u,d⟩ := mem_filter.mp l
    obtain ⟨x,i,rfl⟩ := mem_image.mp u
    obtain ⟨r,t⟩ := seen_mem.mp i
    obtain ⟨z,w⟩ := exists_level pos r
    exact ⟨⟨x,seen_mem.mpr ⟨by rw [number_eq w]; exact w,t⟩⟩,d⟩
  rintro ⟨⟨x,h⟩,d⟩
  exact mem_filter.mpr ⟨mem_image.mpr ⟨x,ideal_sub level_sub h,
    number_eq (seen_mem.mp h).1⟩,d⟩

theorem top_info {e : Fin 4} (pos : 1 ≤ k) (m : (Seen (level R k t) v).Nonempty)
    (d : t % 2 = e.val % 2) :
    t ≤ top R k v e ∧ (Seen (level R k (top R k v e)) v).Nonempty ∧
      top R k v e % 2 = e.val % 2 := by
  have i := (eligible pos).mpr (And.intro m d)
  have ne : (indices R k v e).Nonempty := ⟨t,i⟩
  have eq : top R k v e = (indices R k v e).max' ne := dif_pos ne
  rw [eq]
  exact ⟨le_max' _ _ i,(eligible pos).mp (max'_mem _ _)⟩

theorem at_top {e : Fin 4} (pos : 1 ≤ k) (m : (Seen (level R k t) v).Nonempty)
    (d : t % 2 = e.val % 2) (absent : ¬(Seen (level R k (t+2)) v).Nonempty) :
    top R k v e = t := by
  obtain ⟨l,⟨x,r⟩,u⟩ := top_info pos m d
  by_contra no
  exact absent (between_level pos (by omega) r)

abbrev Colours (k : ℕ) (C : Type*) := Fin 4 × Fin (k+1) × C × C

def marked (A : Finset V) (j : Fin (k+1)) (v : V) :=
  if h : A.card = k+1 then ((equivFinOfCardEq h).symm j).val else v

omit [PartialOrder V] in
theorem named (h : A.card = k+1) (g : x ∈ A) :
    ∃ j : Fin (k+1), ∀ v, marked A j v = x := by
  refine ⟨equivFinOfCardEq h ⟨x,g⟩,fun v ↦ ?_⟩
  rw [marked,dif_pos h,Equiv.symm_apply_apply]

variable [Fintype V]

def stage (F : Policy V C) (R : Finset V) (c : Colours k C) (v : V) :=
  if Cap (Seen R v) k then F R c.2.2.2 v
  else F (avoid R (marked (front (Seen R v) (k+1)) c.2.1 v)) c.2.2.1 v

def lift (F : Policy V C) (R : Finset V) (c : Colours k C) (v : V) :=
  let j := top R k v c.1
  let L := level R k j
  let H := Seen L v
  if H.Nonempty then
    if j % 4 = c.1.val ∧ stage F L c v ∈ H then stage F L c v else first H v
  else first (Seen R v) v

theorem at_high {c : Colours k C} (n : (Seen (level R k (top R k v c.1)) v).Nonempty) :
    lift F R c v ∈ Seen (level R k (top R k v c.1)) v := by
  simp only [lift,if_pos n]
  split
  · exact ‹_ ∧ _›.2
  exact (first_best n v).1

theorem lifted_total : Total (lift (k:=k) F) := by
  intro R c v q
  by_cases e : (Seen (level R k (top R k v c.1)) v).Nonempty
  · exact ideal_sub level_sub (at_high e)
  simp only [lift,if_neg e]
  exact (first_best q v).1

theorem barrier_choice {c : Colours k C}
    (e : top R k v c.1 = t)
    (q : (Seen (level R k t) v).Nonempty) (neq : t % 4 ≠ c.1.val) :
    lift F R c v = first (Seen (level R k t) v) v := by
  simp [lift,e,q,neq]

theorem recursive_choice {c : Colours k C}
    (e : top R k v c.1 = t) (eq : t % 4 = c.1.val)
    (mem : stage F (level R k t) c v ∈ Seen (level R k t) v) :
    lift F R c v = stage F (level R k t) c v := by
  have g : (Seen (level R k t) v).Nonempty := ⟨_,mem⟩
  simp [lift,e,g,eq,mem]

end
end ForestCost.Routing

#print axioms ForestCost.Routing.at_top
#print axioms ForestCost.Routing.lifted_total
#print axioms ForestCost.Routing.recursive_choice
