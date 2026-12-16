import BinaryCover
import TwoForests

/-! Maximum antichains in an ideal. Order convention: v ≤ x means that x
is an ancestor of v. A front has the smallest upward closure. -/

namespace ForestCost.Routing
open Finset Relation
noncomputable section
open Classical
variable {V : Type*} [PartialOrder V]
variable {R S A B H I : Finset V} {x y z v w : V} {k j t : ℕ}

def Independent (S : Finset V) := ∀ x ∈ S, ∀ y ∈ S, x ≤ y → x = y
def Cap (S : Finset V) (k : ℕ) := ∀ T ⊆ S, Independent T → T.card ≤ k
def UpIn (I S : Finset V) := I ⊆ S ∧ ∀ x ∈ I, ∀ y ∈ S, x ≤ y → y ∈ I
def Seen (R : Finset V) (v : V) := R.filter (v < ·)

theorem Independent.sub (e : Independent S) (a : I ⊆ S) : Independent I :=
  fun _ x _ y ↦ e _ (a x) _ (a y)

theorem Cap.sub (e : Cap S k) (a : I ⊆ S) : Cap I k :=
  fun T t ↦ e T (t.trans a)

theorem seen_mem : x ∈ Seen R v ↔ x ∈ R ∧ v < x := mem_filter

theorem seen_up (u : v ≤ w) : UpIn (Seen R w) (Seen R v) := by
  refine ⟨fun x i ↦ ?_,fun x i y j e ↦ ?_⟩
  · obtain ⟨p,q⟩ := seen_mem.mp i
    exact seen_mem.mpr ⟨p,u.trans_lt q⟩
  exact seen_mem.mpr ⟨(seen_mem.mp j).1,(seen_mem.mp i).2.trans_le e⟩

def Wide (S : Finset V) (k : ℕ) (A : Finset V) :=
  A ⊆ S ∧ Independent A ∧ A.card = k

theorem full (c : Cap H (k+1)) (h : ¬Cap H k) : ∃ A, Wide H (k+1) A := by
  unfold Cap at h
  push Not at h
  obtain ⟨A,a,u,d⟩ := h
  have := c A a u
  exact ⟨A,a,u,by omega⟩

theorem maximal (c : Cap H k) (a : Wide H k A) (i : x ∈ H) :
    ∃ y ∈ A, x ≤ y ∨ y ≤ x := by
  by_contra! no
  have out : x ∉ A := fun m ↦ (no x m).1 le_rfl
  have inc : insert x A ⊆ H := insert_subset i a.1
  have p : Independent (insert x A) := by
    intro z u w t e
    rcases mem_insert.mp u with rfl|u'
    · rcases mem_insert.mp t with rfl|t'
      · rfl
      exact ((no _ t').1 e).elim
    rcases mem_insert.mp t with rfl|t'
    · exact ((no _ u').2 e).elim
    exact a.2.1 _ u' _ t' e
  have q := c _ inc p
  rw [card_insert_of_notMem out,a.2.2] at q
  omega

def high (S : Finset V) := S.filter fun z ↦ ∀ y ∈ S, z ≤ y → z = y
def low (S : Finset V) := S.filter fun z ↦ ∀ y ∈ S, y ≤ z → y = z

theorem extremes (a : Independent A) (b : Independent B) :
    high (A ∪ B) ∪ low (A ∪ B) = A ∪ B ∧
    A ∩ B ⊆ high (A ∪ B) ∩ low (A ∪ B) := by
  constructor
  · have x : ∀ z ∈ A ∪ B, z ∈ high (A ∪ B) ∨ z ∈ low (A ∪ B) := by
      intro z m
      by_cases h : ∀ y ∈ A ∪ B, z ≤ y → z = y
      · exact .inl (mem_filter.mpr ⟨m,h⟩)
      push Not at h
      obtain ⟨y,t,e,ne⟩ := h
      refine .inr (mem_filter.mpr ⟨m,?_⟩)
      intro u i j
      have g : ∀ {S : Finset V}, Independent S → u ∈ S → y ∈ S → u = z := by
        intro S f p q
        have k := f _ p _ q (j.trans e)
        exact le_antisymm j (k.symm ▸ e)
      rcases mem_union.mp m with am|bm
      · have by' := (mem_union.mp t).resolve_left fun ay ↦ ne (a _ am _ ay e)
        exact (mem_union.mp i).elim (fun au ↦ a _ au _ am j) (fun bu ↦ g b bu by')
      have ay := (mem_union.mp t).resolve_right fun by' ↦ ne (b _ bm _ by' e)
      exact (mem_union.mp i).elim (fun au ↦ g a au ay) (fun bu ↦ b _ bu _ bm j)
    apply Finset.Subset.antisymm
    · exact union_subset (filter_subset _ _) (filter_subset _ _)
    exact fun z m ↦ mem_union.mpr (x z m)
  intro z u
  obtain ⟨i,j⟩ := mem_inter.mp u
  have m : z ∈ A ∪ B := mem_union.mpr (.inl i)
  refine mem_inter.mpr ⟨mem_filter.mpr ⟨m,?_⟩,mem_filter.mpr ⟨m,?_⟩⟩
  · exact fun y t h ↦ (mem_union.mp t).elim (fun g ↦ a _ i _ g h) (fun g ↦ b _ j _ g h)
  exact fun y t h ↦ (mem_union.mp t).elim (fun g ↦ a _ g _ i h) (fun g ↦ b _ g _ j h)

theorem raise (c : Cap H k) (a : Wide H k A) (b : Wide H k B) :
    Wide H k (high (A ∪ B)) := by
  have z := union_subset a.1 b.1
  have h : high (A ∪ B) ⊆ H := (filter_subset _ _).trans z
  have l : low (A ∪ B) ⊆ H := (filter_subset _ _).trans z
  have hi : Independent (high (A ∪ B)) :=
    fun _ i _ j ↦ (mem_filter.mp i).2 _ (mem_filter.mp j).1
  have lo : Independent (low (A ∪ B)) :=
    fun _ i _ j ↦ (mem_filter.mp j).2 _ (mem_filter.mp i).1
  obtain ⟨w,u⟩ := extremes a.2.1 b.2.1
  have g := card_union_add_card_inter (high (A ∪ B)) (low (A ∪ B))
  rw [w] at g
  have d := card_union_add_card_inter A B
  rw [a.2.2,b.2.2] at d
  have := card_le_card u
  have ll := c _ l lo
  have hh := c _ h hi
  exact ⟨h,hi,by omega⟩

theorem top_of_high (i : x ∈ high H) : ∀ y ∈ H, x ≤ y → x = y :=
  (mem_filter.mp i).2

variable [Fintype V]

def shadow (A : Finset V) := univ.filter fun y ↦ ∃ x ∈ A, x ≤ y

theorem rise (c : Cap H k) (a : Wide H k A) (b : Wide H k B) :
    shadow (high (A ∪ B)) ⊆ shadow A := by
  intro z g
  obtain ⟨u,i,e⟩ := (mem_filter.mp g).2
  have uh := (raise c a b).1 i
  obtain ⟨w,j,m⟩ := maximal c a uh
  have wu : w ≤ u := by
    rcases m with p|p
    · exact (top_of_high i w (mem_union.mpr (.inl j)) p).ge
    exact p
  exact mem_filter.mpr ⟨mem_univ _,w,j,wu.trans e⟩

def Front (H : Finset V) (k : ℕ) (A : Finset V) :=
  Wide H k A ∧ ∀ B, Wide H k B → shadow A ⊆ shadow B

theorem exists_front (c : Cap H (k+1)) (e : ¬Cap H k) : ∃ A, Front H (k+1) A := by
  let u := univ.filter (Wide H (k+1))
  obtain ⟨A,p⟩ := full c e
  obtain ⟨D,d,f⟩ := exists_min_image u (fun X ↦ (shadow X).card)
    ⟨A,mem_filter.mpr ⟨mem_univ _,p⟩⟩
  have g := (mem_filter.mp d).2
  refine ⟨D,g,?_⟩
  intro B b
  have q := f _ (mem_filter.mpr ⟨mem_univ _,raise c g b⟩)
  have eq := eq_of_subset_of_card_le (rise c g b) q
  rw [← eq,union_comm]
  exact rise c b g

theorem Front.hit (a : Front H k A) (b : Wide H k B) (i : x ∈ A) : ∃ y ∈ B, y ≤ x :=
  (mem_filter.mp (a.2 B b (mem_filter.mpr ⟨mem_univ _,x,i,le_rfl⟩))).2

theorem Front.unique (a : Front H k A) (b : Front H k B) : A = B := by
  suffices aux : ∀ {L M}, Front H k L → Front H k M → L ⊆ M from
    Finset.Subset.antisymm (aux a b) (aux b a)
  intro L M l m z t
  obtain ⟨y,i,w⟩ := l.hit m.1 t
  obtain ⟨u,j,g⟩ := m.hit l.1 i
  have e := l.1.2.1 _ j _ t (g.trans w)
  have yz : y = z := le_antisymm w (e ▸ g)
  exact yz ▸ i

theorem Front.persist (a : Front H (k+1) A) (u : UpIn I H) (c : Cap H (k+1))
    (d : ¬Cap I k) : Front I (k+1) A := by
  have lift : ∀ M, Wide I (k+1) M → Wide H (k+1) M :=
    fun _ t ↦ ⟨t.1.trans u.1,t.2⟩
  obtain ⟨B,b⟩ := full (c.sub u.1) d
  refine ⟨⟨?_,a.1.2⟩,fun _ j ↦ a.2 _ (lift _ j)⟩
  intro z t
  obtain ⟨y,i,w⟩ := a.hit (lift _ b) t
  exact u.2 _ (b.1 i) _ (a.1.1 t) w

def front (H : Finset V) (k : ℕ) :=
  if h : ∃ A, Front H k A then h.choose else ∅

theorem front_ok (c : Cap H (k+1)) (d : ¬Cap H k) :
    Front H (k+1) (front H (k+1)) := by
  have p := exists_front c d
  rw [front,dif_pos p]
  exact p.choose_spec

theorem constant (u : UpIn I H) (c : Cap H (k+1)) (d : ¬Cap I k) :
    front I (k+1) = front H (k+1) :=
  (front_ok (c.sub u.1) d).unique
    ((front_ok c (fun h ↦ d (h.sub u.1))).persist u c d)

def avoid (R : Finset V) (a : V) := R.filter fun x ↦ ¬x ≤ a

theorem reduced (c : Cap (Seen R v) (k+1)) (a : Front (Seen R v) (k+1) A)
    (g : x ∈ A) : Cap (Seen (avoid R x) v) k := by
  have sub : Seen (avoid R x) v ⊆ Seen R v := fun _ b ↦
    seen_mem.mpr ⟨(mem_filter.mp (seen_mem.mp b).1).1,(seen_mem.mp b).2⟩
  by_contra e
  obtain ⟨B,h⟩ := full (c.sub sub) e
  obtain ⟨y,i,t⟩ := a.hit ⟨h.1.trans sub,h.2⟩ g
  exact (mem_filter.mp (seen_mem.mp (h.1 i)).1).2 t

end
end ForestCost.Routing

#print axioms ForestCost.Routing.exists_front
#print axioms ForestCost.Routing.constant
#print axioms ForestCost.Routing.reduced
