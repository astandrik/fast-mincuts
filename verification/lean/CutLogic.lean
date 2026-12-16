import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max

/-! Unweighted undirected edges with arbitrary orientations and repetitions.
    A minimum side contains its destination and excludes the source. -/
namespace FastCuts

open Set
variable {V : Type*}

noncomputable section
open Classical

abbrev Network (V : Type*) := List (V × V)

def crosses (A : Set V) (x y : V) : Prop :=
  (x ∈ A ∧ y ∉ A) ∨ (y ∈ A ∧ x ∉ A)

def cost (E : Network V) (A : Set V) : ℕ :=
  E.countP fun e => decide (crosses A e.1 e.2)

@[simp] theorem cost_cons (x y : V) (E : Network V) (A : Set V) :
    cost ((x,y)::E) A = cost E A + if crosses A x y then 1 else 0 := by
  simp [cost,List.countP_cons]

def MinSide (E : Network V) (s u : V) (A : Set V) : Prop :=
  u ∈ A ∧ s ∉ A ∧ ∀ B : Set V, u ∈ B → s ∉ B → cost E A ≤ cost E B

def Oriented (A P Q : Set V) : Prop := P ⊆ A ∧ ∀ v ∈ Q, v ∉ A

def Sep (E : Network V) (s u : V) (P Q : Set V) : Prop :=
  ∃ A, MinSide E s u A ∧ (Oriented A P Q ∨ Oriented A Q P)

def ConnectedAt (E : Network V) (s : V) : Prop :=
  ∀ A : Set V, s ∉ A → A.Nonempty → 0 < cost E A

variable {E : Network V} {s u v w x y : V} {A B C P Q : Set V}

theorem inequalities (E : Network V) (A B : Set V) :
    cost E (A ∩ B) + cost E (A ∪ B) ≤ cost E A + cost E B ∧
    cost E (A \ B) + cost E (B \ A) ≤ cost E A + cost E B := by
  induction E with
  | nil => simp [cost]
  | cons e E ih =>
    obtain ⟨x,y⟩ := e
    let δ (U : Set V) := if crosses U x y then 1 else 0
    have localI : δ (A ∩ B) + δ (A ∪ B) ≤ δ A + δ B ∧
        δ (A \ B) + δ (B \ A) ≤ δ A + δ B := by
      by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;>
        by_cases hc : y ∈ A <;> by_cases hd : y ∈ B <;>
        simp [δ,crosses,ha,hb,hc,hd]
    dsimp [δ] at localI
    simp only [cost_cons]
    omega

theorem min_inter_union (ha : MinSide E s u A) (hb : MinSide E s v B) (ub : u ∈ B) :
    MinSide E s u (A ∩ B) ∧ MinSide E s v (A ∪ B) := by
  have h := (inequalities E A B).1
  have i : u ∈ A ∩ B := ⟨ha.1,ub⟩
  have j : v ∈ A ∪ B := Or.inr hb.1
  have ns : s ∉ A ∩ B := fun k => ha.2.1 k.1
  have nt : s ∉ A ∪ B := fun k => k.elim ha.2.1 hb.2.1
  have e := ha.2.2 _ i ns
  have f := hb.2.2 _ j nt
  exact ⟨⟨i,ns,fun D p q => le_trans (by omega : cost E (A ∩ B) ≤ cost E A)
    (ha.2.2 D p q)⟩,⟨j,nt,fun D p q => le_trans (by omega : cost E (A ∪ B) ≤ cost E B)
    (hb.2.2 D p q)⟩⟩

theorem min_diff (ha : MinSide E s u A) (hb : MinSide E s v B)
    (ub : u ∉ B) (va : v ∉ A) : MinSide E s u (A \ B) := by
  have h := (inequalities E A B).2
  have i : u ∈ A \ B := ⟨ha.1,ub⟩
  have j : v ∈ B \ A := ⟨hb.1,va⟩
  have ns : s ∉ A \ B := fun k => ha.2.1 k.1
  have nt : s ∉ B \ A := fun k => hb.2.1 k.1
  have f := hb.2.2 _ j nt
  exact ⟨i,ns,fun D p q => le_trans (by omega : cost E (A \ B) ≤ cost E A)
    (ha.2.2 D p q)⟩

private theorem restrict_one (ha : MinSide E s u A) (hb : MinSide E s v B)
    (ub : u ∉ B) (p : P ⊆ B) (q : Q ⊆ B) (sep : Oriented A P Q) :
    Sep E s v P Q := by
  by_cases h : v ∈ A
  · exact ⟨B ∩ A,(min_inter_union hb ha h).1, Or.inl
      ⟨fun _ hw => ⟨p hw,sep.1 hw⟩,fun z hz hz' => sep.2 z hz hz'.2⟩⟩
  exact ⟨B \ A,min_diff hb ha h ub, Or.inr
    ⟨fun z hz => ⟨q hz,sep.2 z hz⟩,fun _ hz hz' => hz'.2 (sep.1 hz)⟩⟩

/-- Inside the lower side, any upper hit forces a hit at every destination
    that has this lower minimum side. The orientation may reverse. -/
theorem propagate (hit : Sep E s u P Q) (hb : MinSide E s v B)
    (ub : u ∉ B) (p : P ⊆ B) (q : Q ⊆ B) : Sep E s v P Q := by
  obtain ⟨A,ha,sep⟩ := hit
  rcases sep with h | h
  · exact restrict_one ha hb ub p q h
  obtain ⟨W,z,m⟩ := restrict_one ha hb ub q p h
  exact ⟨W,z,m.symm⟩

def Value (E : Network V) (s u : V) (k : ℕ) : Prop :=
  ∃ A, MinSide E s u A ∧ cost E A = k

/-- Removing one copy decreases the value exactly when it crosses an old minimum. -/
theorem removal {k l : ℕ}
    (before : Value ((x,y)::E) s u k) (after : Value E s u l) :
    l < k ↔ ∃ A, MinSide ((x,y)::E) s u A ∧ crosses A x y := by
  obtain ⟨A,ha,rfl⟩ := before
  obtain ⟨B,hb,rfl⟩ := after
  have z := ha.2.2 B hb.1 hb.2.1
  constructor
  · intro lt
    have cr : crosses B x y := by
      by_contra h
      rw [cost_cons x y E B,if_neg h] at z
      omega
    have equal : cost ((x,y)::E) B = cost ((x,y)::E) A := by
      rw [cost_cons x y E B,if_pos cr] at z ⊢
      omega
    exact ⟨B,⟨hb.1,hb.2.1,fun W t m => equal.le.trans (ha.2.2 W t m)⟩,cr⟩
  · rintro ⟨D,hd,cr⟩
    have ht := hd.2.2 A ha.1 ha.2.1
    have lo := hb.2.2 D hd.1 hd.2.1
    rw [cost_cons,if_pos cr] at ht
    omega

theorem insertion {k l : ℕ}
    (before : Value E s u k) (after : Value ((x,y)::E) s u l) :
    k < l ↔ ∀ A, MinSide E s u A → crosses A x y := by
  obtain ⟨A,ha,rfl⟩ := before
  obtain ⟨B,hb,rfl⟩ := after
  constructor
  · intro h W hw
    have z := hb.2.2 W hw.1 hw.2.1
    have g := hw.2.2 A ha.1 ha.2.1
    by_contra cr
    rw [cost_cons x y E W,if_neg cr] at z
    omega
  intro h
  have low := ha.2.2 B hb.1 hb.2.1
  by_cases e : cost E A = cost E B
  · have cr := h B ⟨hb.1,hb.2.1,fun W t m => e.ge.trans (ha.2.2 W t m)⟩
    rw [cost_cons,if_pos cr]
    omega
  rw [cost_cons]
  omega

def Near (E : Network V) (s u x : V) : Prop := ∀ A, MinSide E s u A → x ∈ A
def Far (E : Network V) (s u x : V) : Prop := ∃ A, MinSide E s u A ∧ x ∈ A

theorem fixed_orientation (hit : ∀ D, MinSide E s u D → crosses D x y)
    (ha : MinSide E s u A) (ya : y ∉ A) :
    Near E s u x ∧ ¬Far E s u y := by
  have all : Near E s u x := by
    intro B hb
    have hi := (min_inter_union ha hb hb.1).1
    rcases hit _ hi with pair | pair
    · exact pair.1.2
    exact (ya pair.1.1).elim
  refine ⟨all,?_⟩
  rintro ⟨B,hb,yb⟩
  exact (hit B hb).elim (fun h => h.2 yb) (fun h => h.2 (all B hb))

theorem insertion_rule {k l : ℕ}
    (before : Value E s u k) (after : Value ((x,y)::E) s u l) :
    k < l ↔ (Near E s u x ∧ ¬Far E s u y) ∨ (Near E s u y ∧ ¬Far E s u x) := by
  rw [insertion before after]
  constructor
  · intro hit
    obtain ⟨A,ha,_⟩ := before
    rcases hit A ha with a | a
    · exact .inl (fixed_orientation hit ha a.2)
    exact .inr (fixed_orientation (fun D h => (hit D h).symm) ha a.2)
  · intro h A ha
    rcases h with ⟨n,f⟩ | ⟨n,f⟩
    · exact .inl ⟨n A ha,fun yA => f ⟨A,ha,yA⟩⟩
    exact .inr ⟨n A ha,fun xA => f ⟨A,ha,xA⟩⟩

/-- A useful form of pair propagation for the replicated all-pairs oracle. -/
theorem transfer (ha : MinSide E w u A) (xy : x ∈ A) (out : y ∉ A)
    (hb : MinSide E y u B) :
    MinSide E y u (A ∪ B) ∧ crosses (A ∪ B) x y := by
  have m := (inequalities E A B).1
  have f := ha.2.2 (A ∩ B) ⟨ha.1,hb.1⟩ (fun h => ha.2.1 h.1)
  have ey : y ∉ A ∪ B := fun h => h.elim out hb.2.1
  exact ⟨⟨Or.inl ha.1,ey,fun C t q => le_trans
    (by omega : cost E (A ∪ B) ≤ cost E B) (hb.2.2 C t q)⟩,.inl ⟨Or.inl xy,ey⟩⟩

end

#print axioms FastCuts.insertion_rule
#print axioms FastCuts.removal
#print axioms FastCuts.propagate
#print axioms FastCuts.transfer

end FastCuts
