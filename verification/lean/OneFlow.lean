import ResidualWitnesses

/-! Reuse the same family of minimum sides for every choice of prescribed
vertices. There is no need for a fresh optimization at each prefix. -/

namespace FastCuts.Basis
open Set
open Trace
noncomputable section
open Classical
variable {V : Type*} {G : Network V} {s u x y : V} {A B C D : Set V}

def row (G : Network V) (s u x : V) := {y | ∀ C, MinSide G s u C → x ∈ C → y ∈ C}

def build (G : Network V) (s u : V) (A : Set V) :=
  {y | ∃ x ∈ insert u A, y ∈ row G s u x}

def upper (G : Network V) (s u : V) (B : Set V) :=
  {x | Far G s u x ∧ ∀ y ∈ B, y ∉ row G s u x}

theorem build_insert : build G s u (insert x A) = build G s u A ∪ row G s u x := by
  ext y
  constructor
  · rintro ⟨z,e,g⟩
    rcases e with e|e|e
    · exact .inl ⟨z,.inl e,g⟩
    · exact .inr (e ▸ g)
    exact .inl ⟨z,.inr e,g⟩
  rintro (⟨z,e,g⟩|g)
  · exact ⟨z,e.imp_right Or.inr,g⟩
  exact ⟨x,.inr (.inl rfl),g⟩

theorem includes : A ⊆ build G s u A :=
  fun x m ↦ ⟨x,.inr m,fun _ _ h ↦ h⟩

theorem least (m : MinSide G s u C) (p : A ⊆ C) : build G s u A ⊆ C := by
  rintro y ⟨x,e,g⟩
  exact g _ m (e.elim (fun q ↦ q.symm ▸ m.1) fun h ↦ p h)

theorem below_upper (m : MinSide G s u C) (p : ∀ y ∈ B, y ∉ C) :
    C ⊆ upper G s u B :=
  fun _ j ↦ ⟨⟨C,m,j⟩,fun y i t ↦ p y i (t C m j)⟩

variable [Fintype V]

theorem row_min (f : Far G s u x) : MinSide G s u (row G s u x) := by
  let S := Finset.univ.filter fun U : Set V ↦ MinSide G s u U ∧ x ∈ U
  have mem : ∀ U, U ∈ S ↔ MinSide G s u U ∧ x ∈ U := fun _ ↦ by simp [S]
  let count := fun Z : Set V ↦ (Finset.univ.filter fun z ↦ z ∈ Z).card
  obtain ⟨U,j,d⟩ := f
  obtain ⟨W,w,small⟩ := Finset.exists_min_image S count ⟨U,(mem U).mpr ⟨j,d⟩⟩
  obtain ⟨m,i⟩ := (mem W).mp w
  have lt : ∀ {X Y : Set V}, X ⊂ Y → count X < count Y := by
    intro X Y q
    refine Finset.card_lt_card ?_
    simp only [Finset.ssubset_def]
    refine ⟨fun z g ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ z,q.1 (Finset.mem_filter.mp g).2⟩,?_⟩
    exact fun bad ↦ q.2 fun z k ↦ (Finset.mem_filter.mp
      (bad (Finset.mem_filter.mpr ⟨Finset.mem_univ z,k⟩))).2
  have eq : row G s u x = W := by
    ext y
    refine ⟨fun k ↦ k _ m i,?_⟩
    intro e C c t
    by_contra no
    have strict : W ∩ C ⊂ W :=
      ⟨inter_subset_left,fun g ↦ no (g e).2⟩
    have v := (min_inter_union m c c.1).1
    exact Nat.not_lt_of_le (small _ ((mem _).mpr ⟨v,i,t⟩)) (lt strict)
  rw [eq]
  exact m

theorem build_min (ne : u ≠ s) (feasible : ∀ x ∈ A, Far G s u x) :
    MinSide G s u (build G s u A) := by
  have aux : ∀ T : Finset V, (∀ x ∈ T, Far G s u x) →
      MinSide G s u (build G s u (↑T)) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      obtain ⟨U,g⟩ := min_exists G ne
      have e : build G s u (↑(∅ : Finset V)) = row G s u u := by
        ext z
        simp [build]
      rw [e]
      exact row_min ⟨U,g,g.1⟩
    | @insert x T _ ih =>
      intro g
      have t := ih (fun y h ↦ g y (Finset.mem_insert_of_mem h))
      have k := row_min (g x (Finset.mem_insert_self x T))
      rw [Finset.coe_insert,build_insert]
      exact (min_inter_union t k k.1).2
  have h := aux A.toFinset (fun x i ↦ feasible x (Set.mem_toFinset.mp i))
  simpa using h

theorem feasible_iff (ne : u ≠ s) :
    (∃ C, MinSide G s u C ∧ Oriented C A B) ↔
    (∀ x ∈ A, Far G s u x) ∧ ∀ y ∈ B, y ∉ build G s u A := by
  constructor
  · rintro ⟨C,c,a,b⟩
    exact ⟨fun x i ↦ ⟨C,c,a i⟩,fun y j h ↦ b y j (least c a h)⟩
  rintro ⟨f,b⟩
  exact ⟨_,build_min ne f,includes,b⟩

theorem upper_optimal (m : MinSide G s u C) (o : Oriented C A B) :
    MinSide G s u (upper G s u B) ∧ Oriented (upper G s u B) A B := by
  have i := below_upper m o.2
  have eq : build G s u (upper G s u B) = upper G s u B := by
    refine Set.Subset.antisymm ?_ includes
    rintro y ⟨x,g,h⟩
    have r : x ∈ upper G s u B := g.elim (fun j ↦ j.symm ▸ i m.1) id
    exact below_upper (row_min r.1) r.2 h
  have ne : u ≠ s := by rintro rfl; exact m.2.1 m.1
  have b := build_min (G:=G) (A:=upper G s u B) ne fun _ k ↦ k.1
  rw [eq] at b
  exact ⟨b,o.1.trans i,fun y j f ↦ f.2 y j (fun _ _ e ↦ e)⟩

/-- A leaf or prefix anchored at one included terminal. This terminal can
be fixed before the remaining inclusions and exclusions are chosen. -/
theorem trace_feasible {m : Node G s} (proper : m ≠ ⊤) (terminal : u ∈ cluster m)
    (inside : u ∈ A) :
    (∃ C, cost G C = cost G m.val ∧ s ∉ C ∧ Oriented C A B) ↔
    (∀ x ∈ A, Far G s u x) ∧ ∀ y ∈ B, y ∉ build G s u A := by
  have c := cluster_min proper terminal
  have ne : u ≠ s := by rintro rfl; exact c.2.1 c.1
  rw [← feasible_iff ne]
  constructor
  · rintro ⟨Z,eq,no,g⟩
    exact ⟨Z,⟨g.1 inside,no,fun T i j ↦ eq.le.trans (c.2.2 T i j)⟩,g⟩
  rintro ⟨Z,z,g⟩
  exact ⟨Z,le_antisymm (z.2.2 _ c.1 c.2.1) (c.2.2 _ z.1 z.2.1),z.2.1,g⟩

end
end FastCuts.Basis

#print axioms FastCuts.Basis.build_insert
#print axioms FastCuts.Basis.row_min
#print axioms FastCuts.Basis.build_min
#print axioms FastCuts.Basis.feasible_iff
#print axioms FastCuts.Basis.upper_optimal
#print axioms FastCuts.Basis.trace_feasible
