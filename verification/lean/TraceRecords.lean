import TraceIntervals

/-! Compile any nonempty interval of terminal traces to one two-set
separation record. The interval may be empty. In that case the test is false. -/
namespace FastCuts.Trace
open Set TwoForests
noncomputable section
open Classical
variable {V : Type*} {G : Network V} {s u x y a b : V} {m : Node G s}
variable {U W A B D L H : Set V}

variable {P : Set V → Prop}

def lo (m : Node G s) (P : Set V → Prop) :=
  {z ∈ cluster m | ∀ D, P D → z ∈ D}

def hi (m : Node G s) (P : Set V → Prop) :=
  {z ∈ cluster m | ∃ D, P D ∧ z ∈ D}

/-- The first and last arguments A and B below are the additional constraints
on individual anchors. No minimum side or usable trace is supplied as input. -/
def Ask (m : Node G s) (u : V) (P : Set V → Prop) (A B : Set V) :=
  (∃ D, P D) ∧ Sep G s u (A ∪ lo m P) (B ∪ (cluster m \ hi m P))

theorem narrow_lo (d : P D) : lo m P ⊆ D := fun _ g ↦ g.2 D d

theorem narrow_hi (d : P D) (g : D ⊆ cluster m) : D ⊆ hi m P :=
  fun _ z ↦ ⟨g z,D,d,z⟩

theorem lo_sub : lo m P ⊆ cluster m := fun _ z ↦ z.1
theorem hi_sub : hi m P ⊆ cluster m := fun _ z ↦ z.1

theorem lo_mono {Q : Set V → Prop} (j : ∀ D, P D → Q D) :
    lo m Q ⊆ lo m P := fun _ z ↦ ⟨z.1,fun i p ↦ z.2 i (j i p)⟩

theorem hi_mono {Q : Set V → Prop} (j : ∀ D, P D → Q D) :
    hi m P ⊆ hi m Q := by
  rintro z ⟨i,D,d,q⟩
  exact ⟨i,D,j D d,q⟩

variable [Fintype V]

theorem extremes (edge : (x,y) ∈ G ∨ (y,x) ∈ G) (proper : m ≠ ⊤)
    (interval : Interval m x y P) (ne : ∃ D, P D) :
    P (lo m P) ∧ P (hi m P) := by
  let f := (Finset.univ : Finset (Set V)).filter P
  have mem : ∀ D, D ∈ f ↔ P D := fun _ ↦ by simp [f]
  have ex : f.Nonempty := ⟨ne.choose,(mem _).mpr ne.choose_spec⟩
  let count := fun D : Set V ↦ (Finset.univ.filter fun z ↦ z ∈ D).card
  have order : ∀ {A B}, P A → P B → count A ≤ count B → A ⊆ B := by
    intro A B p q le
    by_contra no
    have ba := (band_chain edge proper (interval.1 _ p) (interval.1 _ q)).resolve_left no
    refine (Nat.not_lt_of_le le) (Finset.card_lt_card ?_)
    simp only [Finset.ssubset_def]
    refine ⟨fun z i ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ z,ba (Finset.mem_filter.mp i).2⟩,?_⟩
    exact fun sub ↦ no fun z v ↦ (Finset.mem_filter.mp
      (sub (Finset.mem_filter.mpr ⟨Finset.mem_univ z,v⟩))).2
  obtain ⟨L,l,k⟩ := Finset.exists_min_image f count ex
  obtain ⟨H,r,w⟩ := Finset.exists_max_image f count ex
  have pl := (mem L).mp l
  have ph := (mem H).mp r
  have e : lo m P = L := Set.Subset.antisymm (narrow_lo pl) fun _ i ↦
    ⟨(parts (real_of_band (interval.1 L pl))).1 i,
      fun D d ↦ order pl d (k D ((mem D).mpr d)) i⟩
  have g : hi m P = H := by
    apply Set.Subset.antisymm _ (narrow_hi ph (parts (real_of_band (interval.1 H ph))).1)
    rintro _ ⟨_,D,t,i⟩
    exact order t ph (w D ((mem D).mpr t)) i
  rw [e,g]
  exact ⟨pl,ph⟩

/-- A stored record is exactly an existential query over the original graph.
In particular the terminal trace of a query cut is realized after restriction. -/
theorem ask_iff (edge : (x,y) ∈ G ∨ (y,x) ∈ G) (proper : m ≠ ⊤)
    (interval : Interval m x y P) :
    Ask m u P A B ↔ ∃ U, Optimal G s u U ∧ P (tr m U) ∧ Oriented U A B := by
  unfold Ask
  rw [← witness_iff]
  constructor
  · rintro ⟨ne,U,h,t⟩
    obtain ⟨l,r⟩ := extremes edge proper interval ne
    have o : Oriented U (lo m P) (cluster m \ hi m P) :=
      ⟨fun _ k ↦ t.1 (.inr k),fun _ k ↦ t.2 _ (.inr k)⟩
    obtain ⟨low,high⟩ := oriented_chain lo_sub o
    have spl := span_split (real_of_band (interval.1 _ l)) (real_of_band (interval.1 _ r)) o
    obtain ⟨W,w,e,_⟩ := restrict_cut proper h spl
    exact ⟨U,h,interval.2 _ _ _ l r ⟨W,w,e⟩ low high,
      fun _ k ↦ t.1 (.inl k),fun _ k ↦ t.2 _ (.inl k)⟩
  · rintro ⟨U,h,p,t⟩
    have o := chain_oriented (narrow_lo (m:=m) p) (narrow_hi p (sub (U:=U) (m:=m)))
    exact ⟨⟨_,p⟩,U,h,fun _ k ↦ k.elim (fun z ↦ t.1 z) (fun z ↦ o.1 z),
      fun z k ↦ k.elim (t.2 z) (o.2 z)⟩

theorem left_outer (edge : (x,y) ∈ G ∨ (y,x) ∈ G) (proper : m ≠ ⊤)
    (ne : ∃ D, Left m x y a D) : lo m (Left m x y a) = lo m (Band m x y) := by
  obtain ⟨D,d,c⟩ := ne
  have l := (extremes edge proper (all_int proper) ⟨_,d⟩).1
  have k : Left m x y a (lo m (Band m x y)) :=
    ⟨l,out_down proper c (real_of_band l) (narrow_lo d)⟩
  exact Set.Subset.antisymm (narrow_lo k) (lo_mono fun _ t ↦ t.1)

theorem right_outer (edge : (x,y) ∈ G ∨ (y,x) ∈ G) (proper : m ≠ ⊤)
    (ne : ∃ D, Right m x y b D) : hi m (Right m x y b) = hi m (Band m x y) := by
  obtain ⟨D,d,c⟩ := ne
  have r := (extremes edge proper (all_int proper) ⟨_,d⟩).2
  have k : Right m x y b (hi m (Band m x y)) :=
    ⟨r,in_up proper c (real_of_band r) (narrow_hi d (parts (real_of_band d)).1)⟩
  exact Set.Subset.antisymm (hi_mono fun _ t ↦ t.1) (narrow_hi k hi_sub)

end
end FastCuts.Trace

#print axioms FastCuts.Trace.extremes
#print axioms FastCuts.Trace.ask_iff
#print axioms FastCuts.Trace.left_outer
#print axioms FastCuts.Trace.right_outer
