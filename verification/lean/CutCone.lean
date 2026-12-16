import BoundaryRecord
import TwoForests

/-! From actual minimum sides to an ancestor-cone index.
The poset of distinct farthest sides is built from the edge list.
Its extra top is the whole vertex set, representing the source. -/
namespace FastCuts

open Set CutRecord

variable {V : Type*} {E : Network V} {s u v w : V}
noncomputable section
open Classical

def envelope (E : Network V) (s u : V) : Set V :=
  if u = s then univ else {x | Far E s u x}

theorem min_exists (E : Network V) (h : u ≠ s) : ∃ C, MinSide E s u C := by
  let good := fun n => ∃ C : Set V, u ∈ C ∧ s ∉ C ∧ cost E C = n
  have e : ∃ n, good n := ⟨_,{u},rfl,fun w => h (Eq.symm w),rfl⟩
  obtain ⟨C,p,q,r⟩ := Nat.find_spec e
  exact ⟨C,p,q,fun U m l => r.le.trans (Nat.find_min' e ⟨U,m,l,rfl⟩)⟩

theorem belongs (E : Network V) (s v : V) : v ∈ envelope E s v := by
  by_cases e : v = s
  · simp [envelope,e]
  obtain ⟨C,b⟩ := min_exists E e
  rw [envelope,if_neg e]
  exact ⟨C,b,b.1⟩

theorem below_envelope {C : Set V} (h : MinSide E s u C) : C ⊆ envelope E s u := by
  have us : u ≠ s := fun k => h.2.1 (k ▸ h.1)
  rw [envelope, if_neg us]
  exact fun _ y => ⟨C,h,y⟩

theorem excludes (E : Network V) (k : u ≠ s) : s ∉ envelope E s u := by
  rw [envelope,if_neg k]
  rintro ⟨X,h,g⟩
  exact h.2.1 g

variable [Fintype V]

theorem envelope_min (E : Network V) (h : u ≠ s) : MinSide E s u (envelope E s u) := by
  obtain ⟨C,p⟩ := min_exists E h
  have hit : FastCuts.Hit E s ∅ ∅ u := ⟨C,p,empty_subset _,by simp⟩
  obtain ⟨M,m⟩ := largest_exists hit
  have eq : envelope E s u = M := by
    apply Set.Subset.antisymm _ (below_envelope m.1)
    rw [envelope,if_neg h]
    rintro x ⟨T,q,w⟩
    exact m.2.2 T q ⟨empty_subset _,by simp⟩ w
  rw [eq]
  exact m.1

theorem envelope_iff : envelope E s v ⊆ envelope E s u ↔ v ∈ envelope E s u := by
  constructor
  · exact fun k => k (belongs _ _ _)
  intro h
  by_cases us : u = s
  · simp [envelope,us]
  have vs : v ≠ s := by
    rintro rfl
    exact excludes E us h
  have q := min_inter_union (envelope_min E vs) (envelope_min E us) h
  exact fun _ z => below_envelope q.2 (.inl z)

def Node (E : Network V) (s : V) := Set.range (envelope E s)

instance (E : Network V) (s : V) : PartialOrder (Node E s) :=
  inferInstanceAs (PartialOrder (Set.range (envelope E s)))

instance (E : Network V) (s : V) : Fintype (Node E s) :=
  inferInstanceAs (Fintype (Set.range (envelope E s)))

def name (E : Network V) (s u : V) : Node E s := ⟨envelope E s u,u,rfl⟩

omit [Fintype V] in
theorem represented (x : Node E s) : ∃ z, name E s z = x := by
  obtain ⟨t,v,h⟩ := x
  exact ⟨v,Subtype.ext h⟩

theorem name_iff : name E s v ≤ name E s u ↔ v ∈ envelope E s u :=
  envelope_iff

theorem topmost (a : Node E s) : a ≤ name E s s := by
  obtain ⟨z,rfl⟩ := represented a
  rw [name_iff]
  simp [envelope]

instance (E : Network V) (s : V) : OrderTop (Node E s) where
  top := name E s s
  le_top := topmost

theorem narrow (g : ConnectedAt E s) : TwoForests.LocalTwo (Node E s) := by
  intro x a b c xa xb xc ab ac bc
  obtain ⟨r,rfl⟩ := represented x
  obtain ⟨u,rfl⟩ := represented a
  obtain ⟨v,rfl⟩ := represented b
  obtain ⟨w,rfl⟩ := represented c
  have h : u ≠ s := by rintro rfl; exact ab.2 (topmost _)
  have i : v ≠ s := by rintro rfl; exact ab.1 (topmost _)
  have j : w ≠ s := by rintro rfl; exact ac.1 (topmost _)
  have miss : ∀ {z l : V}, ¬name E s z ≤ name E s l → z ∉ envelope E s l :=
    fun {_ _} n q => n (name_iff.mpr q)
  exact three_minima g (envelope_min E h) (envelope_min E i) (envelope_min E j)
    (fun t => t.elim (miss ab.1) (miss ac.1))
    (fun t => t.elim (miss ab.2) (miss bc.1))
    (fun t => t.elim (miss ac.2) (miss bc.2))
    ⟨r,⟨name_iff.mp xa,name_iff.mp xb⟩,name_iff.mp xc⟩

/-- The finite-order theorem on the quotient obtained directly from E. -/
theorem cut_forests (g : ConnectedAt E s) :
    ∃ f : Bool → Node E s → Node E s → Prop,
      (∀ b, TwoForests.Parents (f b)) ∧
      ∀ v u, v ∈ envelope E s u ↔ ∃ b, Relation.ReflTransGen (f b) (name E s v) (name E s u) := by
  obtain ⟨f,par,rep⟩ := TwoForests.two_forests.mp (narrow g)
  exact ⟨f,par,fun v u => name_iff.symm.trans (rep _ _)⟩

variable {P Q : Set V} {m r : Node E s}

def Report (m : Node E s) (P Q : Set V) (v : V) : Prop :=
  m ≤ name E s v ∧ Sep E s v P Q

theorem report_full (p : ∀ x ∈ P, name E s x ≤ m)
    (q : ∀ y ∈ Q, name E s y ≤ m) :
    FullBelow (name E s) (Report m P Q) m := by
  intro v w hit lo strict
  have ne : w ≠ s := by
    rintro rfl
    exact strict.not_ge (topmost _)
  exact ⟨lo,propagate hit.2 (envelope_min E ne) (fun e => strict.not_ge (name_iff.mpr e))
    (fun x hx => name_iff.mp ((p _ hx).trans lo)) (fun y hy => name_iff.mp ((q _ hy).trans lo))⟩

theorem report_width (g : ConnectedAt E s) {a b c : Node E s}
    (ha : Peak (name E s) (Report m P Q) a)
    (hb : Peak (name E s) (Report m P Q) b)
    (hc : Peak (name E s) (Report m P Q) c) :
    a = b ∨ a = c ∨ b = c :=
  no_three (narrow g m) (fun _ h => h.1) ha hb hc

theorem report_decode (p : ∀ x ∈ P, name E s x ≤ m)
    (q : ∀ y ∈ Q, name E s y ≤ m) (c : m ≤ name E s u)
    (pos : V → ℕ) (inj : ∀ x y, name E s x = name E s y → pos x = pos y → x = y)
    (bound : ∃ n, ∀ v, pos v ≤ n) :
    Sep E s u P Q ↔ Decoded (name E s) pos (Report m P Q) u :=
  (and_iff_right c).symm.trans (lookup (report_full p q) c inj bound)

theorem node_value (r : Node E s) :
    EqualValues E s {v | name E s v = r} := by
  intro a b ga gb A B ha hb
  change name E s a = r at ga
  change name E s b = r at gb
  have ua : a ≠ s := by rintro rfl; exact ha.2.1 ha.1
  have ub : b ≠ s := by rintro rfl; exact hb.2.1 hb.1
  have ma := envelope_min E ua
  have mb := envelope_min E ub
  have eq : envelope E s a = envelope E s b :=
    congrArg (fun x : Node E s => x.val) (ga.trans gb.symm)
  calc
    cost E A = cost E (envelope E s a) :=
      le_antisymm (ha.2.2 _ ma.1 ma.2.1) (ma.2.2 _ ha.1 ha.2.1)
    _ = cost E (envelope E s b) := congrArg (cost E) eq
    _ = cost E B :=
      le_antisymm (mb.2.2 _ hb.1 hb.2.1) (hb.2.2 _ mb.1 mb.2.1)

theorem peak_cover (g : ConnectedAt E s) (p : P.Nonempty) (q : Q.Nonempty)
    (high : Peak (name E s) (Report m P Q) r) :
    let T := {v | name E s v = r}
    ∃ A B C D, Mark E s T P Q A ∧ Mark E s T P Q B ∧
      Mark E s T Q P C ∧ Mark E s T Q P D ∧
      ∀ u ∈ T, Report m P Q u ↔ u ∈ (A ∪ B) ∪ (C ∪ D) := by
  obtain ⟨x,hx,gx⟩ := high.1
  obtain ⟨A,B,C,D,pa,pb,pc,pd,h⟩ := four_sides g p q (node_value r)
  refine ⟨A,B,C,D,pa,pb,pc,pd,?_⟩
  intro u hu
  have iu : name E s u = r := hu
  have ge : m ≤ name E s u := gx.1.trans (hx.trans iu.symm).le
  exact (and_iff_right ge).trans (h u hu)

end

#print axioms FastCuts.peak_cover
#print axioms FastCuts.cut_forests
#print axioms FastCuts.report_decode

end FastCuts
