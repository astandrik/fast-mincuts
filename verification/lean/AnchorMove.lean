import Overlap

/-! Moving the witnesses for a present edge to anchors and back.
    'Region' specifies exactly the avoidance properties supplied by
    minimality of a common ancestor. Sides may face either way. -/

namespace FastCuts
open Set
noncomputable section
open Classical

variable {V : Type*} {G : Network V} {s u x y a b : V} {A B C T : Set V}

theorem strict_cross (edge : (x,y) ∈ G ∨ (y,x) ∈ G)
    (xa : x ∈ A) (ya : y ∉ A) (xb : x ∉ B) (yb : y ∈ B) :
    cost G (A ∩ B) + cost G (A ∪ B) + 2 ≤ cost G A + cost G B := by
  induction G with
  | nil => simp at edge
  | cons f L ih =>
    rcases (show f = (x,y) ∨ f = (y,x) ∨ (x,y) ∈ L ∨ (y,x) ∈ L from by
      rcases edge with h|h
      · rcases List.mem_cons.mp h with w|w
        · exact .inl w.symm
        exact .inr (.inr (.inl w))
      · rcases List.mem_cons.mp h with w|w
        · exact .inr (.inl w.symm)
        exact .inr (.inr (.inr w))) with rfl|rfl|g
    · have j := (inequalities L A B).1
      simp [cost_cons,crosses,xa,ya,xb,yb]
      omega
    · have j := (inequalities L A B).1
      simp [cost_cons,crosses,xa,ya,xb,yb]
      omega
    · obtain ⟨i,k⟩ := f
      have step := (inequalities [(i,k)] A B).1
      have small : ∀ W : Set V, cost [] W = 0 := by intro W; simp [cost]
      simp only [cost_cons,small,zero_add] at step
      have h := ih g
      simp only [cost_cons]
      omega

private theorem together (o : Optimal G s u C) (m : MinSide G s b B)
    (ub : u ∉ B) (inC : b ∈ C) : Optimal G s u (C ∪ B) := by
  have feasible : crosses (C ∪ B) s u := by
    rcases o.1 with h|h
    · exact .inl ⟨.inl h.1,fun x => x.elim h.2 ub⟩
    exact .inr ⟨.inl h.1,fun x => x.elim h.2 m.2.1⟩
  have cheap := m.2.2 (C ∩ B) ⟨inC,m.1⟩ (fun k => m.2.1 k.2)
  have z := (inequalities G C B).1
  exact ⟨feasible,fun W w => le_trans (by omega : cost G (C ∪ B) ≤ cost G C) (o.2 W w)⟩

private theorem subtract (o : Optimal G s u C) (m : MinSide G s b B)
    (ub : u ∉ B) (outC : b ∉ C) : Optimal G s u (C \ B) := by
  have feasible : crosses (C \ B) s u := by
    rcases o.1 with h|h
    · exact .inl ⟨⟨h.1,m.2.1⟩,fun x => h.2 x.1⟩
    exact .inr ⟨⟨h.1,ub⟩,fun x => h.2 x.1⟩
  have cheap := m.2.2 (B \ C) ⟨m.1,outC⟩ (fun k => m.2.1 k.1)
  have z := (inequalities G C B).2
  exact ⟨feasible,fun W w => le_trans (by omega : cost G (C \ B) ≤ cost G C) (o.2 W w)⟩

def Region (G : Network V) (s u : V) (T : Set V) (x y a b : V) :=
  a = x ∨ ∃ A, MinSide G s a A ∧ x ∈ A ∧ u ∉ A ∧ y ∉ A ∧ b ∉ A ∧ ∀ t ∈ T, t ∉ A

private theorem forced_out (edge : (x,y) ∈ G ∨ (y,x) ∈ G) (o : Optimal G s u C)
    (xc : x ∈ C) (yc : y ∉ C) (h : Region G s u T y x b a) : b ∉ C := by
  rcases h with rfl|⟨B,m,yb,ub,xb,_⟩
  · exact yc
  intro bc
  have z := strict_cross edge xc yc xb yb
  have k := m.2.2 (C ∩ B) ⟨bc,m.1⟩ (fun t => m.2.1 t.2)
  have q := o.2 (C ∪ B) (together o m ub bc).1
  omega

theorem forced (edge : (x,y) ∈ G ∨ (y,x) ∈ G) (o : Optimal G s u C)
    (xc : x ∈ C) (yc : y ∉ C) (ax : Region G s u T x y a b)
    (by' : Region G s u T y x b a) : a ∈ C ∧ b ∉ C := by
  refine ⟨?_,forced_out edge o xc yc by'⟩
  have h := forced_out edge.symm (optimal_flip o) yc (fun q => q xc) ax
  exact Classical.byContradiction (fun z => h z)

theorem convert_side (o : Optimal G s u C) (ac : a ∈ C) (bc : b ∉ C)
    (ax : Region G s u T x y a b) (by' : Region G s u T y x b a) :
    ∃ W, Optimal G s u W ∧ x ∈ W ∧ y ∉ W ∧ T ∩ W = T ∩ C ∧ (u ∈ W ↔ u ∈ C) := by
  obtain ⟨D,m,xd,bd,eq,du⟩ : ∃ D, Optimal G s u D ∧ x ∈ D ∧ b ∉ D ∧
      T ∩ D = T ∩ C ∧ (u ∈ D ↔ u ∈ C) := by
    rcases ax with rfl|⟨A,h,xa,ua,_,ba,no⟩
    · exact ⟨C,o,ac,bc,rfl,Iff.rfl⟩
    refine ⟨C ∪ A,together o h ua ac,Or.inr xa,fun t => t.elim bc ba,?_,?_⟩
    · ext t
      exact ⟨fun z => ⟨z.1,z.2.resolve_right (no t z.1)⟩,fun z => ⟨z.1,.inl z.2⟩⟩
    exact ⟨fun z => z.resolve_right ua,Or.inl⟩
  rcases by' with rfl|⟨B,h,yb,ub,xb,_,no⟩
  · exact ⟨D,m,xd,bd,eq,du⟩
  refine ⟨D \ B,subtract m h ub bd,⟨xd,xb⟩,fun z => z.2 yb,?_,?_⟩
  · rw [← eq]
    ext t
    exact ⟨fun z => ⟨z.1,z.2.1⟩,fun z => ⟨z.1,z.2,no t z.1⟩⟩
  exact ⟨fun z => du.mp z.1,fun z => ⟨du.mpr z,ub⟩⟩

end
#print axioms FastCuts.forced
#print axioms FastCuts.convert_side
end FastCuts
