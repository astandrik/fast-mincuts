import AnchorQuery
import Mathlib.Data.Finset.Card

/-! From two marked intervals per side to eight per peak.  The assumption on
    one side is exactly the geometric input from the normalized cactus. -/
namespace CutRecord

open FastCuts

def StartsWithin (s : ℕ → Prop) (n : ℕ) : Prop :=
  ∃ t : Finset ℕ, t.card ≤ n ∧ ∀ j, Starts s j → j ∈ t

theorem start_union {a b : ℕ → Prop} {m n : ℕ}
    (x : StartsWithin a m) (y : StartsWithin b n) :
    StartsWithin (fun j => a j ∨ b j) (m+n) := by
  obtain ⟨s,e,z⟩ := x
  obtain ⟨t,f,w⟩ := y
  refine ⟨s ∪ t,(Finset.card_union_le _ _).trans (Nat.add_le_add e f),?_⟩
  rintro j ⟨h | h,o⟩
  · exact Finset.mem_union.mpr (.inl (z _ ⟨h,o.imp_right fun l r => l (.inl r)⟩))
  exact Finset.mem_union.mpr (.inr (w _ ⟨h,o.imp_right fun l r => l (.inr r)⟩))

theorem interval_starts (l h : ℕ) : StartsWithin (fun j => l ≤ j ∧ j ≤ h) 1 := by
  refine ⟨{l},by simp,?_⟩
  rintro j ⟨⟨jl,jh⟩,a⟩
  rw [Finset.mem_singleton]
  rcases a with rfl | n
  · omega
  by_contra e
  exact n ⟨by omega,by omega⟩

def TwoIntervals (A : ℕ → Prop) : Prop :=
  ∃ l h j k, ∀ i, A i ↔ (l ≤ i ∧ i ≤ h) ∨ (j ≤ i ∧ i ≤ k)

theorem from_intervals {A : ℕ → Prop} (h : TwoIntervals A) : StartsWithin A 2 := by
  obtain ⟨a,b,c,d,t⟩ := h
  have eq : A = fun i => (a ≤ i ∧ i ≤ b) ∨ (c ≤ i ∧ i ≤ d) :=
    funext fun i => propext (t i)
  rw [eq]
  exact start_union (interval_starts a b) (interval_starts c d)

variable {V : Type*} [Fintype V] {E : Network V} {s : V}
variable {P Q : Set V} {m r : Node E s}

def Trace (pos : V → ℕ) (r : Node E s) (A : Set V) (i : ℕ) :=
  ∃ u, name E s u = r ∧ pos u = i ∧ u ∈ A

omit [Fintype V] in
theorem trace_union (pos : V → ℕ) (r : Node E s) (A B : Set V) :
    Trace pos r (A ∪ B) = fun i => Trace pos r A i ∨ Trace pos r B i := by
  funext i
  apply propext
  constructor
  · rintro ⟨u,y,z,h|h⟩
    · exact .inl ⟨u,y,z,h⟩
    exact .inr ⟨u,y,z,h⟩
  · rintro (⟨u,y,z,h⟩ | ⟨u,y,z,h⟩)
    · exact ⟨u,y,z,.inl h⟩
    exact ⟨u,y,z,.inr h⟩

/-- This is an assumption on the chosen order of terminals, not on the
    unknown aggregate answer.  The empty set allows unused slots. -/
def CactusOrder (pos : V → ℕ) (r : Node E s) :=
  ∀ A : Set V, A = ∅ ∨ (∃ u ∈ cluster r, MinSide E s u A) →
    TwoIntervals (Trace pos r A)

omit [Fintype V] in
theorem slots {A : Set V} {pos : V → ℕ} (layout : CactusOrder pos r)
    (a : Mark E s (cluster r) P Q A) : StartsWithin (Trace pos r A) 2 := by
  apply from_intervals
  apply layout
  rcases a with z|⟨u,t,l⟩
  · exact .inl z
  exact .inr ⟨u,t,l.1⟩

theorem eight_runs {pos : V → ℕ} (g : ConnectedAt E s)
    (layout : CactusOrder pos r) (p : P.Nonempty) (q : Q.Nonempty)
    (high : Peak (name E s) (Report m P Q) r) :
    StartsWithin (Present (name E s) pos (Report m P Q) r) 8 := by
  obtain ⟨A,B,C,D,a,b,c,d,h⟩ := peak_cover g p q high
  have eq : Present (name E s) pos (Report m P Q) r =
      Trace pos r ((A ∪ B) ∪ (C ∪ D)) := by
    funext i
    apply propext
    constructor
    · rintro ⟨v,n,t,u⟩
      exact ⟨v,n,t,(h _ n).mp u⟩
    · rintro ⟨v,n,t,u⟩
      exact ⟨v,n,t,(h _ n).mpr u⟩
  rw [eq,trace_union,trace_union,trace_union]
  exact start_union (start_union (slots layout a) (slots layout b))
    (start_union (slots layout c) (slots layout d))

/-- Length-d intervals at the two ends cover a path of length h when
    d is the largest fitting power of two.  Edge positions are zero-based. -/
theorem dyadic_cover (h d i : ℕ) (lo : d ≤ h) (hi : h < 2*d) :
    i < h ↔ i < d ∨ (h-d ≤ i ∧ i < h) := by omega

theorem overlapping_or (h d : ℕ) (lo : d ≤ h) (hi : h < 2*d) (hit : ℕ → Prop) :
    (∃ i, i < h ∧ hit i) ↔
    (∃ i, i < d ∧ hit i) ∨ (∃ i, h-d ≤ i ∧ i < h ∧ hit i) := by
  constructor
  · rintro ⟨i,w,t⟩
    rcases (dyadic_cover h d i lo hi).mp w with q|q
    · exact .inl ⟨i,q,t⟩
    exact .inr ⟨i,q.1,q.2,t⟩
  · rintro (⟨i,j,t⟩|⟨i,_,j,t⟩)
    · exact ⟨i,lt_of_lt_of_le j lo,t⟩
    exact ⟨i,j,t⟩

#print axioms CutRecord.eight_runs
#print axioms CutRecord.overlapping_or
end CutRecord
