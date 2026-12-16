import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.Infix
import Mathlib.Logic.Relation

/-! A finite family of small-width ancestor cones. Relations point from child to
parent. Lists are read from the most recently added label. For convenience all
bounded words are vertices. Empty words and unused representatives are isolated. -/

namespace ForestCost
open Relation
variable {V : Type*} {A : Type*} {k h : ℕ}

def Anti (r : V → V → Prop) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ReflTransGen r x y → x = y

def Width (r : V → V → Prop) (k : ℕ) : Prop :=
  ∀ v (S : Finset V), (∀ x ∈ S, ReflTransGen r v x) → Anti r S → S.card ≤ k

/-- A level certificate implies acyclicity and height at most h+1.
Consecutive levels on every input edge also preclude transitive arcs. -/
def Graded (r : V → V → Prop) (h : ℕ) : Prop :=
  ∃ lvl : V → ℕ, (∀ x, lvl x ≤ h) ∧ ∀ x y, r x y → lvl x = lvl y + 1

def Binary (r : V → V → Prop) : Prop :=
  ∀ v, ∃ a b, ∀ x, r v x → x = a ∨ x = b

def Covers {I : Type*} (r : V → V → Prop) (f : I → V → V → Prop) : Prop :=
  (∀ i x y, f i x y → r x y) ∧
  (∀ i x y z, f i x y → f i x z → y = z) ∧
  ∀ x y, ReflTransGen r x y ↔ ∃ i, ReflTransGen (f i) x y

namespace Words
open List Finset
noncomputable section
open Classical

abbrev Vertex (A : Type*) (h : ℕ) := {w : List A // w.length ≤ h + 1}

abbrev allWords (A : Type*) [Fintype A] (h : ℕ) : Fintype (Vertex A h) :=
  (List.finite_length_le A (h+1)).fintype

variable [LinearOrder A] {a b c : A} {p q : List A} {v w z : Vertex A h}

def key : List A → A → List A
  | [], a => [a]
  | b :: p, a => min a b :: max a b :: p

theorem swap : key (b :: p) a = key (a :: p) b := by
  simp [key,min_comm,max_comm]

@[simp] theorem size (p : List A) (a : A) : (key p a).length = p.length + 1 := by
  cases p <;> simp [key]

@[simp] theorem letters (p : List A) (a c : A) : c ∈ key p a ↔ c = a ∨ c ∈ p := by
  cases p with
  | nil => simp [key]
  | cons b p =>
    rcases le_total a b with h|h
    · simp [key,min_eq_left h,max_eq_right h]
    simp [key,min_eq_right h,max_eq_left h,or_left_comm]

theorem pair_eq {x y : A} {l : List A} (e : key (b :: p) a = key (y :: l) x) :
    p = l ∧ (a = x ∧ b = y ∨ a = y ∧ b = x) := by
  rcases le_total a b with u|u <;> rcases le_total x y with v|v <;>
    simp [key,u,v] at e <;>
    grind

/-- The most recent pair is unordered. The tail has a fixed order. -/
def Step (v w : Vertex A h) :=
  ∃ p a b, v.val = key (b :: p) a ∧ w.val = key p a

theorem shorter (e : Step v w) : v.val.length = w.val.length + 1 ∧ 0 < w.val.length := by
  obtain ⟨p,a,b,i,j⟩ := e
  simp [i,j]

theorem graded : Graded (Step : Vertex A h → Vertex A h → Prop) h := by
  refine ⟨fun x ↦ x.val.length - 1,fun x ↦ ?_,fun x y e ↦ ?_⟩
  · exact Nat.sub_le_iff_le_add.mpr x.property
  change x.val.length - 1 = y.val.length - 1 + 1
  have := shorter e
  omega

def atWord (p : List A) (a : A) (e : p.length ≤ h) : Vertex A h :=
  ⟨key p a,(size p a).le.trans (Nat.add_le_add_right e 1)⟩

theorem choices (g : v.val = key (b :: p) a) (e : Step v w) :
    w.val = key p a ∨ w.val = key p b := by
  obtain ⟨l,x,y,i,j⟩ := e
  obtain ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := pair_eq (g.symm.trans i)
  · exact .inl j
  exact .inr j

theorem binary : Binary (Step : Vertex A h → Vertex A h → Prop) := by
  intro x
  by_cases e : ∃ y, Step x y
  · obtain ⟨y,p,a,b,g,_⟩ := e
    have k := x.property
    rw [g,size,length_cons] at k
    have bound : p.length ≤ h := by omega
    refine ⟨atWord p a bound,atWord p b bound,fun y t ↦ ?_⟩
    exact (choices g t).imp Subtype.ext Subtype.ext
  exact ⟨x,x,fun y t ↦ (e ⟨y,t⟩).elim⟩

theorem support (walk : ReflTransGen Step v w) : ∀ a ∈ w.val, a ∈ v.val := by
  induction walk with
  | refl => exact fun _ g ↦ g
  | @tail u t _ edge ih =>
    obtain ⟨p,x,y,i,j⟩ := edge
    intro a z
    apply ih
    rw [j,letters] at z
    rw [i,letters,List.mem_cons]
    exact z.imp_right Or.inr

theorem follow (src : v.val = key p a) (dst : w.val = key q a) (suf : q <:+ p) :
    ReflTransGen Step v w := by
  obtain ⟨r,rfl⟩ := suf
  induction r generalizing v with
  | nil =>
    have eq : v = w := Subtype.ext (src.trans dst.symm)
    exact eq ▸ ReflTransGen.refl
  | cons b r ih =>
    have cap := v.property
    rw [src,size,cons_append,length_cons] at cap
    let u : Vertex A h := atWord (r ++ q) a (by omega)
    exact .head (b:=u) ⟨r++q,a,b,src,rfl⟩ (ih rfl)

theorem cone (src : v.val = key p a) (walk : ReflTransGen Step v z) :
    (∃ (b : A) (q : List A) (w : Vertex A h), p = b :: q ∧
      w.val = key q b ∧ ReflTransGen Step w z) ∨
    ∃ q, q <:+ p ∧ z.val = key q a := by
  induction p generalizing v with
  | nil =>
    rcases walk.cases_head with rfl|⟨_,e,_⟩
    · exact .inr ⟨[],suffix_refl _,src⟩
    have s := shorter e
    rw [src,size,length_nil] at s
    omega
  | cons b p ih =>
    rcases walk.cases_head with rfl|⟨u,e,path⟩
    · exact .inr ⟨_,suffix_refl _,src⟩
    rcases choices src e with k|k
    · rcases ih k path with ⟨c,q,w,rfl,hc,f⟩|⟨q,s,l⟩
      · have len := u.property
        rw [k,size,length_cons] at len
        let t : Vertex A h := atWord (c::q) b (by simp; omega)
        have edge : Step t w := ⟨q,c,b,swap,hc⟩
        exact .inl ⟨b,c::q,t,rfl,rfl,.head edge f⟩
      exact .inr ⟨q,s.trans (suffix_cons _ _),l⟩
    exact .inl ⟨b,p,u,rfl,k,path⟩

theorem width_key (src : v.val = key p a) (S : Finset (Vertex A h))
    (up : ∀ x ∈ S, ReflTransGen Step v x) (anti : Anti Step S) :
    S.card ≤ p.length + 1 := by
  induction p generalizing a v S with
  | nil =>
    rw [length_nil, Nat.zero_add,card_le_one]
    have eq : ∀ w ∈ S, v = w := by
      intro w hw
      rcases (up w hw).cases_head with e|⟨_,g,_⟩
      · exact e
      have q := shorter g
      rw [src,size,length_nil] at q
      omega
    exact fun i hi j hj ↦ (eq i hi).symm.trans (eq j hj)
  | cons b p ih =>
    have len := v.property
    rw [src,size,length_cons] at len
    let t : Vertex A h := atWord p b (by omega)
    let pred := ReflTransGen Step t
    have c := ih (a:=b) (v:=t) rfl (S.filter pred)
      (fun _ f ↦ (mem_filter.mp f).2) (fun i f j g ↦
        anti i (mem_filter.mp f).1 j (mem_filter.mp g).1)
    have branch : ∀ w ∈ S.filter (fun z ↦ ¬ pred z), ∃ q, q <:+ b::p ∧ w.val = key q a := by
      intro w hw
      obtain ⟨j,no⟩ := mem_filter.mp hw
      rcases cone src (up w j) with ⟨x,r,z,e,m,hz⟩|ok
      · obtain ⟨rfl,rfl⟩ := List.cons.inj e
        have e' : z = t := Subtype.ext m
        rw [e'] at hz
        exact (no hz).elim
      exact ok
    have n : (S.filter fun z ↦ ¬pred z).card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨q,sx,vx⟩ := branch x hx
      obtain ⟨r,sy,vy⟩ := branch y hy
      rcases le_total q.length r.length with l|l
      · exact (anti y (mem_filter.mp hy).1 x (mem_filter.mp hx).1
          (follow vy vx (suffix_of_suffix_length_le sx sy l))).symm
      exact anti x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
        (follow vx vy (suffix_of_suffix_length_le sy sx l))
    have sum := card_filter_add_card_filter_not (s:=S) pred
    rw [length_cons]
    omega

theorem width : Width (Step : Vertex A h → Vertex A h → Prop) (h+1) := by
  intro v S up anti
  by_cases ex : ∃ w, Step v w
  · obtain ⟨w,p,a,b,s,_⟩ := ex
    have len := v.property
    rw [s,size] at len
    exact (width_key s S up anti).trans len
  have one : S.card ≤ 1 := by
    apply card_le_one.mpr
    have each : ∀ w ∈ S, v = w :=
      fun w i ↦ (up w i).cases_head.resolve_right fun ⟨z,e,_⟩ ↦ ex ⟨z,e⟩
    exact fun x i y j ↦ (each x i).symm.trans (each y j)
  omega

end
end Words
end ForestCost

#print axioms ForestCost.Words.graded
#print axioms ForestCost.Words.binary
#print axioms ForestCost.Words.width
