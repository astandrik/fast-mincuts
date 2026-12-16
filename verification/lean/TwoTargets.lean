import SelectorPath
import Mathlib.Data.Fintype.Option

/-! The two-colour rule must work on restricted target sets, not just on
principal cones. Fix the earliest member separately in each connected
component of the incomparability graph. -/
namespace ForestCost.Routing.Base
open Finset TwoForests
noncomputable section
open Classical
variable {V : Type*} [PartialOrder V] {K : Type*} [LinearOrder K]

theorem no_triple {T : Finset V} (h : Cap T 2) {a b c : V} (pa : a ∈ T)
    (pb : b ∈ T) (pc : c ∈ T) (ab : Apart a b) (ac : Apart a c) (bc : Apart b c) :
    False := by
  have i : Independent ({a,b,c} : Finset V) := by
    intro x ix y iy e
    simp only [mem_insert,mem_singleton] at ix iy
    unfold Apart at ab ac bc
    grind
  have sub : ({a,b,c} : Finset V) ⊆ T :=
    insert_subset pa (insert_subset pb (singleton_subset_iff.mpr pc))
  have ne : a ≠ b := fun e ↦ ab.1 e.le
  have ns : a ≠ c := fun e ↦ ac.1 e.le
  have nt : b ≠ c := fun e ↦ bc.1 e.le
  have := h _ sub i
  simp [ne,ns,nt] at this

theorem two_paint {T : Finset V} (h : Cap T 2) : ∃ c, Proper (· ∈ T) c := by
  let _ : Fintype (WithBot T) := inferInstanceAs (Fintype (Option T))
  have pull : ∀ a b : T, Apart (a : WithBot T) (b : WithBot T) ↔ Apart a.val b.val := by
    intro a b
    simp only [Apart,WithBot.coe_le_coe]
    rfl
  have n : Narrow (⊥ : WithBot T) := by
    intro a b c _ _ _ ab ac bc
    obtain ⟨x,rfl⟩ := WithBot.ne_bot_iff_exists.mp
      (show a ≠ ⊥ from fun e ↦ ab.1 (e.le.trans bot_le))
    obtain ⟨y,rfl⟩ := WithBot.ne_bot_iff_exists.mp
      (show b ≠ ⊥ from fun e ↦ ab.2 (e.le.trans bot_le))
    obtain ⟨z,rfl⟩ := WithBot.ne_bot_iff_exists.mp
      (show c ≠ ⊥ from fun e ↦ ac.2 (e.le.trans bot_le))
    exact no_triple h x.property y.property z.property
      ((pull _ _).mp ab) ((pull _ _).mp ac) ((pull _ _).mp bc)
  obtain ⟨c,g⟩ := paint_cone (somePriority _) n
  refine ⟨fun v ↦ if hv : v ∈ T then c ((⟨v,hv⟩ : T) : WithBot T) else false,?_⟩
  intro u v i j e
  simp only [dif_pos i,dif_pos j]
  exact g bot_le bot_le ((pull _ _).mpr e)

def Adj (x : Finset V) (a b : V) : Prop := a ∈ x ∧ b ∈ x ∧ Apart a b

abbrev InComp (x : Finset V) := Relation.ReflTransGen (Adj x)

variable {x v : Finset V} {a b r : V}

theorem Adj.rev (e : Adj x a b) : Adj x b a :=
  ⟨e.2.1,e.1,e.2.2.rev⟩

theorem InComp.back (h : InComp x a b) : InComp x b a := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact .head e.rev ih

theorem InComp.enlarge (xv : UpIn v x) (h : InComp v a b) : InComp x a b := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact .tail ih ⟨xv.1 e.1,xv.1 e.2.1,e.2.2⟩

theorem InComp.inside (xa : a ∈ x) (h : InComp x a b) : b ∈ x := by
  cases h with
  | refl => exact xa
  | tail _ e => exact e.2.1

def Head (p : Priority V K) (x : Finset V) (a r : V) : Prop :=
  InComp x a r ∧ ∀ b, InComp x a b → p.key b ≤ p.key r

def Painted (p : Priority V K) (x : Finset V) (c : V → Bool) : Prop :=
  Proper (· ∈ x) c ∧ ∀ a r, Head p x a r → c r = false

variable {p : Priority V K}

theorem Head.move (h : Head p x a r) (ab : InComp x a b) : Head p x b r :=
  ⟨(InComp.back ab).trans h.1,fun z hz ↦ h.2 z (ab.trans hz)⟩

theorem Head.unique (hr : Head p x a r) (hb : Head p x a b) : r = b :=
  p.inj (le_antisymm (hb.2 _ hr.1) (hr.2 _ hb.1))

variable [Fintype V]

theorem head_exists (p : Priority V K) (x : Finset V) (a : V) : ∃ r, Head p x a r := by
  classical
  let s := Finset.univ.filter (InComp x a)
  have mem : ∀ u, u ∈ s ↔ InComp x a u := by intro u; simp [s]
  obtain ⟨r,hr,hm⟩ := s.exists_max_image p.key ⟨a,(mem a).mpr .refl⟩
  exact ⟨r,(mem r).mp hr,fun b hb ↦ hm b ((mem b).mpr hb)⟩

theorem paint (p : Priority V K) {x : Finset V} (h : Cap x 2) :
    ∃ c, Painted p x c := by
  classical
  obtain ⟨c,hc⟩ := two_paint h
  let top := fun a ↦ (head_exists p x a).choose
  have peak : ∀ a, Head p x a (top a) := fun a ↦ (head_exists p x a).choose_spec
  let d := fun a ↦ xor (c a) (c (top a))
  refine ⟨d,?_,?_⟩
  · intro a b ha hb ap
    have conn : InComp x a b := .single ⟨ha,hb,ap⟩
    have eq := ((peak a).move conn).unique (peak b)
    have ne := hc ha hb ap
    dsimp [d]
    rw [eq]
    cases c (top b) <;> simp [ne]
  · intro a r hr
    have eq := (peak r).unique (hr.move hr.1)
    simp [d,eq]

omit [Fintype V] in
theorem inherits {c d : V → Bool} (hc : Proper (· ∈ x) c) (hd : Proper (· ∈ x) d)
    (h : InComp x a b) (ha : c a = d a) : c b = d b := by
  induction h with
  | refl => exact ha
  | tail _ e ih =>
    have eq := (hc e.1 e.2.1 e.2.2).symm
    rw [ih] at eq
    exact colors_equal eq (hd e.1 e.2.1 e.2.2).symm

/- A walk in the larger graph starting on an old edge stays below the old
   component. This proves stability without ordering all components. -/
omit [Fintype V] in
theorem walk_below (h : Cap x 2) (xv : UpIn v x) (e : Adj v a b)
    (w : InComp x a r) : ∃ y, InComp v a y ∧ r ≤ y := by
  induction w with
  | refl => exact ⟨a,.refl,le_rfl⟩
  | @tail u z _ step ih =>
    obtain ⟨y,ay,uy⟩ := ih
    by_cases le : z ≤ y
    · exact ⟨y,ay,le⟩
    by_cases vz : z ∈ v
    · have iy := InComp.inside e.1 ay
      have nz : ¬y ≤ z := fun f ↦ step.2.2.1 (uy.trans f)
      exact ⟨z,.tail ay ⟨iy,vz,nz,le⟩,le_rfl⟩
    by_cases za : z ≤ a
    · exact ⟨a,.refl,za⟩
    by_cases zb : z ≤ b
    · exact ⟨b,.single e,zb⟩
    exact (no_triple h (xv.1 e.1) (xv.1 e.2.1) step.2.1 e.2.2
      ⟨fun f ↦ vz (xv.2 _ e.1 _ step.2.1 f),za⟩ ⟨fun f ↦ vz (xv.2 _ e.2.1 _ step.2.1 f),zb⟩).elim

omit [Fintype V] in
theorem Head.stable (hr : Head p v a r) (h : Cap x 2) (xv : UpIn v x) (e : Adj v a b) :
    Head p x a r := by
  refine ⟨InComp.enlarge xv hr.1,?_⟩
  intro z wz
  obtain ⟨y,hy,zy⟩ := walk_below h xv e wz
  exact (p.mono zy).trans (hr.2 _ hy)

theorem stable_color {c d : V → Bool} (hc : Painted p x c) (hd : Painted p v d)
    (h : Cap x 2) (xv : UpIn v x) (e : Adj v a b) : c a = d a := by
  obtain ⟨r,hr⟩ := head_exists p v a
  have pc : Proper (· ∈ v) c :=
    fun _ _ i j ↦ hc.1 (xv.1 i) (xv.1 j)
  exact inherits pc hd.1 (InComp.back hr.1)
    ((hc.2 _ _ (hr.stable h xv e)).trans (hd.2 _ _ hr).symm)


end
end ForestCost.Routing.Base

#print axioms ForestCost.Routing.Base.two_paint
#print axioms ForestCost.Routing.Base.stable_color
