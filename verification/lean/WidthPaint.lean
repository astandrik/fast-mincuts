import Mathlib.Order.Extension.Linear
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Sets
import Mathlib.Order.Cover
import Mathlib.Logic.Relation

/-! Two colours suffice on each ancestor set.
    The proof here uses finite induction only. The convention is x ≤ y iff
    y is a reflexive ancestor of x. A larger key means an earlier vertex. -/

namespace TwoForests

variable {V : Type*} [PartialOrder V]

def Apart (a b : V) : Prop := ¬a ≤ b ∧ ¬b ≤ a

theorem Apart.rev {a b : V} (h : Apart a b) : Apart b a := ⟨h.2,h.1⟩

def Narrow (x : V) : Prop :=
  ∀ ⦃a b c : V⦄, x ≤ a → x ≤ b → x ≤ c → Apart a b → Apart a c → ¬ Apart b c

def LocalTwo (V : Type*) [PartialOrder V] : Prop := ∀ x : V, Narrow x

structure Priority (V : Type*) [PartialOrder V] (K : Type*) [LinearOrder K] where
  key : V → K
  mono : Monotone key
  inj : Function.Injective key

noncomputable def somePriority (V : Type*) [PartialOrder V] :
    Priority V (LinearExtension V) where
  key := toLinearExtension
  mono := toLinearExtension.monotone
  inj := fun _ _ h => h

variable {K : Type*} [LinearOrder K]

def Proper (s : V → Prop) (c : V → Bool) : Prop :=
  ∀ ⦃u v : V⦄, s u → s v → Apart u v → c u ≠ c v

theorem colors_equal {a b z : Bool} (ha : a ≠ z) (hb : b ≠ z) : a = b :=
  (Bool.eq_not_of_ne ha).trans (Bool.eq_not_of_ne hb).symm

private theorem old_color {x y : V} (h : Narrow x) (t : Finset V)
    (lo : ∀ u ∈ t, x ≤ u) (hy : x ≤ y) (hm : ∀ u ∈ t, ¬u ≤ y)
    {c : V → Bool} (hc : Proper (· ∈ t) c)
    {u v : V} (hu : u ∈ t) (hv : v ∈ t) (hu' : Apart y u) (hv' : Apart y v)
    (hz : ∃ z ∈ t, Apart u z) (huv : u ≤ v) : c u = c v := by
  obtain ⟨z,zmem,uz⟩ := hz
  have yz : y ≤ z := by
    by_contra yn
    exact h (lo u hu) hy (lo z zmem) hu'.rev uz ⟨yn,hm z zmem⟩
  have vz : Apart v z :=
    ⟨fun e => uz.1 (huv.trans e), fun e => hv'.1 (yz.trans e)⟩
  exact colors_equal (hc hu zmem uz) (hc hv zmem vz)

private theorem extend_paint {x y : V} (h : Narrow x) (t : Finset V)
    (lo : ∀ u ∈ t, x ≤ u) (hy : x ≤ y) (hm : ∀ u ∈ t, ¬u ≤ y)
    {c : V → Bool} (hc : Proper (· ∈ t) c) :
    ∃ d, Proper (fun u => u = y ∨ u ∈ t) d := by
  classical
  let active := fun u => u ∈ t ∧ Apart y u ∧ ∃ z ∈ t, Apart u z
  have same : ∀ u v, active u → active v → c u = c v := by
    rintro u v ⟨hu,pu,au⟩ ⟨hv,pv,av⟩
    by_cases e : u ≤ v
    · exact old_color h t lo hy hm hc hu hv pu pv au e
    have f : v ≤ u := by
      by_contra f
      exact h hy (lo u hu) (lo v hv) pu pv ⟨e,f⟩
    exact (old_color h t lo hy hm hc hv hu pv pu av f).symm
  obtain ⟨b,hb⟩ : ∃ b, ∀ u, active u → c u = b := by
    by_cases e : ∃ u, active u
    · obtain ⟨u,hu⟩ := e
      exact ⟨c u,fun v hv => same v u hv hu⟩
    exact ⟨false,fun v hv => (e ⟨v,hv⟩).elim⟩
  let d := fun u => if u = y then !b else if Apart y u then b else c u
  have fixc : ∀ {u v}, u ∈ t → v ∈ t → Apart u v → d u = c u := by
    intro u v hu hv hn
    have ne : u ≠ y := fun e => hm u hu (le_of_eq e)
    dsimp [d]
    rw [if_neg ne]
    by_cases a : Apart y u
    · rw [if_pos a,hb u ⟨hu,a,v,hv,hn⟩]
    rw [if_neg a]
  have ny : ∀ {v}, Apart y v → d y ≠ d v := by
    intro v hv
    have ne : v ≠ y := fun e => hv.2 (le_of_eq e)
    simp [d,ne,hv]
  refine ⟨d,?_⟩
  intro u v iu iv huv
  rcases iu with rfl | iu
  · exact ny huv
  rcases iv with rfl | iv
  · exact (ny huv.rev).symm
  rw [fixc iu iv huv,fixc iv iu huv.rev]
  exact hc iu iv huv

theorem paint_finset (p : Priority V K) {x : V} (h : Narrow x)
    (s : Finset V) (lo : ∀ u ∈ s, x ≤ u) : ∃ c, Proper (· ∈ s) c := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases e : s.Nonempty
    · obtain ⟨y,hy,hm⟩ := s.exists_min_image p.key e
      have low : ∀ u ∈ s.erase y, x ≤ u :=
        fun u hu => lo u (Finset.mem_erase.mp hu).2
      have mn : ∀ u ∈ s.erase y, ¬u ≤ y := by
        intro u hu le
        obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hu
        exact ne (p.inj (le_antisymm (p.mono le) (hm u mem)))
      obtain ⟨c,hc⟩ := ih _ (Finset.erase_ssubset hy) low
      obtain ⟨d,hd⟩ := extend_paint h _ low (lo y hy) mn hc
      have mem : ∀ {u}, u ∈ s → u = y ∨ u ∈ s.erase y := by
        intro u hu
        exact or_iff_not_imp_left.mpr fun hn => Finset.mem_erase.mpr ⟨hn,hu⟩
      exact ⟨d,fun _ _ hu hv => hd (mem hu) (mem hv)⟩
    exact ⟨fun _ => false,fun u _ hu => (e ⟨u,hu⟩).elim⟩

variable [Fintype V]

theorem paint_cone (p : Priority V K) {x : V} (h : Narrow x) :
    ∃ c, Proper (x ≤ ·) c := by
  classical
  let s := Finset.univ.filter (x ≤ ·)
  have mem : ∀ u, u ∈ s ↔ x ≤ u := by intro u; simp [s]
  obtain ⟨c,hc⟩ := paint_finset p h s fun u => (mem u).mp
  exact ⟨c,fun u v hu hv => hc ((mem u).mpr hu) ((mem v).mpr hv)⟩

end TwoForests
