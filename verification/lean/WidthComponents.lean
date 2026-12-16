import WidthPaint

namespace TwoForests

variable {V : Type*} [PartialOrder V]
variable {K : Type*} [LinearOrder K]


def Link (x a b : V) : Prop := x ≤ a ∧ x ≤ b ∧ Apart a b

abbrev Connected (x : V) := Relation.ReflTransGen (Link x)

variable {x v a b r : V}

theorem Link.rev (e : Link x a b) : Link x b a :=
  ⟨e.2.1,e.1,e.2.2.rev⟩

theorem Connected.back (h : Connected x a b) : Connected x b a := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact .head e.rev ih

theorem Connected.enlarge (xv : x ≤ v) (h : Connected v a b) : Connected x a b := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact .tail ih ⟨xv.trans e.1,xv.trans e.2.1,e.2.2⟩

theorem Connected.inside (xa : x ≤ a) (h : Connected x a b) : x ≤ b := by
  cases h with
  | refl => exact xa
  | tail _ e => exact e.2.1

def Hub (p : Priority V K) (x a r : V) : Prop :=
  Connected x a r ∧ ∀ b, Connected x a b → p.key b ≤ p.key r

def Canonical (p : Priority V K) (x : V) (c : V → Bool) : Prop :=
  Proper (x ≤ ·) c ∧ ∀ a r, Hub p x a r → c r = false

variable {p : Priority V K}

theorem Hub.move (h : Hub p x a r) (ab : Connected x a b) : Hub p x b r :=
  ⟨(Connected.back ab).trans h.1,fun z hz => h.2 z (ab.trans hz)⟩

theorem Hub.unique (hr : Hub p x a r) (hb : Hub p x a b) : r = b :=
  p.inj (le_antisymm (hb.2 _ hr.1) (hr.2 _ hb.1))

variable [Fintype V]

theorem hub_exists (p : Priority V K) (x a : V) : ∃ r, Hub p x a r := by
  classical
  let s := Finset.univ.filter (Connected x a)
  have mem : ∀ u, u ∈ s ↔ Connected x a u := by intro u; simp [s]
  obtain ⟨r,hr,hm⟩ := s.exists_max_image p.key ⟨a,(mem a).mpr .refl⟩
  exact ⟨r,(mem r).mp hr,fun b hb => hm b ((mem b).mpr hb)⟩

theorem canonical_exists (p : Priority V K) {x : V} (h : Narrow x) :
    ∃ c, Canonical p x c := by
  classical
  obtain ⟨c,hc⟩ := paint_cone p h
  let top := fun a => (hub_exists p x a).choose
  have peak : ∀ a, Hub p x a (top a) := fun a => (hub_exists p x a).choose_spec
  let d := fun a => xor (c a) (c (top a))
  refine ⟨d,?_,?_⟩
  · intro a b ha hb ap
    have conn : Connected x a b := .single ⟨ha,hb,ap⟩
    have eq := ((peak a).move conn).unique (peak b)
    have ne := hc ha hb ap
    dsimp [d]
    rw [eq]
    cases c (top b) <;> simp [ne]
  · intro a r hr
    have eq := (peak r).unique (hr.move hr.1)
    simp [d,eq]

omit [Fintype V] in
theorem agrees {c d : V → Bool} (hc : Proper (x ≤ ·) c) (hd : Proper (x ≤ ·) d)
    (h : Connected x a b) (ha : c a = d a) : c b = d b := by
  induction h with
  | refl => exact ha
  | tail _ e ih =>
    have eq := (hc e.1 e.2.1 e.2.2).symm
    rw [ih] at eq
    exact colors_equal eq (hd e.1 e.2.1 e.2.2).symm

/- A walk in the larger graph starting on an old edge stays below the old
   component. This proves stability without ordering all components. -/
omit [Fintype V] in
theorem walk_below (h : Narrow x) (xv : x ≤ v) (e : Link v a b)
    (w : Connected x a r) : ∃ y, Connected v a y ∧ r ≤ y := by
  induction w with
  | refl => exact ⟨a,.refl,le_rfl⟩
  | @tail u z _ step ih =>
    obtain ⟨y,ay,uy⟩ := ih
    by_cases le : z ≤ y
    · exact ⟨y,ay,le⟩
    by_cases vz : v ≤ z
    · have iy := Connected.inside e.1 ay
      have nz : ¬y ≤ z := fun f => step.2.2.1 (uy.trans f)
      exact ⟨z,.tail ay ⟨iy,vz,nz,le⟩,le_rfl⟩
    by_cases za : z ≤ a
    · exact ⟨a,.refl,za⟩
    by_cases zb : z ≤ b
    · exact ⟨b,.single e,zb⟩
    exact (h (xv.trans e.1) (xv.trans e.2.1) step.2.1 e.2.2
      ⟨fun f => vz (e.1.trans f),za⟩ ⟨fun f => vz (e.2.1.trans f),zb⟩).elim

omit [Fintype V] in
theorem Hub.stable (hr : Hub p v a r) (h : Narrow x) (xv : x ≤ v) (e : Link v a b) :
    Hub p x a r := by
  refine ⟨Connected.enlarge xv hr.1,?_⟩
  intro z wz
  obtain ⟨y,hy,zy⟩ := walk_below h xv e wz
  exact (p.mono zy).trans (hr.2 _ hy)

theorem stable_color {c d : V → Bool} (hc : Canonical p x c) (hd : Canonical p v d)
    (h : Narrow x) (xv : x ≤ v) (e : Link v a b) : c a = d a := by
  obtain ⟨r,hr⟩ := hub_exists p v a
  have pc : Proper (v ≤ ·) c :=
    fun _ _ i j => hc.1 (xv.trans i) (xv.trans j)
  exact agrees pc hd.1 (Connected.back hr.1)
    ((hc.2 _ _ (hr.stable h xv e)).trans (hd.2 _ _ hr).symm)

end TwoForests
