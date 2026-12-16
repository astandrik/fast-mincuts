import TripleCuts
import WidthPaint

/-! Exact semantics of node records and field inheritance.
    The order on nodes points upward. Coordinates are local to a node. -/

namespace CutRecord

variable {V D I : Type*} [PartialOrder D]
variable {group : V → D} {F G : V → Prop} {whereAt : V → ℕ}
variable {m r a b c : D} {u : V} {i : ℕ}

def Hit (group : V → D) (F : V → Prop) (r : D) : Prop :=
  ∃ u, group u = r ∧ F u

def Peak (group : V → D) (F : V → Prop) (r : D) : Prop :=
  Hit group F r ∧ ∀ t, Hit group F t → ¬r < t

def InCone (group : V → D) (F : V → Prop) (m : D) : Prop :=
  ∀ u, F u → m ≤ group u

def FullBelow (group : V → D) (F : V → Prop) (m : D) : Prop :=
  ∀ ⦃v w⦄, F v → m ≤ group w → group w < group v → F w

def Present (group : V → D) (whereAt : V → ℕ) (F : V → Prop) (r : D) (i : ℕ) : Prop :=
  ∃ u, group u = r ∧ whereAt u = i ∧ F u

def Starts (A : ℕ → Prop) (i : ℕ) : Prop := A i ∧ (i = 0 ∨ ¬A (i-1))
def Ends (A : ℕ → Prop) (i : ℕ) : Prop := A i ∧ ¬A (i+1)

theorem no_three (width : TwoForests.Narrow m) (support : InCone group F m)
    (ha : Peak group F a) (hb : Peak group F b) (hc : Peak group F c) :
    a = b ∨ a = c ∨ b = c := by
  have inside : ∀ t, Hit group F t → m ≤ t := by
    rintro t ⟨w,rfl,f⟩
    exact support w f
  have apart : ∀ {l k}, Peak group F l → Peak group F k → l ≠ k → TwoForests.Apart l k :=
    fun {_ _} x y ne =>
     ⟨fun e => x.2 _ y.1 (lt_of_le_of_ne e ne),fun e => y.2 _ x.1 (lt_of_le_of_ne e (Ne.symm ne))⟩
  by_cases ab : a = b
  · exact .inl ab
  by_cases ac : a = c
  · exact .inr (.inl ac)
  by_cases bc : b = c
  · exact .inr (.inr bc)
  exact (width (inside _ ha.1) (inside _ hb.1) (inside _ hc.1)
    (apart ha hb ab) (apart ha hc ac) (apart hb hc bc)).elim

theorem peak_above [Fintype D] (h : Hit group F a) :
    ∃ r, Peak group F r ∧ a ≤ r := by
  classical
  let f := TwoForests.somePriority D
  let s := Finset.univ.filter (fun v => Hit group F v ∧ a ≤ v)
  have mem : ∀ v, v ∈ s ↔ Hit group F v ∧ a ≤ v := by intro v; simp [s]
  obtain ⟨r,ir,maximal⟩ := s.exists_max_image f.key ⟨a,(mem a).mpr ⟨h,le_rfl⟩⟩
  obtain ⟨hit,ar⟩ := (mem r).mp ir
  refine ⟨r,⟨hit,?_⟩,ar⟩
  intro t ht rt
  exact rt.ne (f.inj (le_antisymm (f.mono rt.le)
    (maximal _ ((mem _).mpr ⟨ht,ar.trans rt.le⟩))))

/-- Maximal consecutive intervals are encoded by their two inclusive ends. -/
def Runs (A : ℕ → Prop) (l h : ℕ) :=
  Starts A l ∧ Ends A h ∧ ∀ j, l ≤ j → j ≤ h → A j

theorem in_run {A : ℕ → Prop} (bound : ∃ n, ∀ j, A j → j ≤ n) :
    A i ↔ ∃ l h, Runs A l h ∧ l ≤ i ∧ i ≤ h := by
  classical
  constructor
  · intro hit
    obtain ⟨n,hi⟩ := bound
    let P := fun j => j ≤ i ∧ ∀ t, j ≤ t → t ≤ i → A t
    have anyP : ∃ j, P j := ⟨i,le_rfl,fun t a b => (le_antisymm a b) ▸ hit⟩
    let l := Nat.find anyP
    have lp : P l := Nat.find_spec anyP
    have st : Starts A l := by
      refine ⟨lp.2 l le_rfl lp.1,?_⟩
      by_cases z : l = 0
      · exact .inl z
      right
      intro h
      have small : P (l-1) := by
        refine ⟨by have := lp.1; omega,?_⟩
        intro t ht tm
        rcases lt_or_ge t l with k | k
        · have eq : t = l-1 := by omega
          exact eq.symm ▸ h
        exact lp.2 t k tm
      exact (by omega : ¬l ≤ l-1) (Nat.find_min' anyP small)
    let S := (Finset.range (n+1)).filter (fun j => i ≤ j ∧ ∀ t, i ≤ t → t ≤ j → A t)
    have e : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hi i hit; omega),
      le_rfl,fun t a b => (le_antisymm a b) ▸ hit⟩
    obtain ⟨r,hr,maximal⟩ := S.exists_max_image id ⟨i,e⟩
    obtain ⟨_,ir,good⟩ := Finset.mem_filter.mp hr
    have en : Ends A r := by
      refine ⟨good r ir le_rfl,?_⟩
      intro h
      have k : r+1 ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hi _ h; omega),by omega,?_⟩
        intro t a b
        by_cases q : t = r+1
        · exact q.symm ▸ h
        exact good t a (by omega)
      exact (by omega : ¬r+1 ≤ r) (maximal (r+1) k)
    refine ⟨l,r,⟨st,en,?_⟩,lp.1,ir⟩
    intro j a b
    exact (le_total j i).elim (lp.2 j a) (fun h => good j h b)
  · rintro ⟨_,_,h,a,b⟩
    exact h.2.2 i a b

def Decoded (group : V → D) (whereAt : V → ℕ) (F : V → Prop) (u : V) :=
  ∃ r, Peak group F r ∧
    (group u < r ∨ (group u = r ∧
      ∃ l h, Runs (Present group whereAt F r) l h ∧ l ≤ whereAt u ∧ whereAt u ≤ h))

theorem lookup [Fintype D] (full : FullBelow group F m) (mu : m ≤ group u)
    (unique : ∀ v w, group v = group w → whereAt v = whereAt w → v = w)
    (bounded : ∃ n, ∀ v, whereAt v ≤ n) :
    F u ↔ Decoded group whereAt F u := by
  have finite : ∀ r, ∃ n, ∀ j, Present group whereAt F r j → j ≤ n := by
    obtain ⟨n,h⟩ := bounded
    exact fun _ => ⟨n,by rintro _ ⟨v,_,rfl,_⟩; exact h v⟩
  constructor
  · intro f
    obtain ⟨r,h,a⟩ := peak_above (group:=group) (F:=F) (a:=group u) ⟨u,rfl,f⟩
    refine ⟨r,h,?_⟩
    rcases a.eq_or_lt with eq | lt
    · exact .inr ⟨eq,(in_run (finite r)).mp ⟨u,eq,rfl,f⟩⟩
    exact .inl lt
  · rintro ⟨r,h,lt|⟨eq,mx⟩⟩
    · obtain ⟨v,ev,f⟩ := h.1
      exact full f mu (ev.symm ▸ lt)
    obtain ⟨v,g,c,f⟩ := (in_run (finite r)).mpr mx
    exact (unique v u (g.trans eq.symm) c) ▸ f

variable {edge : I → V → Prop}

theorem Peak.restrict (h : Peak group F r) (g : Hit group G r)
    (incl : ∀ u, G u → F u) : Peak group G r := by
  refine ⟨g,?_⟩
  rintro t ⟨u,hu,v⟩
  exact h.2 t ⟨u,hu,incl u v⟩

theorem peak_selector (identity : ∀ u, F u ↔ ∃ e, edge e u)
    (h : Peak group F r) : ∃ e, Peak group (edge e) r := by
  obtain ⟨u,q,z⟩ := h.1
  obtain ⟨e,v⟩ := (identity u).mp z
  exact ⟨e,h.restrict ⟨u,q,v⟩ (fun x y => (identity x).mpr ⟨e,y⟩)⟩

/-- Every run boundary has a same-kind source field at the same peak.
    Left and right boundaries need not come from the same constituent. -/
theorem endpoint_selector (identity : ∀ u, F u ↔ ∃ e, edge e u)
    (h : Peak group F r) (left : Bool) (i : ℕ)
    (h0 : (if left then Starts else Ends) (Present group whereAt F r) i) :
    ∃ e, Peak group (edge e) r ∧
      (if left then Starts else Ends) (Present group whereAt (edge e) r) i := by
  have at_i : Present group whereAt F r i := by
    cases left <;> exact h0.1
  obtain ⟨u,g,c,f⟩ := at_i
  obtain ⟨e,w⟩ := (identity _).mp f
  have inc : ∀ z, edge e z → F z := fun z hz => (identity z).mpr ⟨e,hz⟩
  have sub : ∀ j, Present group whereAt (edge e) r j → Present group whereAt F r j := by
    rintro j ⟨t,a,b,y⟩
    exact ⟨t,a,b,inc t y⟩
  refine ⟨e,h.restrict ⟨u,g,w⟩ inc,?_⟩
  cases left
  · exact ⟨⟨u,g,c,w⟩,fun r => h0.2 (sub _ r)⟩
  · exact ⟨⟨u,g,c,w⟩,h0.2.imp_right fun k a => k (sub _ a)⟩

#print axioms CutRecord.lookup
#print axioms CutRecord.endpoint_selector

end CutRecord
