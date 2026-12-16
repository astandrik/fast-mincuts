import RankBits

/-! A finite set of ancestor targets can be routed using one bit for
each possible strict decrease in the number of visible targets. -/
namespace ForestCost.Targets
open Finset Relation
noncomputable section
open Classical

variable {V : Type*} [Fintype V] {d h : ℕ} {r : V → V → Prop}
variable {R : Finset V} {v x : V}

def Track (r : V → V → Prop) (R : Finset V) (p : V → V → V)
    (C : Finset ℕ) (u w : V) :=
  ∃ y ∈ View r R u, (smaller (View r R u) y).card =
    (C ∩ prefixSet (View r R u)).card ∧ w = p u y

def Next (r : V → V → Prop) (p : V → V → V) :=
  ∀ u y, ReflTransGen r u y → u ≠ y → r u (p u y) ∧ ReflTransGen r (p u y) y

omit [Fintype V] in
theorem hop (r : V → V → Prop) : ∃ p, Next r p := by
  have pick : ∀ u y, ∃ w, ReflTransGen r u y → u ≠ y → r u w ∧ ReflTransGen r w y := by
    intro u y
    by_cases e : ReflTransGen r u y ∧ u ≠ y
    · obtain ⟨w,i,j⟩ := e.1.cases_head.resolve_left e.2
      exact ⟨w,fun _ _ ↦ ⟨i,j⟩⟩
    exact ⟨u,fun t q ↦ (e ⟨t,q⟩).elim⟩
  choose f p using pick
  exact ⟨f,p⟩

omit [Fintype V] in
theorem shrink {u w : V} (dag : ∀ a b, ReflTransGen r a b → ReflTransGen r b a → a = b)
    (e : r u w) : View r R w ⊆ View r R u := by
  intro y j
  obtain ⟨m,k,g⟩ := visible.mp j
  exact visible.mpr ⟨m,.head e k,fun d ↦ g (dag w y k (d ▸ ReflTransGen.single e))⟩

theorem program (ir : ∀ a, ¬r a a)
    (dag : ∀ a b, ReflTransGen r a b → ReflTransGen r b a → a = b)
    {p : V → V → V} (step : Next r p) (target : x ∈ View r R v) :
    ∃ bits : Finset ℕ, bits ⊆ prefixSet (View r R v) ∧
      bits.card = (smaller (View r R v) x).card ∧
      ∀ C : Finset ℕ, C ∩ prefixSet (View r R v) = bits →
        ReflTransGen (Track r R p C) v x := by
  let size := fun y ↦ (View r univ y).card
  generalize eq : size v = n
  induction n using Nat.strong_induction_on generalizing v with
  | h n ih =>
    obtain ⟨root,reach,diff⟩ := visible.mp target
    obtain ⟨e,g⟩ := step v x reach diff
    let w := p v x
    have go : r v w := e
    by_cases same : w = x
    · have lt := rank_lt target
      have le : (smaller (View r R v) x).card ≤ (prefixSet (View r R v)).card := by
        rw [prefixSet,card_range]
        omega
      obtain ⟨bits,i,j⟩ := exists_subset_card_eq le
      refine ⟨bits,i,j,fun C fit ↦ .single ⟨x,target,?_,same.symm⟩⟩
      rw [fit,j]
    have z : x ∈ View r R w := visible.mpr ⟨root,g,same⟩
    have smallerSize : size w < n := by
      rw [← eq]
      apply card_lt_card
      refine ⟨shrink dag go,fun bad ↦ ?_⟩
      have vw : v ≠ w := fun f ↦ ir _ (show r v v by rw [f] at go ⊢; exact go)
      have i : w ∈ View r univ v := visible.mpr ⟨mem_univ _,.single go,vw⟩
      exact (visible.mp (bad i)).2.2 rfl
    obtain ⟨b,i,l,tail⟩ := ih _ smallerSize z rfl
    have down : View r R w ⊆ View r R v := shrink dag go
    obtain ⟨out,u,t,m⟩ := extend down z i l
    refine ⟨out,u,t,fun C fit ↦ .head (b:=w) ⟨x,target,?_,rfl⟩ (tail C ?_)⟩
    · rw [fit,t]
    rw [← m,← fit,inter_assoc,inter_eq_right.mpr (prefix_mono down)]

theorem sparse {R : Finset V} (ir : ∀ a, ¬r a a)
    (dag : ∀ a b, ReflTransGen r a b → ReflTransGen r b a → a = b)
    (size : ∀ v, (View r R v).card ≤ h+1) :
    ∃ f : Fin (2^h) → V → V → Prop, Serves r R f := by
  obtain ⟨p,hp⟩ := hop r
  let words := (range h).powerset
  have num : words.card = 2^h := by simp [words]
  let encode := equivFinOfCardEq num
  let f := fun i ↦ Track r R p (encode.symm i).val
  have sub : ∀ i, f i ≤ r := by
    rintro i v w ⟨y,j,_,rfl⟩
    obtain ⟨_,path,ne⟩ := visible.mp j
    exact (hp v y path ne).1
  refine ⟨f,sub,?_,?_⟩
  · rintro i v z w ⟨y,j,k,rfl⟩ ⟨x,t,n,rfl⟩
    rw [unique_rank j t (k.trans n.symm)]
  intro v x y
  constructor
  · intro path
    by_cases same : v = x
    · subst x
      exact ⟨⟨0,Nat.two_pow_pos _⟩,.refl⟩
    have j : x ∈ View r R v := visible.mpr ⟨y,path,same⟩
    obtain ⟨b,subB,_,go⟩ := program ir dag hp j
    have cap := size v
    have good : b ∈ words := mem_powerset.mpr (subB.trans (range_mono (by omega)))
    refine ⟨encode ⟨b,good⟩,?_⟩
    dsimp [f]
    rw [Equiv.symm_apply_apply]
    exact go b (inter_eq_left.mpr subB)
  rintro ⟨i,z⟩
  exact ReflTransGen.mono (sub i) _ _ z

theorem antichain (ir : ∀ a, ¬r a a)
    (dag : ∀ a b, ReflTransGen r a b → ReflTransGen r b a → a = b)
    (width : Width r (h+1)) (a : Anti r R) :
    ∃ f : Fin (2^h) → V → V → Prop, Serves r R f := by
  apply sparse ir dag
  intro v
  exact width v (View r R v) (fun _ j ↦ (visible.mp j).2.1)
    (fun _ i _ j ↦ a _ (visible.mp i).1 _ (visible.mp j).1)

end
end ForestCost.Targets
#print axioms ForestCost.Targets.program
#print axioms ForestCost.Targets.sparse
#print axioms ForestCost.Targets.antichain
