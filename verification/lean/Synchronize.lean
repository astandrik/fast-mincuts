import LayerPick

/-! The entry vertex is independent of all colour coordinates except the
residue. Before a width drop, the subsequent choice ignores the last coordinate. -/
namespace ForestCost.Routing
open Finset Relation
noncomputable section
open Classical
variable {V : Type*} [PartialOrder V]
variable {R S A B H I : Finset V} {x y z v w : V} {k j t : ℕ}

variable [Fintype V] {C : Type*} {F : Policy V C} {p : V → V → V}

def phase (t : ℕ) : Fin 4 := ⟨t%4,Nat.mod_lt _ (by decide)⟩

theorem sync (progress : Progress p) (pos : 1 ≤ k) (cap : Cap (Seen R v) (k+1))
    (a : x ∈ Seen (level R k t) v) :
    ∃ w, v ≤ w ∧ x ∈ Seen (level R k t) w ∧
      ¬(Seen (level R k (t+2)) w).Nonempty ∧
      ∀ c : Colours k C, c.1 = phase t → Walk p (lift F R c) v w := by
  let S := level R k (t+2)
  by_cases m : (Seen S v).Nonempty
  · let w := first (Seen S v) v
    have w0 : w ∈ Seen S v := (first_best m v).1
    obtain ⟨w1,w2⟩ := seen_mem.mp w0
    have wx : w < x := two_apart cap le_rfl a w0
    refine ⟨w,w2.le,seen_mem.mpr ⟨(seen_mem.mp a).1,wx⟩,?_,?_⟩
    · rintro ⟨z,hz⟩
      have i : z ∈ Seen S v := (seen_up w2.le).1 hz
      have o := (seen_mem.mp hz).2
      exact o.ne (first_top m i o.le).symm
    intro c h
    apply inevitable progress w2.le
    intro z vz zw
    have w3 : w ∈ Seen S z := seen_mem.mpr ⟨w1,zw⟩
    have r : c.1.val = t % 4 := by rw [h]; rfl
    have d : (t+2)%2 = c.1.val%2 := by omega
    obtain ⟨le,ne,par⟩ := top_info pos (show (Seen (level R k (t+2)) z).Nonempty from
      ⟨w,w3⟩) d
    by_cases e : top R k z c.1 = t+2
    · have l : lift F R c z = first (Seen S z) z :=
        barrier_choice e ⟨w,w3⟩ (by omega)
      have f : first (Seen S z) z = w := first_same (seen_up vz).1 m w3
      rw [l,f]
      exact ⟨zw,le_rfl⟩
    have step := at_high (F:=F) (c:=c) ne
    have cap' := cap.sub (seen_up vz).1
    exact ⟨(seen_mem.mp step).2,(two_apart cap' (by omega) w3 step).le⟩
  exact ⟨v,le_rfl,a,m,fun _ _ ↦ .refl⟩

omit [Fintype V] in
/-- Once synchronized, every vertex on the way to x sees layer t as top. -/
theorem on_layer {e : Fin 4} (pos : 1 ≤ k) (a : x ∈ Seen (level R k t) v)
    (stop : ¬(Seen (level R k (t+2)) v).Nonempty) (eq : e = phase t)
    (vw : v ≤ w) (wx : w < x) : top R k w e = t := by
  have g : e.val = t % 4 := by rw [eq]; rfl
  have z : x ∈ Seen (level R k t) w := seen_mem.mpr ⟨(seen_mem.mp a).1,wx⟩
  apply at_top pos ⟨x,z⟩ (by omega)
  exact fun ⟨y,h⟩ ↦ stop ⟨y,(seen_up vw).1 h⟩

theorem after_drop (progress : Progress p) (pos : 1 ≤ k)
    (total : Total F) (route : Routes p F k)
    (a : x ∈ Seen (level R k t) v)
    (stop : ¬(Seen (level R k (t+2)) v).Nonempty)
    (small : Cap (Seen (level R k t) v) k) :
    ∃ c₂ : C, ∀ j c₁,
      Walk p (lift F R ((phase t,j,c₁,c₂) : Colours k C)) v x := by
  obtain ⟨c₂,path⟩ := route _ v small x a
  refine ⟨c₂,fun j c₁ ↦ imitate progress path ?_⟩
  intro w vw wx
  let c : Colours k C := (phase t,j,c₁,c₂)
  have here := on_layer pos a stop (e:=c.1) rfl vw wx
  have small' := small.sub (seen_up vw).1
  have same : stage F (level R k t) c w = F (level R k t) c₂ w := by
    rw [stage,if_pos small']
  have member : stage F (level R k t) c w ∈ Seen (level R k t) w := by
    rw [same]
    exact total _ _ _ ⟨x,seen_mem.mpr ⟨(seen_mem.mp a).1,wx⟩⟩
  exact (recursive_choice here rfl member).trans same

theorem before_drop (progress : Progress p) (pos : 1 ≤ k)
    (total : Total F) (route : Routes p F k)
    (cap : Cap (Seen (level R k t) v) (k+1))
    (a : x ∈ Seen (level R k t) v)
    (stop : ¬(Seen (level R k (t+2)) v).Nonempty)
    (wide : ¬Cap (Seen (level R k t) v) k) :
    ∃ c : Colours k C, c.1 = phase t ∧ Walk p (lift F R c) v x := by
  let L := level R k t
  let A := front (Seen L v) (k+1)
  have h : Front (Seen L v) (k+1) A := front_ok cap wide
  obtain ⟨z,e,no⟩ := miss a h.1
  obtain ⟨j,sel⟩ := named h.1.2.2 e
  have xv : x ∈ Seen (avoid L z) v :=
    seen_mem.mpr ⟨mem_filter.mpr ⟨(seen_mem.mp a).1,no⟩,(seen_mem.mp a).2⟩
  obtain ⟨c₁,path⟩ := route _ v (reduced cap h e) x xv
  obtain ⟨u,vu,ux,endcase,prefixPath⟩ :=
    follow_until progress path (fun w ↦ ¬Cap (Seen L w) k)
  have enter : ∀ c₂, Walk p (lift F R ((phase t,j,c₁,c₂) : Colours k C)) v u := by
    intro c₂
    apply prefixPath
    intro w vw wx active
    let c : Colours k C := (phase t,j,c₁,c₂)
    have sameFront : front (Seen L w) (k+1) = A := constant (seen_up vw) cap active
    have same : stage F L c w = F (avoid L z) c₁ w := by
      rw [stage,if_neg active,sameFront,sel w]
    have m : stage F L c w ∈ Seen L w := by
      rw [same]
      have xw : x ∈ Seen (avoid L z) w := seen_mem.mpr ⟨(seen_mem.mp xv).1,wx⟩
      exact ideal_sub (filter_subset _ _) (total _ _ _ ⟨_,xw⟩)
    exact (recursive_choice (on_layer pos a stop (e:=c.1) rfl vw wx) rfl m).trans same
  rcases ux.eq_or_lt with eq|lt
  · exact ⟨(phase t,j,c₁,c₁),rfl,eq ▸ enter c₁⟩
  have drop : Cap (Seen L u) k := not_not.mp (endcase.resolve_left lt.ne)
  have n : ¬(Seen (level R k (t+2)) u).Nonempty :=
    fun ⟨y,g⟩ ↦ stop ⟨y,(seen_up vu).1 g⟩
  obtain ⟨c₂,finish⟩ := after_drop progress pos total route
    (seen_mem.mpr ⟨(seen_mem.mp a).1,lt⟩) n drop
  exact ⟨(phase t,j,c₁,c₂),rfl,(enter c₂).trans (finish j c₁)⟩

theorem layer_routes (progress : Progress p) (pos : 1 ≤ k)
    (total : Total F) (route : Routes p F k) : Routes p (lift (k:=k) F) (k+1) := by
  intro R v cap x a
  obtain ⟨t,i⟩ := exists_level pos (seen_mem.mp a).1
  have xv := seen_mem.mpr ⟨i,(seen_mem.mp a).2⟩
  obtain ⟨w,vw,xw,stop,reach⟩ := sync (F:=F) progress pos cap xv
  have wc := local_cap (j:=t) (cap.sub (seen_up vw).1)
  by_cases small : Cap (Seen (level R k t) w) k
  · obtain ⟨c,g⟩ := after_drop progress pos total route xw stop small
    let j : Fin (k+1) := ⟨0,Nat.zero_lt_succ _⟩
    exact ⟨(phase t,j,c,c),(reach _ rfl).trans (g j c)⟩
  obtain ⟨c,e,m⟩ := before_drop progress pos total route wc xw stop small
  exact ⟨c,(reach c e).trans m⟩

end
end ForestCost.Routing

#print axioms ForestCost.Routing.sync
#print axioms ForestCost.Routing.after_drop
#print axioms ForestCost.Routing.before_drop
#print axioms ForestCost.Routing.layer_routes
