import P2411_19319.Algorithms

/-!
# 2411.19319, Section 5: Proposition 5.1, indecomposable components

Source: arXiv:2411.19319v2, pages 15–16.
-/

open CategoryTheory Limits

noncomputable section

namespace P2411_19319

variable (k : Type) [Field k]

theorem p51d_adj_comp (T : FinQuiver) (e : T.E) :
    (SimpleGraph.fromRel T.Adj).connectedComponentMk (T.tgt e) =
      (SimpleGraph.fromRel T.Adj).connectedComponentMk (T.src e) := by
  by_cases h : T.src e = T.tgt e
  · rw [h]
  · refine SimpleGraph.ConnectedComponent.eq.2 (SimpleGraph.Adj.reachable ?_)
    rw [SimpleGraph.fromRel_adj]
    exact ⟨fun h' => h h'.symm, Or.inr ⟨e, rfl, rfl⟩⟩

theorem p51d_mem_predV (P : FinQuiver) (p x : P.V) :
    p ∈ P.predV x ↔ ∃ e, P.src e = p ∧ P.tgt e = x := by
  classical
  unfold FinQuiver.predV
  simp

theorem p51d_rooted {T : FinQuiver} (nxt : T.V → T.V) (h1 : ∀ e, nxt (T.src e) = T.tgt e)
    (h2 : ∀ v, (∀ e, T.src e ≠ v) → nxt v = v) (h3 : ∀ v, ∃ n, ∀ e, T.src e ≠ nxt^[n] v)
    (huniq : ∀ e e' : T.E, T.src e = T.src e' → e = e')
    (S : T.V → Prop) (hcl : ∀ e, S (T.src e) → S (T.tgt e))
    (hreach : ∀ v w, S v → S w → (SimpleGraph.fromRel T.Adj).Reachable v w)
    (hne : ∃ v, S v) : (T.induced S).IsRootedTree := by
  classical
  have F1 : ∀ v, S v → S (nxt v) := by
    intro v hv
    by_cases h : ∃ e, T.src e = v
    · obtain ⟨e, rfl⟩ := h
      rw [h1]; exact hcl e hv
    · rw [h2 v (fun e he => h ⟨e, he⟩)]; exact hv
  have F2 : ∀ n v, S v → S (nxt^[n] v) := by
    intro n
    induction n with
    | zero => intro v hv; exact hv
    | succ n ih => intro v hv; exact ih _ (F1 v hv)
  have inv : ∀ s, (∀ e, T.src e ≠ s) → ∀ v w,
      (SimpleGraph.fromRel T.Adj).Reachable v w →
      (∃ n, nxt^[n] v = s) → ∃ n, nxt^[n] w = s := by
    intro s hs v w hvw
    have hs' : nxt s = s := h2 s hs
    have key : ∀ a b, nxt a = b → ((∃ n, nxt^[n] a = s) ↔ ∃ n, nxt^[n] b = s) := by
      intro a b hab
      subst hab
      constructor
      · rintro ⟨n, hn⟩
        cases n with
        | zero =>
          refine ⟨0, ?_⟩
          have : a = s := hn
          show nxt a = s
          rw [this, hs']
        | succ m => exact ⟨m, hn⟩
      · rintro ⟨n, hn⟩
        exact ⟨n + 1, hn⟩
    rw [SimpleGraph.reachable_iff_reflTransGen] at hvw
    induction hvw with
    | refl => exact fun h => h
    | tail _ hadj ih =>
      intro hv
      have hb := ih hv
      rw [SimpleGraph.fromRel_adj] at hadj
      obtain ⟨-, ⟨e, he1, he2⟩ | ⟨e, he1, he2⟩⟩ := hadj
      · have := h1 e
        rw [he1, he2] at this
        exact (key _ _ this).1 hb
      · have := h1 e
        rw [he1, he2] at this
        exact (key _ _ this).2 hb
  have sinkUniq : ∀ s s', (∀ e, T.src e ≠ s) → S s → (∀ e, T.src e ≠ s') → S s' → s = s' := by
    intro s s' hs hSs hs' hSs'
    obtain ⟨n, hn⟩ := inv s hs s s' (hreach s s' hSs hSs') ⟨0, rfl⟩
    have : nxt^[n] s' = s' := Function.iterate_fixed (h2 s' hs') n
    exact (this.symm.trans hn).symm
  obtain ⟨v0, hv0⟩ := hne
  obtain ⟨n0, hn0⟩ := h3 v0
  have hσS : S (nxt^[n0] v0) := F2 n0 v0 hv0
  generalize nxt^[n0] v0 = σ at hn0 hσS
  have reachEdge : ∀ (x y : (T.induced S).V),
      (x.1 = y.1 ∨ ∃ e, T.src e = x.1 ∧ T.tgt e = y.1) →
      (SimpleGraph.fromRel (T.induced S).Adj).Reachable x y := by
    intro x y h
    by_cases hxy : x = y
    · rw [hxy]
    · refine SimpleGraph.Adj.reachable ?_
      rw [SimpleGraph.fromRel_adj]
      refine ⟨hxy, Or.inl ?_⟩
      rcases h with h | ⟨e, he1, he2⟩
      · exact absurd (Subtype.ext h) hxy
      · exact ⟨Subtype.mk e ⟨by rw [he1]; exact x.2, by rw [he2]; exact y.2⟩,
          Subtype.ext he1, Subtype.ext he2⟩
  have F3 : ∀ n (v : T.V) (hv : S v), ∃ hn : S (nxt^[n] v),
      (SimpleGraph.fromRel (T.induced S).Adj).Reachable (Subtype.mk v hv)
        (Subtype.mk (nxt^[n] v) hn) := by
    intro n
    induction n with
    | zero => intro v hv; exact ⟨hv, SimpleGraph.Reachable.refl _⟩
    | succ n ih =>
      intro v hv
      obtain ⟨hn, hr⟩ := ih (nxt v) (F1 v hv)
      refine ⟨hn, SimpleGraph.Reachable.trans ?_ hr⟩
      apply reachEdge
      by_cases h : ∃ e, T.src e = v
      · obtain ⟨e, he⟩ := h
        right
        exact ⟨e, he, by rw [← h1 e, he]⟩
      · left
        exact h2 v (fun e he => h ⟨e, he⟩) |>.symm
  have reachσ : ∀ u : (T.induced S).V,
      (SimpleGraph.fromRel (T.induced S).Adj).Reachable u (Subtype.mk σ hσS) := by
    intro u
    obtain ⟨u0, hu0⟩ := u
    obtain ⟨n, hn⟩ := h3 u0
    obtain ⟨hSn, hr⟩ := F3 n u0 hu0
    have : nxt^[n] u0 = σ := sinkUniq _ _ hn (F2 n u0 hu0) hn0 hσS
    subst this
    exact hr
  have hPe : ∀ e : (T.induced S).E, (T.induced S).src e ≠ Subtype.mk σ hσS := by
    intro e h
    exact hn0 e.1 (congrArg Subtype.val h)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact (SimpleGraph.connected_iff _).2 ⟨fun u w => (reachσ u).trans (reachσ w).symm, ⟨⟨σ, hσS⟩⟩⟩
  · have hbij : Function.Bijective (fun e : (T.induced S).E =>
        (⟨(T.induced S).src e, hPe e⟩ :
          {v : (T.induced S).V // v ≠ Subtype.mk σ hσS})) := by
      constructor
      · intro e e' h
        have h' : T.src e.1 = T.src e'.1 := congrArg (fun x => x.1.1) h
        exact Subtype.ext (huniq _ _ h')
      · rintro ⟨u, hu⟩
        obtain ⟨u0, hu0⟩ := u
        by_cases hex : ∃ e, T.src e = u0
        · obtain ⟨e, he⟩ := hex
          refine ⟨Subtype.mk e ⟨by rw [he]; exact hu0, hcl e (by rw [he]; exact hu0)⟩, ?_⟩
          exact Subtype.ext (Subtype.ext he)
        · exfalso
          apply hu
          have := sinkUniq u0 σ (fun e he => hex ⟨e, he⟩) hu0 hn0 hσS
          exact Subtype.ext this
    rw [Fintype.card_of_bijective hbij]
    convert basic_card_ne (T.induced S).V (Subtype.mk σ hσS)
  · refine ⟨Subtype.mk σ hσS, hPe, ?_⟩
    intro y hy
    obtain ⟨y0, hy0⟩ := y
    refine Subtype.ext (sinkUniq y0 σ ?_ hy0 hn0 hσS)
    intro e he
    exact hy (Subtype.mk e ⟨by rw [he]; exact hy0, hcl e (by rw [he]; exact hy0)⟩)
      (Subtype.ext he)

theorem p51d_comp_rooted (Q : RTree) (T : RTreeOver Q) (keep : T.T.Q.E → Prop)
    (c : (SimpleGraph.fromRel (T.T.Q.edgeSub keep).Adj).ConnectedComponent) :
    ((T.T.Q.edgeSub keep).induced fun v =>
      (SimpleGraph.fromRel (T.T.Q.edgeSub keep).Adj).connectedComponentMk v = c).IsRootedTree := by
  classical
  have huniq : ∀ e e' : (T.T.Q.edgeSub keep).E,
      (T.T.Q.edgeSub keep).src e = (T.T.Q.edgeSub keep).src e' → e = e' :=
    fun e e' h => Subtype.ext (RTree.src_injective T.T (e := e.1) (e' := e'.1) h)
  let nxt : (T.T.Q.edgeSub keep).V → (T.T.Q.edgeSub keep).V := fun v =>
    if h : ∃ e : (T.T.Q.edgeSub keep).E, (T.T.Q.edgeSub keep).src e = v
      then (T.T.Q.edgeSub keep).tgt h.choose else v
  have h1 : ∀ e, nxt ((T.T.Q.edgeSub keep).src e) = (T.T.Q.edgeSub keep).tgt e := by
    intro e
    have h : ∃ e', (T.T.Q.edgeSub keep).src e' = (T.T.Q.edgeSub keep).src e := ⟨e, rfl⟩
    exact (dif_pos h).trans (congrArg (T.T.Q.edgeSub keep).tgt (huniq _ _ h.choose_spec))
  have h2 : ∀ v, (∀ e, (T.T.Q.edgeSub keep).src e ≠ v) → nxt v = v := by
    intro v hv
    have h : ¬ ∃ e, (T.T.Q.edgeSub keep).src e = v := fun ⟨e, he⟩ => hv e he
    exact dif_neg h
  have h3 : ∀ m (v : (T.T.Q.edgeSub keep).V), T.T.Q.level v = m →
      ∃ n, ∀ e, (T.T.Q.edgeSub keep).src e ≠ nxt^[n] v := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro v hm
      by_cases hex : ∃ e : (T.T.Q.edgeSub keep).E, (T.T.Q.edgeSub keep).src e = v
      · obtain ⟨e, he⟩ := hex
        have hl : T.T.Q.level ((T.T.Q.edgeSub keep).tgt e) + 1 = T.T.Q.level v := by
          rw [← he]
          exact (alg_p51_hlev T (T.T.Q.tgt e.1) (T.T.Q.src e.1)
            ((p51d_mem_predV _ _ _).2 ⟨e.1, rfl, rfl⟩)).symm
        obtain ⟨n, hn⟩ := ih (T.T.Q.level ((T.T.Q.edgeSub keep).tgt e)) (by omega)
          ((T.T.Q.edgeSub keep).tgt e) rfl
        refine ⟨n + 1, ?_⟩
        have : nxt v = (T.T.Q.edgeSub keep).tgt e := by rw [← he]; exact h1 e
        rw [Function.iterate_succ_apply, this]
        exact hn
      · exact ⟨0, fun e he => hex ⟨e, he⟩⟩
  have hcl : ∀ e, (SimpleGraph.fromRel (T.T.Q.edgeSub keep).Adj).connectedComponentMk
      ((T.T.Q.edgeSub keep).src e) = c →
      (SimpleGraph.fromRel (T.T.Q.edgeSub keep).Adj).connectedComponentMk
      ((T.T.Q.edgeSub keep).tgt e) = c :=
    fun e he => (p51d_adj_comp (T.T.Q.edgeSub keep) e).trans he
  have hreach : ∀ v w, (SimpleGraph.fromRel (T.T.Q.edgeSub keep).Adj).connectedComponentMk v = c →
      (SimpleGraph.fromRel (T.T.Q.edgeSub keep).Adj).connectedComponentMk w = c →
      (SimpleGraph.fromRel (T.T.Q.edgeSub keep).Adj).Reachable v w :=
    fun v w hv hw => SimpleGraph.ConnectedComponent.eq.1 (hv.trans hw.symm)
  obtain ⟨v0, hv0⟩ := Quot.exists_rep c
  exact p51d_rooted nxt h1 h2 (fun v => h3 _ v rfl) huniq
    (fun v => (SimpleGraph.fromRel (T.T.Q.edgeSub keep).Adj).connectedComponentMk v = c)
    hcl hreach ⟨v0, hv0⟩

theorem p51d_endo_id (Q : RTree) (T : RTreeOver Q) (sel : T.T.Q.V → Finset T.T.Q.V)
    (h : IsAlg1Run true T.toQuivOver sel) (C : FinQuiver) (ι : C.V → T.T.Q.V)
    (hinj : Function.Injective ι) (hmem : ∀ e, ι (C.src e) ∈ sel (ι (C.tgt e)))
    (hcover : ∀ (y : C.V) (a : T.T.Q.V), a ∈ sel (ι y) →
      ∃ e : C.E, C.tgt e = y ∧ ι (C.src e) = a)
    (g : FinQuiver.Hom C C) (hf : ∀ v, T.f.v (ι (g.v v)) = T.f.v (ι v))
    (σ : C.V) (hσ : g.v σ = σ) (hs : ∀ v, v ≠ σ → ∃ e, C.src e = v) :
    ∀ v, g.v v = v := by
  classical
  have hmem' : ∀ e, ι (g.v (C.src e)) ∈ sel (ι (g.v (C.tgt e))) := by
    intro e
    have := hmem (g.e e)
    rwa [g.src_comm, g.tgt_comm] at this
  have hrange : ∀ u w, Relation.ReflTransGen (fun x y => x ∈ sel y) u w →
      (∃ y, ι y = w) → ∃ x, ι x = u := by
    intro u w huw
    induction huw with
    | refl => exact id
    | tail _ hbc ih =>
      rintro ⟨y, rfl⟩
      obtain ⟨e', -, he'⟩ := hcover y _ hbc
      exact ih ⟨_, he'⟩
  have key : ∀ n (v : C.V), T.T.Q.level (ι v) = n → g.v v = v := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro v hn
      by_cases hvσ : v = σ
      · rw [hvσ]; exact hσ
      · obtain ⟨e, he⟩ := hs v hvσ
        subst he
        have hl := alg_p51_hlev T (ι (C.tgt e)) (ι (C.src e)) ((h _).1 (hmem e))
        have hgw : g.v (C.tgt e) = C.tgt e := ih _ (by omega) (C.tgt e) rfl
        have hmem2 : ι (g.v (C.src e)) ∈ sel (ι (C.tgt e)) := by
          have := hmem' e
          rwa [hgw] at this
        by_contra hne
        obtain ⟨φ, hφ⟩ : ∃ φ : T.T.Q.V → T.T.Q.V, ∀ x, φ (ι x) = ι (g.v x) := by
          refine ⟨fun u => if hu : ∃ x, ι x = u then ι (g.v hu.choose) else u, fun x => ?_⟩
          have hex : ∃ x', ι x' = ι x := ⟨x, rfl⟩
          show (if hu : ∃ x', ι x' = ι x then ι (g.v hu.choose) else ι x) = _
          rw [dif_pos hex, hinj hex.choose_spec]
        have hf' : ∀ u, Relation.ReflTransGen (fun x y => x ∈ sel y) u (ι (C.src e)) →
            T.f.v (φ u) = T.f.v u := by
          intro u hu
          obtain ⟨x, rfl⟩ := hrange u _ hu ⟨_, rfl⟩
          rw [hφ]; exact hf x
        have hP' : ∀ u a, Relation.ReflTransGen (fun x y => x ∈ sel y) u (ι (C.src e)) →
            a ∈ sel u → Relation.ReflTransGen (fun x y => x ∈ sel y) a (ι (C.src e)) :=
          fun u a hu ha => Relation.ReflTransGen.head ha hu
        have hφ' : ∀ u a, Relation.ReflTransGen (fun x y => x ∈ sel y) u (ι (C.src e)) →
            a ∈ sel u → φ a ∈ sel (φ u) := by
          intro u a hu ha
          obtain ⟨y, rfl⟩ := hrange u _ hu ⟨_, rfl⟩
          obtain ⟨e', hy, hsrc⟩ := hcover y a ha
          subst hsrc
          subst hy
          rw [hφ, hφ]; exact hmem' e'
        have hb := alg_p51_bridge T sel h
          (fun u => Relation.ReflTransGen (fun x y => x ∈ sel y) u (ι (C.src e))) φ hf' hP' hφ'
          (ι (C.src e)) Relation.ReflTransGen.refl
        rw [hφ] at hb
        exact ((h (ι (C.tgt e))).2.1 _ (hmem e) _ hmem2 (fun h' => hne (hinj h').symm)).1 hb
  exact fun v => key _ v rfl

theorem p51d_indec_of_endo (Q : RTree) (Rt : RTree) (f0 : FinQuiver.Hom Rt.Q Q.Q)
    (hend : ∀ g : FinQuiver.Hom Rt.Q Rt.Q, g.v Rt.root = Rt.root → g.comp f0 = f0 →
      ∀ v, g.v v = v) : Indecomposable (lin k f0) := by
  classical
  have hle : ∀ v, Q.Q.Le (f0.v v) (f0.v Rt.root) := fun v => lin_le_map f0 (alg_le_root Rt v)
  let Tb : RTreeOver (Q.below (f0.v Rt.root)) :=
    ⟨Rt, ⟨fun v => ⟨f0.v v, hle v⟩,
      fun e => ⟨f0.e e, ⟨by rw [f0.src_comm]; exact hle _, by rw [f0.tgt_comm]; exact hle _⟩⟩,
      fun e => Subtype.ext (f0.src_comm e), fun e => Subtype.ext (f0.tgt_comm e)⟩,
      Subtype.ext rfl⟩
  have hred : Tb.IsReduced := by
    intro g
    have hv : ∀ v, g.g.v v = v := by
      refine hend g.g (RTreeOver.Hom.map_root g) ?_
      refine FinQuiver.Hom.ext (funext fun v => ?_) (funext fun e => ?_)
      · have := congrArg (fun q => q.v v) g.comm
        exact congrArg Subtype.val this
      · have := congrArg (fun q => q.e e) g.comm
        exact congrArg Subtype.val this
    exact RTreeOver.Hom.ext (FinQuiver.Hom.ext (funext hv)
      (funext fun e => RTree.src_injective Rt ((g.g.src_comm e).trans (hv _))))
  have hcomp : Tb.f.comp (Q.belowι (f0.v Rt.root)) = f0 :=
    FinQuiver.Hom.ext (funext fun v => rfl) (funext fun e => rfl)
  exact main_red_indec k Q _ ⟨f0.v Rt.root, Tb, hred,
    ⟨(eqToIso (congrArg (lin k) hcomp)).symm ≪≫
      (main_pf_lin k Tb.f (Q.belowι (f0.v Rt.root))).some.symm⟩⟩

/-- Proposition 5.1 (p. 15), correctness, second part, corrected: line 9 also checks
`f_T(x) = f_T(y)`. Each connected component `C` of the output of a run of Algorithm 1 has `k_C`
indecomposable. Source proof: invariant (2) says that each component is reduced (Proposition 4.2),
then Theorem 4.6. -/
theorem prop5_1_indec (Q : RTree) (T : RTreeOver Q)
    (sel : T.toQuivOver.T.V → Finset T.toQuivOver.T.V) (h : IsAlg1Run true T.toQuivOver sel)
    (c : (alg1Output T.toQuivOver sel).graph.ConnectedComponent) :
    Indecomposable (lin k ((alg1Output T.toQuivOver sel).component c).f) := by
  classical
  obtain ⟨hTr, σ, hσ, huniq⟩ := p51d_comp_rooted Q T
    (fun e => T.T.Q.src e ∈ sel (T.T.Q.tgt e)) c
  let Rt : RTree := ⟨((alg1Output T.toQuivOver sel).component c).T, σ, hTr,
    fun v => ⟨fun hv => huniq v hv, by rintro rfl; exact hσ⟩⟩
  refine p51d_indec_of_endo k Q Rt ((alg1Output T.toQuivOver sel).component c).f ?_
  intro g hroot hcomm
  refine p51d_endo_id Q T sel h Rt.Q
    (fun v : {v : (alg1Output T.toQuivOver sel).T.V //
      (alg1Output T.toQuivOver sel).graph.connectedComponentMk v = c} => v.1)
    (fun a b hab => Subtype.ext hab) ?_ ?_ g ?_ Rt.root hroot ?_
  · intro e
    obtain ⟨⟨e0, hk⟩, -, -⟩ := e
    exact hk
  · intro y a ha
    obtain ⟨y, hy⟩ := y
    change a ∈ sel y at ha
    obtain ⟨e0, rfl, h2⟩ := (p51d_mem_predV T.T.Q _ _).1 ((h y).1 ha)
    have hk : T.T.Q.src e0 ∈ sel (T.T.Q.tgt e0) := by rw [h2]; exact ha
    have hc2 : (alg1Output T.toQuivOver sel).graph.connectedComponentMk (T.T.Q.tgt e0) = c := by
      rw [h2]; exact hy
    have hc1 : (alg1Output T.toQuivOver sel).graph.connectedComponentMk (T.T.Q.src e0) = c :=
      (p51d_adj_comp (alg1Output T.toQuivOver sel).T ⟨e0, hk⟩).symm.trans hc2
    exact ⟨⟨⟨e0, hk⟩, hc1, hc2⟩, Subtype.ext h2, rfl⟩
  · intro v
    have := congrArg (fun q => q.v v) hcomm
    exact this
  · intro v hv
    by_contra hne
    exact hv ((Rt.root_spec v).1 fun e he => hne ⟨e, he⟩)

end P2411_19319
