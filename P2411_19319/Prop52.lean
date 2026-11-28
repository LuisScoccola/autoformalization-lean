import P2411_19319.Prop51

/-!
# 2411.19319, Section 5: Proposition 5.2 and Theorem D

Source: arXiv:2411.19319v2, pages 4 and 18.
-/

open CategoryTheory Limits

noncomputable section

namespace P2411_19319

variable (k : Type) [Field k]

theorem alg52_mem_predV (P : FinQuiver) (p x : P.V) :
    p ∈ P.predV x ↔ ∃ e, P.src e = p ∧ P.tgt e = x := by
  classical
  unfold FinQuiver.predV
  simp

theorem alg52_adj_comp (T : FinQuiver) (e : T.E) :
    (SimpleGraph.fromRel T.Adj).connectedComponentMk (T.tgt e) =
      (SimpleGraph.fromRel T.Adj).connectedComponentMk (T.src e) := by
  by_cases h : T.src e = T.tgt e
  · rw [h]
  · refine SimpleGraph.ConnectedComponent.eq.2 (SimpleGraph.Adj.reachable ?_)
    rw [SimpleGraph.fromRel_adj]
    exact ⟨fun h' => h h'.symm, Or.inr ⟨e, rfl, rfl⟩⟩

theorem alg52_forest_root {Q : RTree} {T : QuivOver Q.Q} (hT : T.IsForest) (x : T.T.V)
    (h : Q.Q.level (T.f.v x) = 0) : T.T.IsSink x := by
  have hr : T.f.v x = Q.root := by
    have := (QFiltration.alg_level_spec Q (T.f.v x)).1
    rw [h] at this
    exact this
  exact (hT x).1 hr

theorem alg52_next {Q : RTree} {T : QuivOver Q.Q} (hT : T.IsForest) (x : T.T.V)
    (h : T.f.v x ≠ Q.root) :
    ¬ T.T.IsSink x ∧ T.f.v (T.T.next x) = Q.Q.next (T.f.v x) := by
  classical
  obtain ⟨e, he, hu⟩ := (hT x).2 h
  have hex : ∃ e, T.T.src e = x := ⟨e, he⟩
  have hn : T.T.next x = T.T.tgt e := by
    unfold FinQuiver.next
    rw [dif_pos hex]
    exact congrArg T.T.tgt (hu _ hex.choose_spec)
  refine ⟨fun hs => hs e he, ?_⟩
  rw [hn]
  have h1 := T.f.tgt_comm e
  have h2 := T.f.src_comm e
  have h3 := QFiltration.alg_next_eq Q (e := T.f.e e)
  rw [h2, he, h1] at h3
  exact h3.symm

theorem alg52_level {Q : RTree} {T : QuivOver Q.Q} (hT : T.IsForest) (x : T.T.V) :
    T.T.level x = Q.Q.level (T.f.v x) := by
  refine alg_level_of_rank T.T (fun x => Q.Q.level (T.f.v x)) ?_ ?_ x
  · intro y hy
    exact alg52_forest_root hT y hy
  · intro y hy
    have hy' : Q.Q.level (T.f.v y) ≠ 0 := hy
    have hne : T.f.v y ≠ Q.root := by
      intro h
      apply hy'
      rw [h]
      exact QFiltration.alg_level_root Q
    obtain ⟨h1, h2⟩ := alg52_next hT y hne
    refine ⟨h1, ?_⟩
    show Q.Q.level (T.f.v (T.T.next y)) + 1 = Q.Q.level (T.f.v y)
    rw [h2, QFiltration.alg_level_next]
    omega

theorem alg52_graded {Q : RTree} {T : QuivOver Q.Q} (hT : T.IsForest) {p x : T.T.V}
    (h : p ∈ T.T.predV x) : T.T.level p = T.T.level x + 1 := by
  obtain ⟨e, he1, he2⟩ := (alg52_mem_predV _ _ _).1 h
  rw [alg52_level hT, alg52_level hT]
  have hne : T.f.v p ≠ Q.root := by
    intro hr
    exact (hT p).1 hr e he1
  have h1 := T.f.tgt_comm e
  have h2 := T.f.src_comm e
  have h3 := QFiltration.alg_next_eq Q (e := T.f.e e)
  rw [h2, he1, h1, he2] at h3
  have h4 := QFiltration.alg_level_next Q (T.f.v p)
  rw [h3] at h4
  have hl : Q.Q.level (T.f.v p) ≠ 0 := by
    intro h0
    apply hne
    have := (QFiltration.alg_level_spec Q (T.f.v p)).1
    rw [h0] at this
    exact this
  omega

theorem alg52_stab {Q : RTree} {T : QuivOver Q.Q} (hT : T.IsForest) (fix : Bool) (N : ℕ)
    (hN : ∀ x, T.T.level x < N) :
    ∀ (n m : ℕ) (x y : T.T.V), N ≤ T.T.level x + n → N ≤ T.T.level x + m →
      (alg1RelAux fix T n x y ↔ alg1RelAux fix T m x y) := by
  intro n
  induction n with
  | zero =>
    intro m x y hn
    have := hN x
    omega
  | succ n ih =>
    intro m x y hn hm
    cases m with
    | zero =>
      have := hN x
      omega
    | succ m =>
      simp only [alg1RelAux]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, h2, fun p hp => ?_⟩
        obtain ⟨q, hq, hpq⟩ := h3 p hp
        have hg := alg52_graded hT hp
        exact ⟨q, hq, (ih m p q (by omega) (by omega)).1 hpq⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, h2, fun p hp => ?_⟩
        obtain ⟨q, hq, hpq⟩ := h3 p hp
        have hg := alg52_graded hT hp
        exact ⟨q, hq, (ih m p q (by omega) (by omega)).2 hpq⟩

theorem alg52_mem_predV_comp {Q : FinQuiver} (T : QuivOver Q) (c : T.graph.ConnectedComponent)
    (p x : (T.component c).T.V) :
    p ∈ (T.component c).T.predV x ↔
      (p : {v // T.graph.connectedComponentMk v = c}).1 ∈
        T.T.predV (x : {v // T.graph.connectedComponentMk v = c}).1 := by
  refine (alg52_mem_predV _ _ _).trans (Iff.trans ?_ (alg52_mem_predV _ _ _).symm)
  constructor
  · rintro ⟨e, he1, he2⟩
    exact ⟨e.1, congrArg Subtype.val he1, congrArg Subtype.val he2⟩
  · rintro ⟨e, he1, he2⟩
    exact ⟨⟨e, by rw [he1]; exact p.2, by rw [he2]; exact x.2⟩, Subtype.ext he1, Subtype.ext he2⟩

theorem alg52_pred_comp {Q : FinQuiver} (T : QuivOver Q) {c : T.graph.ConnectedComponent}
    (x : {v // T.graph.connectedComponentMk v = c}) {p : T.T.V} (hp : p ∈ T.T.predV x.1) :
    T.graph.connectedComponentMk p = c := by
  obtain ⟨e, he1, he2⟩ := (alg52_mem_predV _ _ _).1 hp
  have := alg52_adj_comp T.T e
  rw [he1, he2] at this
  rw [← this]
  exact x.2

theorem alg52_aux_comp {Q : FinQuiver} (T : QuivOver Q) (c : T.graph.ConnectedComponent)
    (fix : Bool)
    (hl : ∀ x : {v // T.graph.connectedComponentMk v = c},
      (T.component c).T.level x = T.T.level x.1) :
    ∀ (n : ℕ) (x y : {v // T.graph.connectedComponentMk v = c}),
      alg1RelAux fix (T.component c) n x y ↔ alg1RelAux fix T n x.1 y.1 := by
  intro n
  induction n with
  | zero => intro x y; exact Iff.rfl
  | succ n ih =>
    intro x y
    simp only [alg1RelAux]
    rw [hl x, hl y]
    refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
    constructor
    · intro h p hp
      let p' : {v // T.graph.connectedComponentMk v = c} := ⟨p, alg52_pred_comp T x hp⟩
      obtain ⟨q, hq, hpq⟩ := h p' ((alg52_mem_predV_comp T c p' x).2 hp)
      exact ⟨q.1, (alg52_mem_predV_comp T c q y).1 hq, (ih p' q).1 hpq⟩
    · intro h p hp
      obtain ⟨q, hq, hpq⟩ := h p.1 ((alg52_mem_predV_comp T c p x).1 hp)
      let q' : {v // T.graph.connectedComponentMk v = c} := ⟨q, alg52_pred_comp T y hq⟩
      exact ⟨q', (alg52_mem_predV_comp T c q' y).2 hq, (ih p q').2 hpq⟩

theorem alg52_rt_forest {Q : RTree} (T : RTreeOver Q) : T.toQuivOver.IsForest := by
  intro v
  have hroot : ∀ w, T.f.v w = Q.root → ∀ e, T.T.Q.src e ≠ w := by
    intro w hw e he
    have h1 := T.f.src_comm e
    rw [he, hw] at h1
    exact (Q.root_spec Q.root).2 rfl (T.f.e e) h1
  refine ⟨fun h e => hroot v h e, fun h => ?_⟩
  have hv : v ≠ T.T.root := by
    intro hv'
    apply h
    rw [hv']
    exact T.root
  obtain ⟨e, he⟩ : ∃ e, T.T.Q.src e = v := by
    by_contra hc
    exact hv ((T.T.root_spec v).1 fun e he => hc ⟨e, he⟩)
  exact ⟨e, he, fun e' he' => RTree.src_injective T.T (he'.trans he.symm)⟩

theorem alg52_comp_exists {Q : RTree} {T : QuivOver Q.Q} (hT : T.IsForest)
    (c : T.graph.ConnectedComponent) : ∃ S : RTreeOver Q, S.toQuivOver = T.component c := by
  classical
  obtain ⟨hP, -⟩ := (QuivOver.isForest_iff T).1 hT c
  obtain ⟨σ, hσ, huniq⟩ := hP.2
  let Rt : RTree :=
    ⟨T.T.induced fun v => T.graph.connectedComponentMk v = c, σ,
      hP.1, fun v => ⟨fun h => huniq v h, by rintro rfl; exact hσ⟩⟩
  have hroot : T.f.v σ.1 = Q.root := by
    by_contra hne
    obtain ⟨e, he, -⟩ := (hT σ.1).2 hne
    have hc : T.graph.connectedComponentMk (T.T.tgt e) = c := by
      have := alg52_adj_comp T.T e
      rw [he] at this
      exact this.trans σ.2
    exact hσ ⟨e, by rw [he]; exact σ.2, hc⟩ (Subtype.ext he)
  exact ⟨⟨Rt, ⟨fun v => T.f.v v.1, fun e => T.f.e e.1, fun e => T.f.src_comm e.1,
    fun e => T.f.tgt_comm e.1⟩, hroot⟩, rfl⟩

theorem alg52_comp_rel {Q : RTree} {T : QuivOver Q.Q} (hT : T.IsForest)
    (c : T.graph.ConnectedComponent) (hC : (T.component c).IsForest) (fix : Bool)
    (x y : {v // T.graph.connectedComponentMk v = c}) :
    alg1Rel fix (T.component c) x y ↔ alg1Rel fix T x.1 y.1 := by
  have hl : ∀ x : {v // T.graph.connectedComponentMk v = c},
      (T.component c).T.level x = T.T.level x.1 := by
    intro x
    have h1 : (T.component c).T.level x = Q.Q.level ((T.component c).f.v x) :=
      alg52_level hC x
    have h2 : T.T.level x.1 = Q.Q.level (T.f.v x.1) := alg52_level hT x.1
    exact h1.trans ((rfl : Q.Q.level ((T.component c).f.v x) = Q.Q.level (T.f.v x.1)).trans h2.symm)
  have hcard : Fintype.card (T.component c).T.V ≤ Fintype.card T.T.V :=
    Fintype.card_le_of_injective (fun x => (x : {v // T.graph.connectedComponentMk v = c}).1)
      (fun x y h => Subtype.ext h)
  unfold alg1Rel
  refine (alg52_stab hC fix (Fintype.card (T.component c).T.V)
    (fun x => alg_level_lt (T.component c).T x) _ _ x y (by omega) (by omega)).trans
    (alg52_aux_comp T c fix hl _ x y)

theorem alg52_comp_run {Q : RTree} {T : QuivOver Q.Q} (hT : T.IsForest)
    (c : T.graph.ConnectedComponent) (hC : (T.component c).IsForest) (fix : Bool)
    (sel : T.T.V → Finset T.T.V) (h : IsAlg1Run fix T sel) :
    ∃ sel' : (T.component c).T.V → Finset (T.component c).T.V,
      IsAlg1Run fix (T.component c) sel' ∧
      ∀ (x y : {v // T.graph.connectedComponentMk v = c}), y ∈ sel' x ↔ y.1 ∈ sel x.1 := by
  classical
  refine ⟨fun x => Finset.subtype (fun v => T.graph.connectedComponentMk v = c) (sel x.1), ?_, ?_⟩
  · intro (x : {v // T.graph.connectedComponentMk v = c})
    obtain ⟨h1, h2, h3⟩ := h x.1
    refine ⟨?_, ?_, ?_⟩
    · intro (a : {v // T.graph.connectedComponentMk v = c}) ha
      exact (alg52_mem_predV_comp T c a x).2 (h1 (Finset.mem_subtype.1 ha))
    · intro (a : {v // T.graph.connectedComponentMk v = c}) ha
        (b : {v // T.graph.connectedComponentMk v = c}) hb hab
      have := h2 a.1 (Finset.mem_subtype.1 ha) b.1 (Finset.mem_subtype.1 hb)
        (fun h' => hab (Subtype.ext h'))
      exact ⟨fun hr => this.1 ((alg52_comp_rel hT c hC fix a b).1 hr),
        fun hr => this.2 ((alg52_comp_rel hT c hC fix b a).1 hr)⟩
    · intro (p : {v // T.graph.connectedComponentMk v = c}) hp
      obtain ⟨a, ha, hpa⟩ := h3 p.1 ((alg52_mem_predV_comp T c p x).1 hp)
      have hac : T.graph.connectedComponentMk a = c := alg52_pred_comp T x (h1 ha)
      exact ⟨⟨a, hac⟩, Finset.mem_subtype.2 ha, (alg52_comp_rel hT c hC fix p ⟨a, hac⟩).2 hpa⟩
  · intro x y
    exact Finset.mem_subtype

theorem alg52_comp_correct {Q : RTree} {C : QuivOver Q.Q}
    (hC : ∃ S : RTreeOver Q, S.toQuivOver = C) (sel : C.T.V → Finset C.T.V)
    (h : IsAlg1Run true C sel) :
    Nonempty (lin k (alg1Output C sel).f ≅ lin k C.f) ∧
      ∀ c, Indecomposable (lin k ((alg1Output C sel).component c).f) := by
  obtain ⟨S, rfl⟩ := hC
  have := prop5_1 k
  unfold Alg1Correct at this
  exact this Q S sel h

theorem alg52_bp_basis {Q : FinQuiver} {J : Type} [Fintype J] [DecidableEq J]
    (M : J → QRep k Q) (κ : Q.V → J → Type) [∀ y j, Fintype (κ y j)]
    [∀ y j, DecidableEq (κ y j)] (b : ∀ y j, Module.Basis (κ y j) k ((M j).at y)) :
    ∃ C : ∀ y, Module.Basis (Σ j, κ y j) k ((⨁ M : QRep k Q).at y),
      (∀ (α : Q.E) (j : J) (a : κ (Q.src α) j) (a' : κ (Q.tgt α) j),
        (C (Q.tgt α)).repr (ConcreteCategory.hom ((⨁ M : QRep k Q).map (Q.edge α))
          ((C (Q.src α)) ⟨j, a⟩)) ⟨j, a'⟩ =
        (b (Q.tgt α) j).repr (ConcreteCategory.hom ((M j).map (Q.edge α))
          ((b (Q.src α) j) a)) a') ∧
      (∀ (α : Q.E) (j j' : J) (a : κ (Q.src α) j) (a' : κ (Q.tgt α) j'), j ≠ j' →
        (C (Q.tgt α)).repr (ConcreteCategory.hom ((⨁ M : QRep k Q).map (Q.edge α))
          ((C (Q.src α)) ⟨j, a⟩)) ⟨j', a'⟩ = 0) := by
  classical
  have hB : ∀ y, ∃ B : Module.Basis (Σ j, κ y j) k (⨁ fun j => (M j).at y : ModuleCat.{0} k),
      (∀ x p, B.repr x p = (b y p.1).repr
        (ModuleCat.Hom.hom (biproduct.π (fun j => (M j).at y) p.1) x) p.2) ∧
      ∀ p, B p = ModuleCat.Hom.hom (biproduct.ι (fun j => (M j).at y) p.1) (b y p.1 p.2) :=
    fun y => lin_bp_basis2 (fun j => (M j).at y) (κ y) (b y)
  choose B hBr hBp using hB
  let iso : ∀ y : Q.V, (⨁ M : QRep k Q).at y ≅ (⨁ fun j => (M j).at y : ModuleCat.{0} k) :=
    fun y => ((evaluation (Paths Q.V) (ModuleCat.{0} k)).obj ((Paths.of Q.V).obj y)).mapBiproduct M
  have hπ : ∀ (y : Q.V) (j : J), (iso y).hom ≫ biproduct.π (fun j => (M j).at y) j =
      (biproduct.π M j).app ((Paths.of Q.V).obj y) := by
    intro y j
    erw [Functor.mapBiproduct_hom, biproduct.lift_π]
    rfl
  have hcomp : ∀ (y y' : Q.V) (f : (Paths.of Q.V).obj y ⟶ (Paths.of Q.V).obj y') (j : J),
      (iso y).inv ≫ (⨁ M : QRep k Q).map f ≫ (iso y').hom ≫
        biproduct.π (fun j => (M j).at y') j =
        biproduct.π (fun j => (M j).at y) j ≫ (M j).map f := by
    intro y y' f j
    rw [hπ y' j, (biproduct.π M j).naturality f, ← Category.assoc, ← hπ y j,
      Iso.inv_hom_id_assoc]
  have hrepr : ∀ (y : Q.V) x p, ((B y).map (iso y).symm.toLinearEquiv).repr x p =
      (B y).repr (ConcreteCategory.hom (iso y).hom x) p := by
    intro y x p
    rw [Module.Basis.map_repr]
    rfl
  have hval : ∀ (y : Q.V) p, ((B y).map (iso y).symm.toLinearEquiv) p =
      ConcreteCategory.hom (iso y).inv (B y p) := by
    intro y p
    rw [Module.Basis.map_apply]
    rfl
  have key : ∀ (y y' : Q.V) (f : (Paths.of Q.V).obj y ⟶ (Paths.of Q.V).obj y')
      (p : Σ j, κ y j) (q : Σ j, κ y' j),
      ((B y').map (iso y').symm.toLinearEquiv).repr
        (ConcreteCategory.hom ((⨁ M : QRep k Q).map f)
          (((B y).map (iso y).symm.toLinearEquiv) p)) q =
      (b y' q.1).repr (ConcreteCategory.hom ((M q.1).map f)
        (ModuleCat.Hom.hom (biproduct.π (fun j => (M j).at y) q.1) (B y p))) q.2 := by
    intro y y' f p q
    rw [hrepr, hval, hBr]
    exact congrArg (fun z => (b y' q.1).repr z q.2)
      (ConcreteCategory.congr_hom (hcomp y y' f q.1) (B y p))
  have hpi : ∀ (y : Q.V) (j : J) (x : (M j).at y),
      ModuleCat.Hom.hom (biproduct.π (fun j => (M j).at y) j)
        (ModuleCat.Hom.hom (biproduct.ι (fun j => (M j).at y) j) x) = x := by
    intro y j x
    exact ConcreteCategory.congr_hom (biproduct.ι_π_self (fun j => (M j).at y) j) x
  have hpi' : ∀ (y : Q.V) (j j' : J) (h : j ≠ j') (x : (M j).at y),
      ModuleCat.Hom.hom (biproduct.π (fun j => (M j).at y) j')
        (ModuleCat.Hom.hom (biproduct.ι (fun j => (M j).at y) j) x) = 0 := by
    intro y j j' h x
    exact ConcreteCategory.congr_hom (biproduct.ι_π_ne (fun j => (M j).at y) h) x
  refine ⟨fun y => (B y).map (iso y).symm.toLinearEquiv, ?_, ?_⟩
  · intro α j a a'
    rw [key]
    dsimp only
    rw [hBp]
    dsimp only
    rw [hpi]
  · intro α j j' a a' hj
    rw [key]
    dsimp only
    rw [hBp]
    dsimp only
    rw [hpi' _ _ _ hj]
    simp

theorem alg52_lin_equiv {Q : FinQuiver} {S T : QuivOver Q} (eV : S.T.V ≃ T.T.V)
    (eE : S.T.E ≃ T.T.E) (h1 : ∀ a, T.T.src (eE a) = eV (S.T.src a))
    (h2 : ∀ a, T.T.tgt (eE a) = eV (S.T.tgt a)) (h3 : ∀ a, T.f.v (eV a) = S.f.v a)
    (h4 : ∀ a, T.f.e (eE a) = S.f.e a) :
    Nonempty (lin k S.f ≅ lin k T.f) := by
  obtain ⟨B, hB⟩ := trans_lin_coeff k S.f
  obtain ⟨C, hC⟩ := trans_lin_coeff k T.f
  let eqv : ∀ y : Q.V, {s : S.T.V // S.f.v s = y} ≃ {t : T.T.V // T.f.v t = y} := fun y =>
    { toFun := fun s => ⟨eV s.1, (h3 s.1).trans s.2⟩
      invFun := fun t => ⟨eV.symm t.1, by rw [← h3, Equiv.apply_symm_apply]; exact t.2⟩
      left_inv := fun s => Subtype.ext (eV.symm_apply_apply s.1)
      right_inv := fun t => Subtype.ext (eV.apply_symm_apply t.1) }
  refine lin_iso_of_coeff _ _ _ _ B C eqv ?_
  intro α b b'
  rw [hB α b b', hC α (eqv _ b) (eqv _ b')]
  refine congrArg Nat.cast (Fintype.card_congr
    { toFun := fun β => ⟨eE β.1, (h1 β.1).trans (congrArg eV β.2.1),
        (h2 β.1).trans (congrArg eV β.2.2.1), (h4 β.1).trans β.2.2.2⟩
      invFun := fun β => ⟨eE.symm β.1,
        eV.injective (by rw [← h1, Equiv.apply_symm_apply]; exact β.2.1),
        eV.injective (by rw [← h2, Equiv.apply_symm_apply]; exact β.2.2.1),
        by rw [← h4, Equiv.apply_symm_apply]; exact β.2.2.2⟩
      left_inv := fun β => Subtype.ext (eE.symm_apply_apply β.1)
      right_inv := fun β => Subtype.ext (eE.apply_symm_apply β.1) })

theorem alg52_lin_part {Q : FinQuiver} (U : QuivOver Q) {J : Type} [Fintype J] [DecidableEq J]
    (φ : U.T.V → J) (hφ : ∀ e, φ (U.T.tgt e) = φ (U.T.src e)) :
    Nonempty (lin k U.f ≅ ⨁ fun j : J =>
      lin k ((⟨U.T.induced fun v => φ v = j, (U.T.inducedι _).comp U.f⟩ : QuivOver Q).f)) := by
  let P : J → QuivOver Q := fun j =>
    ⟨U.T.induced fun v => φ v = j, (U.T.inducedι _).comp U.f⟩
  show Nonempty (lin k U.f ≅ (⨁ fun j => lin k (P j).f : QRep k Q))
  choose b hb using fun j => trans_lin_coeff k (P j).f
  obtain ⟨B, hB⟩ := trans_lin_coeff k U.f
  obtain ⟨C, hC1, hC2⟩ := alg52_bp_basis k (fun j => lin k (P j).f)
    (fun y j => {t : (P j).T.V // (P j).f.v t = y}) (fun y j => b j y)
  let e : ∀ y : Q.V, {t : U.T.V // U.f.v t = y} ≃ Σ j, {t : (P j).T.V // (P j).f.v t = y} :=
    fun y =>
    { toFun := fun t => ⟨φ t.1, ⟨⟨t.1, rfl⟩, t.2⟩⟩
      invFun := fun p => ⟨(p.2.1 : {v // φ v = p.1}).1, p.2.2⟩
      left_inv := fun t => rfl
      right_inv := by
        rintro ⟨j, ⟨⟨t, h⟩, h2⟩⟩
        subst h
        rfl }
  refine lin_iso_of_coeff _ _ _ _ B C e ?_
  intro α b0 b'
  rw [hB α b0 b']
  have same : ∀ (j : J) (a : {t : (P j).T.V // (P j).f.v t = Q.src α})
      (a' : {t : (P j).T.V // (P j).f.v t = Q.tgt α}),
      (C (Q.tgt α)).repr (ConcreteCategory.hom ((⨁ fun j => lin k (P j).f : QRep k Q).map
        (Q.edge α)) ((C (Q.src α)) ⟨j, a⟩)) ⟨j, a'⟩ =
      ((Fintype.card {β : U.T.E // U.T.src β = (a.1 : {v // φ v = j}).1 ∧
        U.T.tgt β = (a'.1 : {v // φ v = j}).1 ∧ U.f.e β = α} : ℕ) : k) := by
    intro j a a'
    refine ((hC1 α j a a').trans (hb j α a a')).trans ?_
    refine congrArg Nat.cast (Fintype.card_congr
      { toFun := fun β => ⟨(β.1 : {e : U.T.E // φ (U.T.src e) = j ∧ φ (U.T.tgt e) = j}).1,
          congrArg Subtype.val β.2.1, congrArg Subtype.val β.2.2.1, β.2.2.2⟩
        invFun := fun β => ⟨(⟨β.1, by rw [β.2.1]; exact (a.1 : {v // φ v = j}).2,
            by rw [β.2.2.1]; exact (a'.1 : {v // φ v = j}).2⟩ :
              {e : U.T.E // φ (U.T.src e) = j ∧ φ (U.T.tgt e) = j}),
          Subtype.ext β.2.1, Subtype.ext β.2.2.1, β.2.2.2⟩
        left_inv := fun β => rfl
        right_inv := fun β => rfl })
  have main : ∀ (j j' : J) (a : {t : (P j).T.V // (P j).f.v t = Q.src α})
      (a' : {t : (P j').T.V // (P j').f.v t = Q.tgt α}),
      (C (Q.tgt α)).repr (ConcreteCategory.hom ((⨁ fun j => lin k (P j).f : QRep k Q).map
        (Q.edge α)) ((C (Q.src α)) ⟨j, a⟩)) ⟨j', a'⟩ =
      ((Fintype.card {β : U.T.E // U.T.src β = (a.1 : {v // φ v = j}).1 ∧
        U.T.tgt β = (a'.1 : {v // φ v = j'}).1 ∧ U.f.e β = α} : ℕ) : k) := by
    intro j j' a a'
    by_cases hj : j = j'
    · subst hj
      exact same _ a a'
    · rw [hC2 α j j' a a' hj]
      have : IsEmpty {β : U.T.E // U.T.src β = (a.1 : {v // φ v = j}).1 ∧
          U.T.tgt β = (a'.1 : {v // φ v = j'}).1 ∧ U.f.e β = α} := by
        refine ⟨fun β => hj ?_⟩
        have h := hφ β.1
        rw [β.2.2.1, β.2.1] at h
        exact (a.1 : {v // φ v = j}).2.symm.trans (h.symm.trans (a'.1 : {v // φ v = j'}).2)
      rw [Fintype.card_eq_zero_iff.2 this]
      simp
  exact (main (φ b0.1) (φ b'.1) ⟨⟨b0.1, rfl⟩, b0.2⟩ ⟨⟨b'.1, rfl⟩, b'.2⟩).symm

theorem alg52_indec_iso {Q : FinQuiver} {X Y : QRep k Q} (e : X ≅ Y) (h : Indecomposable Y) :
    Indecomposable X := by
  obtain ⟨h1, h2⟩ := h
  refine And.intro (fun hz => h1 (hz.of_iso e.symm)) (fun Y' Z a => h2 Y' Z (e.symm ≪≫ a))

theorem alg52_out_adj {Q : FinQuiver} (T : QuivOver Q) (c : T.graph.ConnectedComponent)
    (sel : T.T.V → Finset T.T.V) (sel' : (T.component c).T.V → Finset (T.component c).T.V)
    (hs : ∀ x y : {v // T.graph.connectedComponentMk v = c}, y ∈ sel' x ↔ y.1 ∈ sel x.1)
    (a b : {v // T.graph.connectedComponentMk v = c}) :
    (alg1Output (T.component c) sel').graph.Adj a b ↔ (alg1Output T sel).graph.Adj a.1 b.1 := by
  have key : ∀ a b : {v // T.graph.connectedComponentMk v = c},
      (alg1Output (T.component c) sel').T.Adj a b ↔ (alg1Output T sel).T.Adj a.1 b.1 := by
    intro a b
    constructor
    · rintro ⟨⟨⟨e, hc⟩, hm⟩, h1, h2⟩
      exact ⟨⟨e, (hs _ _).1 hm⟩, congrArg Subtype.val h1, congrArg Subtype.val h2⟩
    · rintro ⟨⟨e, hm⟩, h1, h2⟩
      have hc1 : T.graph.connectedComponentMk (T.T.src e) = c := by
        rw [show T.T.src e = a.1 from h1]
        exact a.2
      have hc2 : T.graph.connectedComponentMk (T.T.tgt e) = c := by
        rw [show T.T.tgt e = b.1 from h2]
        exact b.2
      exact ⟨⟨⟨e, hc1, hc2⟩, (hs ⟨_, hc2⟩ ⟨_, hc1⟩).2 hm⟩, Subtype.ext h1, Subtype.ext h2⟩
  simp only [QuivOver.graph, SimpleGraph.fromRel_adj]
  exact and_congr ⟨fun h h' => h (Subtype.ext h'), fun h h' => h (congrArg Subtype.val h')⟩
    (or_congr (key a b) (key b a))

theorem alg52_out_cl {Q : FinQuiver} (T : QuivOver Q) (sel : T.T.V → Finset T.T.V)
    (c : T.graph.ConnectedComponent) (u w : T.T.V) (h : (alg1Output T sel).graph.Adj u w)
    (hu : T.graph.connectedComponentMk u = c) : T.graph.connectedComponentMk w = c := by
  have h' : T.graph.Adj u w := by
    simp only [QuivOver.graph, SimpleGraph.fromRel_adj] at h ⊢
    obtain ⟨hne, hr⟩ := h
    refine ⟨hne, ?_⟩
    rcases hr with ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩
    · exact Or.inl ⟨e.1, h1, h2⟩
    · exact Or.inr ⟨e.1, h1, h2⟩
  rw [← hu]
  exact (SimpleGraph.ConnectedComponent.eq.2 (SimpleGraph.Adj.reachable h')).symm

theorem alg52_reach {A : Type} {S : A → Prop} (GA : SimpleGraph A) (GB : SimpleGraph {a // S a})
    (hAB : ∀ a b : {a // S a}, GB.Adj a b ↔ GA.Adj a.1 b.1)
    (hcl : ∀ u w, GA.Adj u w → S u → S w) :
    (∀ v w, GA.Reachable v w → S v → S w) ∧
    ∀ (v w : A) (hv : S v) (hw : S w), GA.Reachable v w ↔ GB.Reachable ⟨v, hv⟩ ⟨w, hw⟩ := by
  have h1 : ∀ v w, Relation.ReflTransGen GA.Adj v w → ∀ hv : S v,
      ∃ hw : S w, GB.Reachable ⟨v, hv⟩ ⟨w, hw⟩ := by
    intro v w h
    induction h with
    | refl => intro hv; exact ⟨hv, SimpleGraph.Reachable.refl _⟩
    | tail hab hbc ih =>
      intro hv
      obtain ⟨hb, hr⟩ := ih hv
      exact ⟨hcl _ _ hbc hb, hr.trans (SimpleGraph.Adj.reachable ((hAB _ _).2 hbc))⟩
  refine ⟨fun v w h hv =>
    (h1 v w ((SimpleGraph.reachable_iff_reflTransGen v w).1 h) hv).1, ?_⟩
  intro v w hv hw
  constructor
  · intro h
    obtain ⟨_, hr⟩ := h1 v w ((SimpleGraph.reachable_iff_reflTransGen v w).1 h) hv
    exact hr
  · intro h
    exact SimpleGraph.Reachable.map
      (⟨fun a => a.1, fun {a b} hab => (hAB a b).1 hab⟩ : GB →g GA) h

theorem alg52_part_lin {Q : FinQuiver} (T : QuivOver Q) (c : T.graph.ConnectedComponent)
    (sel : T.T.V → Finset T.T.V) (sel' : (T.component c).T.V → Finset (T.component c).T.V)
    (hs : ∀ x y : {v // T.graph.connectedComponentMk v = c}, y ∈ sel' x ↔ y.1 ∈ sel x.1) :
    Nonempty (lin k (⟨(alg1Output T sel).T.induced fun v => T.graph.connectedComponentMk v = c,
      ((alg1Output T sel).T.inducedι _).comp (alg1Output T sel).f⟩ : QuivOver Q).f ≅
      lin k (alg1Output (T.component c) sel').f) := by
  refine alg52_lin_equiv k (Equiv.refl _)
    { toFun := fun e => ⟨⟨e.1.1, e.2⟩, (hs _ _).2 e.1.2⟩
      invFun := fun e => ⟨⟨e.1.1, (hs _ _).1 e.2⟩, e.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } ?_ ?_ ?_ ?_ <;> intro a <;> rfl

theorem alg52_comp_iso {Q : FinQuiver} (T : QuivOver Q) (c : T.graph.ConnectedComponent)
    (sel : T.T.V → Finset T.T.V) (sel' : (T.component c).T.V → Finset (T.component c).T.V)
    (hs : ∀ x y : {v // T.graph.connectedComponentMk v = c}, y ∈ sel' x ↔ y.1 ∈ sel x.1)
    (v0 : T.T.V) (hv0 : T.graph.connectedComponentMk v0 = c) :
    Nonempty (lin k ((alg1Output T sel).component
        ((alg1Output T sel).graph.connectedComponentMk v0)).f ≅
      lin k ((alg1Output (T.component c) sel').component
        ((alg1Output (T.component c) sel').graph.connectedComponentMk ⟨v0, hv0⟩)).f) := by
  obtain ⟨hcl, hreach⟩ := alg52_reach
    (S := fun v : (alg1Output T sel).T.V => T.graph.connectedComponentMk v = c)
    (alg1Output T sel).graph (alg1Output (T.component c) sel').graph
    (alg52_out_adj T c sel sel' hs) (fun u w h hu => alg52_out_cl T sel c u w h hu)
  have hfw1 : ∀ v : T.T.V, (alg1Output T sel).graph.connectedComponentMk v =
      (alg1Output T sel).graph.connectedComponentMk v0 → T.graph.connectedComponentMk v = c := by
    intro v h
    exact hcl v0 v (SimpleGraph.ConnectedComponent.eq.1 h).symm hv0
  have hfw2 : ∀ (v : T.T.V) (h : (alg1Output T sel).graph.connectedComponentMk v =
      (alg1Output T sel).graph.connectedComponentMk v0),
      (alg1Output (T.component c) sel').graph.connectedComponentMk ⟨v, hfw1 v h⟩ =
      (alg1Output (T.component c) sel').graph.connectedComponentMk ⟨v0, hv0⟩ := by
    intro v h
    exact SimpleGraph.ConnectedComponent.eq.2
      ((hreach v0 v hv0 (hfw1 v h)).1 (SimpleGraph.ConnectedComponent.eq.1 h).symm).symm
  have hbw : ∀ w : {v // T.graph.connectedComponentMk v = c},
      (alg1Output (T.component c) sel').graph.connectedComponentMk w =
        (alg1Output (T.component c) sel').graph.connectedComponentMk ⟨v0, hv0⟩ →
      (alg1Output T sel).graph.connectedComponentMk w.1 =
        (alg1Output T sel).graph.connectedComponentMk v0 := by
    intro w h
    exact SimpleGraph.ConnectedComponent.eq.2
      ((hreach w.1 v0 w.2 hv0).2 (SimpleGraph.ConnectedComponent.eq.1 h))
  refine alg52_lin_equiv k ?_ ?_ ?_ ?_ ?_ ?_
  · exact
    { toFun := fun v => ⟨⟨v.1, hfw1 v.1 v.2⟩, hfw2 v.1 v.2⟩
      invFun := fun w => ⟨w.1.1, hbw w.1 w.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  · exact
    { toFun := fun e => ⟨⟨⟨e.1.1, hfw1 _ e.2.1, hfw1 _ e.2.2⟩,
        (hs ⟨_, hfw1 _ e.2.2⟩ ⟨_, hfw1 _ e.2.1⟩).2 e.1.2⟩, hfw2 _ e.2.1, hfw2 _ e.2.2⟩
      invFun := fun e => ⟨⟨e.1.1.1,
        (hs ⟨_, e.1.1.2.2⟩ ⟨_, e.1.1.2.1⟩).1 e.1.2⟩, hbw _ e.2.1, hbw _ e.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  all_goals intro a; rfl

theorem alg52_comp_data {Q : RTree} {T : QuivOver Q.Q} (hT : T.IsForest)
    (sel : T.T.V → Finset T.T.V) (h : IsAlg1Run true T sel) (c : T.graph.ConnectedComponent) :
    ∃ sel' : (T.component c).T.V → Finset (T.component c).T.V,
      (∀ x y : {v // T.graph.connectedComponentMk v = c}, y ∈ sel' x ↔ y.1 ∈ sel x.1) ∧
      Nonempty (lin k (alg1Output (T.component c) sel').f ≅ lin k (T.component c).f) ∧
      ∀ c2, Indecomposable (lin k ((alg1Output (T.component c) sel').component c2).f) := by
  obtain ⟨S, hS⟩ := alg52_comp_exists hT c
  have hC : (T.component c).IsForest := hS ▸ alg52_rt_forest S
  obtain ⟨sel', h1, h2⟩ := alg52_comp_run hT c hC true sel h
  exact ⟨sel', h2, alg52_comp_correct k ⟨S, hS⟩ sel' h1⟩

theorem alg52_main (Q : RTree) (T : QuivOver Q.Q) (hT : T.IsForest)
    (sel : T.T.V → Finset T.T.V) (h : IsAlg1Run true T sel) :
    Nonempty (lin k (alg1Output T sel).f ≅ lin k T.f) ∧
      ∀ c, Indecomposable (lin k ((alg1Output T sel).component c).f) := by
  classical
  choose selc hs hlin hind using fun c => alg52_comp_data k hT sel h c
  haveI : Finite T.graph.ConnectedComponent :=
    Finite.of_surjective T.graph.connectedComponentMk (fun c =>
      SimpleGraph.ConnectedComponent.ind
        (β := fun c => ∃ a, T.graph.connectedComponentMk a = c) (fun v => ⟨v, rfl⟩) c)
  haveI : Fintype T.graph.ConnectedComponent := Fintype.ofFinite _
  refine ⟨?_, ?_⟩
  · obtain ⟨e1⟩ := alg52_lin_part k (alg1Output T sel) (J := T.graph.ConnectedComponent)
      (fun v => T.graph.connectedComponentMk v) (fun e => alg52_adj_comp T.T e.1)
    obtain ⟨e4⟩ := alg52_lin_part k T (J := T.graph.ConnectedComponent)
      (fun v => T.graph.connectedComponentMk v) (fun e => alg52_adj_comp T.T e)
    exact ⟨e1 ≪≫ biproduct.mapIso (fun c => (alg52_part_lin k T c sel (selc c) (hs c)).some) ≪≫
      biproduct.mapIso (fun c => (hlin c).some) ≪≫ e4.symm⟩
  · intro c'
    refine SimpleGraph.ConnectedComponent.ind
      (β := fun c' => Indecomposable (lin k ((alg1Output T sel).component c').f))
      (fun v0 => ?_) c'
    exact alg52_indec_iso k
      (alg52_comp_iso k T (T.graph.connectedComponentMk v0) sel _ (hs _) v0 rfl).some (hind _ _)

/-- Proposition 5.2 (p. 18), correctness.

**Change.** Proves correctness for the version of Algorithm 2 that calls the corrected Algorithm 1 from Proposition 5.1. -/
theorem prop5_2 : Alg2Correct k true := by
  intro Q F sel h
  obtain ⟨hF, ⟨e⟩⟩ := QFiltration.alg3_correct k F
  obtain ⟨⟨e2⟩, hind⟩ := alg52_main k Q F.alg3Output hF sel h
  exact ⟨⟨e2 ≪≫ e⟩, hind⟩

/-- Theorem D (p. 4): (1) is Proposition 5.1 and (2) is Proposition 5.2. Stated with the
corrections of `prop5_1`, `prop5_2` and `prop5_2_cost`.
**Gap (error).** As stated in the source, (1) and (2) are false: see `prop5_1_counterexample`,
`prop5_2_counterexample` and `prop5_2_cost_counterexample`. -/
theorem theoremD : (Alg1Correct k true ∧ Alg1Quadratic) ∧ (Alg2Correct k true ∧ Alg2Bound) := by
  exact ⟨⟨prop5_1 k, prop5_1_cost⟩, ⟨prop5_2 k, prop5_2_cost⟩⟩

end P2411_19319
