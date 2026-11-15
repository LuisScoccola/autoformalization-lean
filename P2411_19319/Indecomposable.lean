import P2411_19319.Decomposition
import P2411_19319.KrullSchmidt
import P2411_19319.Transport

/-!
# 2411.19319, Section 4: reduced rooted tree quivers give indecomposables

Source: arXiv:2411.19319v2, pages 13–14 (Lemma 4.5, Theorem 4.6).
-/

open CategoryTheory Limits

noncomputable section

namespace P2411_19319

variable (k : Type) [Field k]

/-- Lemma 4.5 (p. 13). If `T` is not reduced, then `k_T ≅ k_{T′} ⊕ N` for a rooted tree quiver
`T′` over `Q` and a reduced rooted tree module `N`. Proof uses Lemma 2.12, Propositions 4.2 and
4.3, Lemma 4.4. -/
theorem lemma4_5 (Q : RTree) (T : RTreeOver Q) (hT : ¬ T.IsReduced) :
    ∃ (T' : RTreeOver Q) (N : QRep k Q.Q), IsReducedRootedTreeModule k Q N ∧
      Nonempty (lin k T.f ≅ lin k T'.f ⊞ N) := by
  sorry

private theorem dec_push_ne {T Q : FinQuiver} (f : FinQuiver.Hom T Q) (V : QRep k T) (y : T.V)
    (hV : ¬ IsZero (V.at y)) : ¬ IsZero ((pushforward f V).at (f.v y)) := by
  intro h
  have hz : IsZero (⨁ fun z : {z : T.V // f.v z = f.v y} => V.at z.1) := h
  have : Mono (biproduct.ι (fun z : {z : T.V // f.v z = f.v y} => V.at z.1) ⟨y, rfl⟩) :=
    inferInstance
  exact hV (hz.of_mono (biproduct.ι (fun z : {z : T.V // f.v z = f.v y} => V.at z.1) ⟨y, rfl⟩))

private theorem dec_lin_ne {T Q : FinQuiver} (f : FinQuiver.Hom T Q) (y : T.V) :
    ¬ IsZero ((lin k f).at (f.v y)) := by
  refine dec_push_ne k f (QRep.const k T) y ?_
  intro h
  have h1 : Subsingleton k := (ModuleCat.isZero_iff_subsingleton).1 h
  exact not_subsingleton k h1

private theorem dec_zero_at {Q : FinQuiver} {X : QRep k Q} (hX : IsZero X) (x : Q.V) :
    IsZero (X.at x) := by
  rw [IsZero.iff_id_eq_zero] at hX ⊢
  have := congrArg (fun f => f.app ((Paths.of Q.V).obj x)) hX
  simpa using this
theorem ind_sum_decomp {C : Type*} [Category C] [Preadditive C] [HasFiniteBiproducts C]
    {K : Type} [Fintype K] {B : K → C} {X Z : C} (u : X ⟶ ⨁ B) (v : ⨁ B ⟶ Z) :
    u ≫ v = ∑ k, (u ≫ biproduct.π B k) ≫ (biproduct.ι B k ≫ v) := by
  have h1 : u = biproduct.lift (fun k => u ≫ biproduct.π B k) := by
    apply biproduct.hom_ext
    intro k
    simp
  have h2 : v = biproduct.desc (fun k => biproduct.ι B k ≫ v) := by
    apply biproduct.hom_ext'
    intro k
    simp
  calc u ≫ v = biproduct.lift (fun k => u ≫ biproduct.π B k) ≫
        biproduct.desc (fun k => biproduct.ι B k ≫ v) := congr_arg₂ (· ≫ ·) h1 h2
    _ = _ := biproduct.lift_desc

theorem ind_mk_hom {s : Shape} (S T : OShape s)
    (ent : ∀ x : s.quiver.V, {y : S.quiver.V // S.hom.v y = x} →
      {y : T.quiver.V // T.hom.v y = x} → ℤ)
    (h : ∀ (e : s.quiver.E) (y : {y : S.quiver.V // S.hom.v y = s.quiver.src e})
      (y2 : {y : S.quiver.V // S.hom.v y = s.quiver.tgt e})
      (w' : {y : T.quiver.V // T.hom.v y = s.quiver.tgt e}), @decide (@Eq S.Vtx y2.1 (S.parent y.1)) (OShape.vtxDecEq S _ _) = true →
      ent (s.quiver.tgt e) y2 w' = ∑ w : {w : T.quiver.V // T.hom.v w = s.quiver.src e},
        @ite ℤ (@Eq T.Vtx (T.parent w.1) w'.1) (OShape.vtxDecEq T _ _)
          (ent (s.quiver.src e) y w) 0) :
    ∃ φ : lin k S.hom ⟶ lin k T.hom, ∀ x y y',
      biproduct.ι (fun z : {y : S.quiver.V // S.hom.v y = x} => (QRep.const k S.quiver).at z.1) y ≫
        φ.app ((Paths.of s.quiver.V).obj x) ≫
        biproduct.π (fun z : {y : T.quiver.V // T.hom.v y = x} => (QRep.const k T.quiver).at z.1) y'
        = ent x y y' • 𝟙 (ModuleCat.of k k) := by
  classical
  obtain ⟨M, hM⟩ : ∃ M : ∀ x : s.quiver.V, (lin k S.hom).at x ⟶ (lin k T.hom).at x,
      ∀ x y y', biproduct.ι (fun z : {y : S.quiver.V // S.hom.v y = x} =>
        (QRep.const k S.quiver).at z.1) y ≫ M x ≫
        biproduct.π (fun z : {y : T.quiver.V // T.hom.v y = x} =>
          (QRep.const k T.quiver).at z.1) y' = ent x y y' • 𝟙 (ModuleCat.of k k) := by
    refine ⟨fun x => biproduct.matrix
      (fun (y : {y : S.quiver.V // S.hom.v y = x}) (y' : {y : T.quiver.V // T.hom.v y = x}) =>
        (ent x y y' • 𝟙 (ModuleCat.of k k) :
          (QRep.const k S.quiver).at y.1 ⟶ (QRep.const k T.quiver).at y'.1)), fun x y y' => ?_⟩
    erw [← Category.assoc, biproduct.ι_matrix, biproduct.lift_π]
  refine ⟨QRep.homMk M ?_, fun x y y' => hM x y y'⟩
  intro e
  have hnat : ∀ (y : {y : S.quiver.V // S.hom.v y = s.quiver.src e})
      (w' : {y : T.quiver.V // T.hom.v y = s.quiver.tgt e}),
      biproduct.ι (fun z : {y : S.quiver.V // S.hom.v y = s.quiver.src e} =>
        (QRep.const k S.quiver).at z.1) y ≫ (lin k S.hom).map (s.quiver.edge e) ≫
        M (s.quiver.tgt e) ≫ biproduct.π (fun z : {y : T.quiver.V // T.hom.v y = s.quiver.tgt e} =>
          (QRep.const k T.quiver).at z.1) w' =
      biproduct.ι (fun z : {y : S.quiver.V // S.hom.v y = s.quiver.src e} =>
        (QRep.const k S.quiver).at z.1) y ≫ M (s.quiver.src e) ≫
        (lin k T.hom).map (s.quiver.edge e) ≫
        biproduct.π (fun z : {y : T.quiver.V // T.hom.v y = s.quiver.tgt e} =>
          (QRep.const k T.quiver).at z.1) w' := by
    intro y w'
    have hpar : S.hom.v (S.parent y.1) = s.quiver.tgt e :=
      (S.vmap_parent y.1).trans (congrArg s.parent y.2)
    have h1 := lin_iota_map (k := k) S e y ⟨S.parent y.1, hpar⟩ rfl
    have hR : ∀ w : {w : T.quiver.V // T.hom.v w = s.quiver.src e},
        biproduct.ι (fun z : {y : T.quiver.V // T.hom.v y = s.quiver.src e} =>
          (QRep.const k T.quiver).at z.1) w ≫ (lin k T.hom).map (s.quiver.edge e) ≫
        biproduct.π (fun z : {y : T.quiver.V // T.hom.v y = s.quiver.tgt e} =>
          (QRep.const k T.quiver).at z.1) w' =
        @ite _ (@Eq T.Vtx (T.parent w.1) w'.1) (OShape.vtxDecEq T _ _)
          (𝟙 (ModuleCat.of k k)) 0 := by
      intro w
      have hpar' : T.hom.v (T.parent w.1) = s.quiver.tgt e :=
        (T.vmap_parent w.1).trans (congrArg s.parent w.2)
      have h2 := lin_iota_map (k := k) T e w ⟨T.parent w.1, hpar'⟩ rfl
      have h3 : biproduct.ι (fun z : {y : T.quiver.V // T.hom.v y = s.quiver.src e} =>
          (QRep.const k T.quiver).at z.1) w ≫ (lin k T.hom).map (s.quiver.edge e) ≫
          biproduct.π (fun z : {y : T.quiver.V // T.hom.v y = s.quiver.tgt e} =>
          (QRep.const k T.quiver).at z.1) w' =
          biproduct.ι (fun z : {y : T.quiver.V // T.hom.v y = s.quiver.tgt e} =>
          (QRep.const k T.quiver).at z.1) ⟨T.parent w.1, hpar'⟩ ≫
          biproduct.π (fun z : {y : T.quiver.V // T.hom.v y = s.quiver.tgt e} =>
          (QRep.const k T.quiver).at z.1) w' :=
        (Category.assoc _ _ _).symm.trans (congrArg (fun f => f ≫ biproduct.π (fun z : {y : T.quiver.V // T.hom.v y = s.quiver.tgt e} =>
          (QRep.const k T.quiver).at z.1) w') h2)
      rw [h3]
      by_cases hw : @Eq T.Vtx (T.parent w.1) w'.1
      · have : (⟨T.parent w.1, hpar'⟩ : {y : T.quiver.V // T.hom.v y = s.quiver.tgt e}) = w' :=
          Subtype.ext hw
        rw [this, biproduct.ι_π_self, if_pos hw]
        try rfl
      · have : (⟨T.parent w.1, hpar'⟩ : {y : T.quiver.V // T.hom.v y = s.quiver.tgt e}) ≠ w' :=
          fun h' => hw (congrArg Subtype.val h')
        rw [biproduct.ι_π_ne _ this, if_neg hw]
        try rfl
    have e2 := ind_sum_decomp
      (B := fun z : {y : T.quiver.V // T.hom.v y = s.quiver.src e} =>
        (QRep.const k T.quiver).at z.1)
      (biproduct.ι (fun z : {y : S.quiver.V // S.hom.v y = s.quiver.src e} =>
        (QRep.const k S.quiver).at z.1) y ≫ M (s.quiver.src e))
      ((lin k T.hom).map (s.quiver.edge e) ≫
        biproduct.π (fun z : {y : T.quiver.V // T.hom.v y = s.quiver.tgt e} =>
          (QRep.const k T.quiver).at z.1) w')
    have L : biproduct.ι (fun z : {y : S.quiver.V // S.hom.v y = s.quiver.src e} =>
        (QRep.const k S.quiver).at z.1) y ≫ (lin k S.hom).map (s.quiver.edge e) ≫
        M (s.quiver.tgt e) ≫ biproduct.π (fun z : {y : T.quiver.V // T.hom.v y = s.quiver.tgt e} =>
          (QRep.const k T.quiver).at z.1) w' =
        biproduct.ι (fun z : {y : S.quiver.V // S.hom.v y = s.quiver.tgt e} =>
        (QRep.const k S.quiver).at z.1) ⟨S.parent y.1, hpar⟩ ≫ M (s.quiver.tgt e) ≫
        biproduct.π (fun z : {y : T.quiver.V // T.hom.v y = s.quiver.tgt e} =>
          (QRep.const k T.quiver).at z.1) w' :=
      (Category.assoc _ _ _).symm.trans
        (congrArg (fun f => f ≫ (M (s.quiver.tgt e) ≫ biproduct.π (fun z : {y : T.quiver.V // T.hom.v y = s.quiver.tgt e} =>
          (QRep.const k T.quiver).at z.1) w')) h1)
    refine L.trans ((hM _ _ w').trans ?_)
    rw [h e y ⟨S.parent y.1, hpar⟩ w' (@decide_eq_true _ (OShape.vtxDecEq S _ _) rfl), Finset.sum_smul]
    refine Eq.trans ?_ (((Category.assoc _ _ _).symm).trans e2).symm
    refine Finset.sum_congr rfl fun w _ => ?_
    have h3 : (biproduct.ι (fun z : {y : S.quiver.V // S.hom.v y = s.quiver.src e} =>
        (QRep.const k S.quiver).at z.1) y ≫ M (s.quiver.src e)) ≫
        biproduct.π (fun z : {y : T.quiver.V // T.hom.v y = s.quiver.src e} =>
          (QRep.const k T.quiver).at z.1) w = ent (s.quiver.src e) y w • 𝟙 (ModuleCat.of k k) :=
      (Category.assoc _ _ _).trans (hM _ y w)
    erw [h3, hR w]
    by_cases hw : @Eq T.Vtx (T.parent w.1) w'.1
    · rw [if_pos hw, if_pos hw]
      exact (Category.comp_id _).symm
    · rw [if_neg hw, if_neg hw]
      erw [comp_zero, zero_smul]
      rfl
  apply biproduct.hom_ext'
  intro y
  apply biproduct.hom_ext
  intro w'
  have := hnat y w'
  erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc]
  exact this


theorem ind_cex_data :
    ∃ (s : Shape) (S T : OShape s)
      (ent : ∀ x : s.quiver.V, {y : S.quiver.V // S.hom.v y = x} →
        {y : T.quiver.V // T.hom.v y = x} → ℤ),
      S.realize.IsReduced ∧ T.realize.IsReduced ∧ ¬ S.Preceq T ∧ ¬ T.Preceq S ∧
      (∀ (e : s.quiver.E) (y : {y : S.quiver.V // S.hom.v y = s.quiver.src e})
        (y2 : {y : S.quiver.V // S.hom.v y = s.quiver.tgt e})
        (w' : {y : T.quiver.V // T.hom.v y = s.quiver.tgt e}), @decide (@Eq S.Vtx y2.1 (S.parent y.1)) (OShape.vtxDecEq S _ _) = true →
        ent (s.quiver.tgt e) y2 w' = ∑ w : {w : T.quiver.V // T.hom.v w = s.quiver.src e},
          @ite ℤ (@Eq T.Vtx (T.parent w.1) w'.1) (OShape.vtxDecEq T _ _)
            (ent (s.quiver.src e) y w) 0) ∧
      ∃ (x : s.quiver.V) (y : {y : S.quiver.V // S.hom.v y = x})
        (y' : {y : T.quiver.V // T.hom.v y = x}), ent x y y' = 1 := by
  have hSO : ((OShape.node (fun i : Fin 0 => 0) (fun i => i.elim0) : OShape Shape.star)).realize.IsReduced :=
    (prop4_2 _ _).2 ⟨fun i => i.elim0, fun i => i.elim0⟩
  have hSBR : ((OShape.node (fun _ : Fin 2 => 0) (fun _ l => l.elim0) : OShape (Shape.node 2 (fun _ => Shape.star)))).realize.IsReduced :=
    (prop4_2 _ _).2 ⟨fun i j => j.elim0, fun i j => j.elim0⟩
  refine ⟨(Shape.node 2 (fun _ => (Shape.node 2 (fun _ => Shape.star)))), (OShape.node (fun _ : Fin 2 => 1) (fun _ _ => (OShape.node (fun _ : Fin 2 => 0) (fun _ l => l.elim0) : OShape (Shape.node 2 (fun _ => Shape.star)))) : OShape (Shape.node 2 (fun _ => (Shape.node 2 (fun _ => Shape.star))))), (OShape.node (fun i : Fin 2 => if i.val = 0 then 2 else 0) (fun (i : Fin 2) (j : Fin ((fun i : Fin 2 => if i.val = 0 then 2 else 0) i)) => (OShape.node (fun m : Fin 2 => if m.val = j.val then 1 else 0) (fun _ _ => (OShape.node (fun i : Fin 0 => 0) (fun i => i.elim0) : OShape Shape.star)) : OShape (Shape.node 2 (fun _ => Shape.star)))) : OShape (Shape.node 2 (fun _ => (Shape.node 2 (fun _ => Shape.star))))),
    fun x _ y' => @ite ℤ (@Eq (OShape.Vtx ((OShape.node (fun i : Fin 2 => if i.val = 0 then 2 else 0) (fun (i : Fin 2) (j : Fin ((fun i : Fin 2 => if i.val = 0 then 2 else 0) i)) => (OShape.node (fun m : Fin 2 => if m.val = j.val then 1 else 0) (fun _ _ => (OShape.node (fun i : Fin 0 => 0) (fun i => i.elim0) : OShape Shape.star)) : OShape (Shape.node 2 (fun _ => Shape.star)))) : OShape (Shape.node 2 (fun _ => (Shape.node 2 (fun _ => Shape.star))))))) y'.1 (OShape.child (cs := fun _ => (Shape.node 2 (fun _ => Shape.star))) (ℓ := (fun i : Fin 2 => if i.val = 0 then 2 else 0)) (fun (i : Fin 2) (j : Fin ((fun i : Fin 2 => if i.val = 0 then 2 else 0) i)) => (OShape.node (fun m : Fin 2 => if m.val = j.val then 1 else 0) (fun _ _ => (OShape.node (fun i : Fin 0 => 0) (fun i => i.elim0) : OShape Shape.star)) : OShape (Shape.node 2 (fun _ => Shape.star)))) 0 (show Fin ((fun i : Fin 2 => if i.val = 0 then 2 else 0) 0) from ⟨0, Nat.zero_lt_two⟩) (OShape.root _) : ((OShape.node (fun i : Fin 2 => if i.val = 0 then 2 else 0) (fun (i : Fin 2) (j : Fin ((fun i : Fin 2 => if i.val = 0 then 2 else 0) i)) => (OShape.node (fun m : Fin 2 => if m.val = j.val then 1 else 0) (fun _ _ => (OShape.node (fun i : Fin 0 => 0) (fun i => i.elim0) : OShape Shape.star)) : OShape (Shape.node 2 (fun _ => Shape.star)))) : OShape (Shape.node 2 (fun _ => (Shape.node 2 (fun _ => Shape.star)))))).quiver.V)) (OShape.vtxDecEq ((OShape.node (fun i : Fin 2 => if i.val = 0 then 2 else 0) (fun (i : Fin 2) (j : Fin ((fun i : Fin 2 => if i.val = 0 then 2 else 0) i)) => (OShape.node (fun m : Fin 2 => if m.val = j.val then 1 else 0) (fun _ _ => (OShape.node (fun i : Fin 0 => 0) (fun i => i.elim0) : OShape Shape.star)) : OShape (Shape.node 2 (fun _ => Shape.star)))) : OShape (Shape.node 2 (fun _ => (Shape.node 2 (fun _ => Shape.star)))))) _ _) 1 (@ite ℤ (@Eq (OShape.Vtx ((OShape.node (fun i : Fin 2 => if i.val = 0 then 2 else 0) (fun (i : Fin 2) (j : Fin ((fun i : Fin 2 => if i.val = 0 then 2 else 0) i)) => (OShape.node (fun m : Fin 2 => if m.val = j.val then 1 else 0) (fun _ _ => (OShape.node (fun i : Fin 0 => 0) (fun i => i.elim0) : OShape Shape.star)) : OShape (Shape.node 2 (fun _ => Shape.star)))) : OShape (Shape.node 2 (fun _ => (Shape.node 2 (fun _ => Shape.star))))))) y'.1 (OShape.child (cs := fun _ => (Shape.node 2 (fun _ => Shape.star))) (ℓ := (fun i : Fin 2 => if i.val = 0 then 2 else 0)) (fun (i : Fin 2) (j : Fin ((fun i : Fin 2 => if i.val = 0 then 2 else 0) i)) => (OShape.node (fun m : Fin 2 => if m.val = j.val then 1 else 0) (fun _ _ => (OShape.node (fun i : Fin 0 => 0) (fun i => i.elim0) : OShape Shape.star)) : OShape (Shape.node 2 (fun _ => Shape.star)))) 0 (show Fin ((fun i : Fin 2 => if i.val = 0 then 2 else 0) 0) from ⟨1, Nat.one_lt_two⟩) (OShape.root _) : ((OShape.node (fun i : Fin 2 => if i.val = 0 then 2 else 0) (fun (i : Fin 2) (j : Fin ((fun i : Fin 2 => if i.val = 0 then 2 else 0) i)) => (OShape.node (fun m : Fin 2 => if m.val = j.val then 1 else 0) (fun _ _ => (OShape.node (fun i : Fin 0 => 0) (fun i => i.elim0) : OShape Shape.star)) : OShape (Shape.node 2 (fun _ => Shape.star)))) : OShape (Shape.node 2 (fun _ => (Shape.node 2 (fun _ => Shape.star)))))).quiver.V)) (OShape.vtxDecEq ((OShape.node (fun i : Fin 2 => if i.val = 0 then 2 else 0) (fun (i : Fin 2) (j : Fin ((fun i : Fin 2 => if i.val = 0 then 2 else 0) i)) => (OShape.node (fun m : Fin 2 => if m.val = j.val then 1 else 0) (fun _ _ => (OShape.node (fun i : Fin 0 => 0) (fun i => i.elim0) : OShape Shape.star)) : OShape (Shape.node 2 (fun _ => Shape.star)))) : OShape (Shape.node 2 (fun _ => (Shape.node 2 (fun _ => Shape.star)))))) _ _) (-1) 0),
    (prop4_2 _ _).2 ⟨fun i j => hSBR, fun i j j' hne _ => ?_⟩,
    (prop4_2 _ _).2 ⟨fun i j => ?_, fun i j j' hne h => ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact hne (Fin.ext (by have := j.2; have := j'.2; omega))
  · refine (prop4_2 _ _).2 ⟨fun m j' => hSO, fun m j1 j2 hne => ?_⟩
    exact absurd (Fin.ext (by
      have h1 := j1.2; have h2 := j2.2
      by_cases h : m.val = j.val
      · simp [h] at h1 h2; omega
      · simp [h] at h1)) hne
  · have hj := j.2
    have hj' := j'.2
    by_cases hi : i.val = 0
    · simp [hi] at hj hj'
      have hne' : ¬ j.val = j'.val := fun e => hne (Fin.ext e)
      obtain ⟨n, _⟩ := h ⟨j.val, by omega⟩ ⟨0, by simp⟩
      have := n.2
      simp [hne'] at this
    · simp [hi] at hj
  · intro h
    obtain ⟨n, _⟩ := h 1 ⟨0, by decide⟩
    have := n.2
    simp at this
  · intro h
    obtain ⟨n, hn⟩ := h 0 ⟨0, by decide⟩
    obtain ⟨m, _⟩ := hn 0 ⟨0, by decide⟩
    exact Nat.not_lt_zero _ m.2
  · decide
  · decide

theorem ind_cex_final :
    ∃ (s : Shape) (S T : OShape s), S.realize.IsReduced ∧ T.realize.IsReduced ∧
      ¬ S.Preceq T ∧ ¬ T.Preceq S ∧ ∃ φ : lin k S.hom ⟶ lin k T.hom, φ ≠ 0 := by
  obtain ⟨s, S, T, ent, hS, hT, hST, hTS, hnat, x, y, y', h1⟩ := ind_cex_data
  obtain ⟨φ, hφ⟩ := ind_mk_hom k S T ent hnat
  refine ⟨s, S, T, hS, hT, hST, hTS, φ, fun h0 => ?_⟩
  have h2 := hφ x y y'
  rw [h0, h1] at h2
  have h4 : biproduct.ι (fun z : {y : S.quiver.V // S.hom.v y = x} => (QRep.const k S.quiver).at z.1) y ≫
      (0 : lin k S.hom ⟶ lin k T.hom).app ((Paths.of s.quiver.V).obj x) ≫
      biproduct.π (fun z : {y : T.quiver.V // T.hom.v y = x} => (QRep.const k T.quiver).at z.1) y' = 0 := by
    erw [NatTrans.app_zero, zero_comp, comp_zero]
  have h5 : (1 : ℤ) • 𝟙 (ModuleCat.of k k) = 0 := h2.symm.trans h4
  rw [one_smul] at h5
  have h6 := congrArg (fun f => ModuleCat.Hom.hom f (1 : k)) h5
  simp at h6


/-- **Gap (proof gap).** Counterexample to a step of the source proof of Theorem 4.6 (p. 14). The
source claims that the component `φ_{i,j,n} : k_{Tᵢʲ} ⟶ k_{Tᵢⁿ}` is zero for `j ≠ n`, by
Proposition 4.1(3 ⇒ 1) and the incomparability of `Tᵢʲ` and `Tᵢⁿ`. Proposition 4.1 gives this only
when `φ_{i,j,n}` is nonzero at the root. Here is a nonzero morphism `k_S ⟶ k_T` between incomparable
reduced rooted tree quivers over the same `Q`. Witness: `Q` has root `r` with children `x` and `e`,
and `x` has children `c` and `d`. `S` has a root over `r` with one child over `x` and one child over
`e`. `T` has a root over `r` with two children `y₁`, `y₂` over `x`, a child of `y₁` over `c`, and a
child of `y₂` over `d`. The morphism is `0` at `r`, `c`, `d`, `e`, and sends the basis vector at `x`
to `y₁ - y₂`. -/
theorem theorem4_6_step_counterexample :
    ∃ (s : Shape) (S T : OShape s), S.realize.IsReduced ∧ T.realize.IsReduced ∧
      ¬ S.Preceq T ∧ ¬ T.Preceq S ∧ ∃ φ : lin k S.hom ⟶ lin k T.hom, φ ≠ 0 := by
  exact ind_cex_final k

/-- Theorem 4.6 (p. 13), first step of the source proof. For reduced `T`, an endomorphism of `k_T`
that is nonzero at the root is invertible. So the maps that are zero at the root form the unique
maximal ideal of `End(k_T)`. **Gap (proof gap).** The source proof uses a false step, refuted by
`theorem4_6_step_counterexample`. The statement is [Kinser, Duke 2010, Corollary 19]. -/
theorem theorem4_6_local (Q : RTree) (T : RTreeOver Q) (hT : T.IsReduced)
    (φ : lin k T.f ⟶ lin k T.f) (hφ : φ.app ((Paths.of Q.Q.V).obj Q.root) ≠ 0) : IsIso φ := by
  sorry

/-- Theorem 4.6 (p. 13). `k_T` is indecomposable exactly when `T` is reduced. Source proof: the
maps zero at the root form the unique maximal ideal of `End(k_T)`, so `End(k_T)` is local; then
[Assem–Simson–Skowroński, Corollary I.4.8(a)]. Uses Lemma 4.5 for (⇒), and `theorem4_6_local` with
`indecomposable_of_local` for (⇐). -/
theorem theorem4_6 (Q : RTree) (T : RTreeOver Q) : Indecomposable (lin k T.f) ↔ T.IsReduced := by
  constructor
  · intro hI
    by_contra hT
    obtain ⟨T', N, hN, ⟨e⟩⟩ := lemma4_5 k Q T hT
    obtain ⟨x, T'', _, ⟨eN⟩⟩ := hN
    rcases hI.2 _ _ e with h | h
    · exact dec_lin_ne k T'.f T'.T.root (dec_zero_at k h _)
    · have h1 : ¬ IsZero (pushforward (Q.belowι x) (lin k T''.f)) := fun hz =>
        dec_push_ne k (Q.belowι x) (lin k T''.f) (T''.f.v T''.T.root)
          (dec_lin_ne k T''.f T''.T.root) (dec_zero_at k hz _)
      exact h1 (h.of_iso eN.symm)
  · intro hT
    have h0 : ¬ IsZero ((lin k T.f).at Q.root) := by
      have := dec_lin_ne k T.f T.T.root
      rwa [T.root] at this
    refine indecomposable_of_local (lin k T.f) (fun hz => h0 (dec_zero_at k hz _)) ?_
    intro g
    by_cases hg : g.app ((Paths.of Q.Q.V).obj Q.root) = 0
    · right
      refine theorem4_6_local k Q T hT (𝟙 _ - g) ?_
      intro h
      have h1 : (𝟙 (lin k T.f) - g).app ((Paths.of Q.Q.V).obj Q.root) = 𝟙 _ := by
        rw [NatTrans.app_sub, hg, sub_zero, NatTrans.id_app]
      rw [h1] at h
      exact h0 ((IsZero.iff_id_eq_zero _).2 h)
    · left
      exact theorem4_6_local k Q T hT g hg

end P2411_19319
