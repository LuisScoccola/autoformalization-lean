import P2506_01828.SupportControl

open CategoryTheory P2410_22242 P2208_00300
open scoped Classical ENat

noncomputable section

namespace P2506_01828

variable {P Q : Type} [PartialOrder P] [PartialOrder Q] {k : Type} [Field k]

def stabilizedDim (k : Type) [Field k] (Q : Type) [PartialOrder Q] : ℕ∞ :=
  ⨆ m : ℕ, spreadGlobalDim (Fin m × Q) k

private theorem productEmbedding {A B C D : Type} [PartialOrder A] [PartialOrder B]
    [PartialOrder C] [PartialOrder D] (e : A ↪o B) (f : C ↪o D) :
    ∃ g : A × C ↪o B × D, ∀ p, g p = (e p.1, f p.2) := by
  exact ⟨{ toFun := fun p => (e p.1, f p.2)
           inj' := fun _ _ h => Prod.ext (e.injective (congrArg Prod.fst h))
             (f.injective (congrArg Prod.snd h))
           map_rel_iff' := and_congr e.map_rel_iff f.map_rel_iff }, fun _ => rfl⟩

private theorem chainDimMono {s t : ℕ} (h : s ≤ t) (G : Type) [PartialOrder G] [Finite G] :
    spreadGlobalDim (Fin s × G) k ≤ spreadGlobalDim (Fin t × G) k := by
  obtain ⟨e, _⟩ := productEmbedding (Fin.castLEOrderEmb h) (OrderIso.refl G).toOrderEmbedding
  exact spreadGlobalDim_mono e

private theorem chainAligned {G : Type} [PartialOrder G] (hG : IsGrid G) {s t : ℕ}
    (d : Fin s ↪o Fin t) (e : Fin s × G ↪o Fin t × G) (he : ∀ p, e p = (d p.1, p.2)) :
    Aligned e := by
  obtain ⟨n, U, ⟨a⟩⟩ := hG
  let V₁ : GridFactors (n + 1) := ⟨Fin.cons (Fin t) U.coordinate, by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change LinearOrder (Fin t)
      infer_instance
    · exact U.order j⟩
  let V₂ : GridFactors (n + 1) := ⟨Fin.cons (Fin s) U.coordinate, by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change LinearOrder (Fin s)
      infer_instance
    · exact U.order j⟩
  letI (i : Fin (n + 1)) : LinearOrder (V₁.coordinate i) := V₁.order i
  letI (i : Fin (n + 1)) : LinearOrder (V₂.coordinate i) := V₂.order i
  let a₁ : Fin t × G ≃o GridProduct V₁ := ((OrderIso.refl (Fin t)).prodCongr a).trans
    (Fin.consOrderIso V₁.coordinate)
  let a₂ : Fin s × G ≃o GridProduct V₂ := ((OrderIso.refl (Fin s)).prodCongr a).trans
    (Fin.consOrderIso V₂.coordinate)
  let f : ∀ i, V₂.coordinate i ↪o V₁.coordinate i :=
    Fin.cases d (fun i => (OrderIso.refl (U.coordinate i)).toOrderEmbedding)
  refine ⟨n + 1, V₁, V₂, a₁, a₂, f, fun p i => ?_⟩
  rw [he]
  refine Fin.cases ?_ (fun _ => ?_) i <;> rfl

private theorem downsetEmbedding [Finite Q] : Nonempty (Q ↪o (Fin (Nat.card Q) → Fin 2)) := by
  let e := (Finite.equivFin Q)
  let f (q : Q) (i : Fin (Nat.card Q)) : Fin 2 := if e.symm i ≤ q then 1 else 0
  have h (x y : Q) : f x ≤ f y ↔ x ≤ y := by
    constructor
    · intro hxy
      by_contra hn
      have hh := hxy (e x)
      simp [f, hn] at hh
    · intro hxy i
      by_cases hi : e.symm i ≤ x
      · simp [f, hi, hi.trans hxy]
      · simp [f, hi]
  exact ⟨{ toFun := f, inj' := fun x y he => le_antisymm ((h x y).1 he.le) ((h y x).1 he.ge)
           map_rel_iff' := fun {x y} => h x y }⟩

private theorem ambientPullbackIso [Finite Q] (e : Q ↪o P) (f : P →o Q)
    (hf : GaloisConnection e f) : Nonempty (toAmbient Q k ⋙ extend k e ≅
      (Functor.whiskeringLeft P Q (FGModuleCat.{0} k)).obj f.monotone.functor ⋙ toAmbient P k) :=
  ⟨Functor.isoWhiskerLeft (toAmbient Q k) (lemma3_2 (k := k) e f hf).1.some ≪≫ Iso.refl _⟩

private theorem decompTransport {M N : PMod P k} (i : M ≅ N) (hM : SpreadDecomposable M) :
    SpreadDecomposable N := by
  obtain ⟨D, s, p, hD, h⟩ := hM
  refine ⟨D, i.inv ≫ s, p ≫ i.hom, hD, ?_⟩
  rw [Category.assoc, ← Category.assoc s, h, Category.id_comp, i.inv_hom_id]

private theorem alignedTransfer [Finite P] [Finite Q]
    (A : FiniteAdditiveClass k (FiniteRepresentation Q k))
    (B : FiniteAdditiveClass k (FiniteRepresentation P k))
    (hA : ∀ X, A.objects X ↔ SpreadDecomposable ((toAmbient Q k).obj X))
    (hB : ∀ X, B.objects X ↔ SpreadDecomposable ((toAmbient P k).obj X))
    (e : Q ↪o P) (he : Aligned e) (f : P →o Q) (hf : GaloisConnection e f) :
    ∃ F : ApproximationTransfer A.objects B.objects, F.functor =
      (Functor.whiskeringLeft P Q (FGModuleCat.{0} k)).obj f.monotone.functor := by
  let L := (Functor.whiskeringLeft P Q (FGModuleCat.{0} k)).obj f.monotone.functor
  let F := toAmbient Q k
  let H := toAmbient P k
  let E := extend k e
  let t := (ambientPullbackIso (k := k) e f hf).some
  have hF := (finiteRepresentation_ambient (P := Q) (k := k)).1.some
  have hH := (finiteRepresentation_ambient (P := P) (k := k)).1.some
  have hE := (lemma3_2 (k := k) e f hf).2.1.some
  letI : H.Faithful := hH.faithful
  have hold (X : FiniteRepresentation Q k) (hX : A.objects X) : B.objects (L.obj X) :=
    (hB _).mpr (decompTransport (t.app X) (extend_spread e he _ ((hA _).mp hX)))
  refine ⟨⟨L, inferInstance, inferInstance, inferInstance,
    Functor.FullyFaithful.ofCompFaithful ((hF.comp hE).ofIso t), hold, ?_⟩, rfl⟩
  intro X Y u hu
  refine ⟨hold X hu.1, ?_⟩
  intro Z hZ g
  have ha := (finiteSpread_approximation_dim A hA).1 X Y u |>.mp hu
  have hb := (propositionB (k := k) e he).2.2.2.2.2 _ ha
  obtain ⟨v, hv⟩ := hb.2.2 _ ((hB Z).mp hZ) (H.map g ≫ (t.app Y).inv)
  refine ⟨hH.preimage (v ≫ (t.app X).hom), hH.map_injective ?_⟩
  have hn : (t.app X).hom ≫ H.map (L.map u) = E.map (F.map u) ≫ (t.app Y).hom :=
    (t.hom.naturality u).symm
  rw [Functor.map_comp, hH.map_preimage, Category.assoc, hn, ← Category.assoc, hv]
  change (H.map g ≫ (t.app Y).inv) ≫ (t.app Y).hom = H.map g
  rw [Category.assoc, Iso.inv_hom_id]
  exact Category.comp_id (H.map g)

private theorem finiteSpreadLift [Finite P] (S : Spread P) :
    ∃ X : FiniteRepresentation P k, Nonempty ((toAmbient P k).obj X ≅ S.module k) :=
  ((finiteRepresentation_ambient (P := P) (k := k)).2.2.2 _).mp
    ((finite_fp_iff_pfd _).mpr (fun p =>
      inferInstanceAs (Module.Finite k (S.toConvexSupport.value k p))))

open CategoryTheory.Limits in
private theorem spreadFamilyDecomp [Finite P] {I : Type} [Finite I] (S : I → Spread P) :
    SpreadDecomposable (∐ fun i => (S i).module k) := by
  let d := Finite.equivFin I
  let D (i : Fin (Nat.card I)) : FPSpread P k :=
    ⟨S (d.symm i), (finite_fp_iff_pfd _).mpr (fun p =>
      inferInstanceAs (Module.Finite k ((S (d.symm i)).toConvexSupport.value k p)))⟩
  refine ⟨_, 𝟙 _, 𝟙 _, ⟨Nat.card I, D, ?_⟩, Category.id_comp _⟩
  exact ⟨(Sigma.reindex d.symm fun i => (S i).module k).symm⟩

open CategoryTheory.Limits in
private theorem spreadModuleDecomp [Finite P] (S : Spread P) : SpreadDecomposable (S.module k) :=
  decompTransport (coproductUniqueIso fun _ : Fin 1 => S.module k)
    (spreadFamilyDecomp fun _ : Fin 1 => S)

open CategoryTheory.Limits in
private theorem spreadFamilyLift [Finite P] {I : Type} [Finite I] (S : I → Spread P) :
    ∃ X : FiniteRepresentation P k,
      Nonempty ((toAmbient P k).obj X ≅ ∐ fun i => (S i).module k) := by
  letI := Fintype.ofFinite I
  choose X hX using fun i => finiteSpreadLift (k := k) (S i)
  let H := toAmbient P k
  letI : PreservesFiniteColimits H := (finiteRepresentation_ambient (P := P) (k := k)).2.2.1
  exact ⟨∐ X, ⟨PreservesCoproduct.iso H X ≪≫
    HasColimit.isoOfNatIso (Discrete.natIso fun i => (hX i.as).some)⟩⟩

private theorem radicalUnderIso {C : Type*} [Category C] [Preadditive C] {X Y X' Y' : C}
    (e : X' ≅ X) (j : Y' ≅ Y) (u : X ⟶ Y) (hu : InRadical u) :
    InRadical (e.hom ≫ u ≫ j.inv) := by
  intro g
  let v := j.inv ≫ g ≫ e.hom
  have := hu v
  have h : e.hom ≫ (𝟙 X - u ≫ v) ≫ e.inv = 𝟙 X' - (e.hom ≫ u ≫ j.inv) ≫ g := by
    simp [v, Preadditive.comp_sub, Preadditive.sub_comp, Category.assoc]
  rw [← h]
  infer_instance

private theorem liftRadical [Finite P] (A : FiniteAdditiveClass k (FiniteRepresentation P k))
    (hA : ∀ X, A.objects X ↔ SpreadDecomposable ((toAmbient P k).obj X))
    {X Y : FiniteRepresentation P k} {M N : PMod P k}
    (e : (toAmbient P k).obj X ≅ M) (j : (toAmbient P k).obj Y ≅ N)
    (u : M ⟶ N) (hu : MinimalRadicalApproximation SpreadDecomposable u) :
    ∃ v : X ⟶ Y, MinimalRadicalApproximation A.objects v := by
  let H := toAmbient P k
  let ff := (finiteRepresentation_ambient (P := P) (k := k)).1.some
  let v := ff.preimage (e.hom ≫ u ≫ j.inv)
  have hv : H.map v = e.hom ≫ u ≫ j.inv := ff.map_preimage _
  have hr := lemma2_16 H ff v
  refine ⟨v, ⟨⟨(hA X).mpr (decompTransport e.symm hu.1.1),
    (hA Y).mpr (decompTransport j.symm hu.1.2.1), hr.2.mp ?_, ?_⟩, ?_⟩⟩
  · rw [hv]
    exact radicalUnderIso e j u hu.1.2.2.1
  · intro Z hZ g hg
    have hrg := radicalUnderIso (Iso.refl (H.obj Z)) j.symm (H.map g)
      ((lemma2_16 H ff g).2.mpr hg)
    obtain ⟨w, hw⟩ := hu.1.2.2.2 _ ((hA Z).mp hZ) (H.map g ≫ j.hom) (by simpa using hrg)
    refine ⟨ff.preimage (w ≫ e.inv), ff.map_injective ?_⟩
    rw [Functor.map_comp, ff.map_preimage, hv, Category.assoc, Iso.inv_hom_id_assoc,
      ← Category.assoc, hw, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · apply hr.1.mp
    intro a ha
    let b := e.inv ≫ a ≫ e.hom
    have hb : b ≫ u = u := by
      have h := congrArg (fun w => e.inv ≫ w ≫ j.hom) ha
      simpa [hv, b, Category.assoc] using h
    have := hu.2 b hb
    have he : e.hom ≫ b ≫ e.inv = a := by simp [b]
    rw [← he]
    infer_instance

private theorem gridSupData {G : Type} [PartialOrder G] (hG : IsGrid G) :
    ∃ s : G → G → G, (∀ x y, x ≤ s x y) ∧ (∀ x y, y ≤ s x y) ∧
      ∀ x y z, x ≤ z → y ≤ z → s x y ≤ z := by
  obtain ⟨n, U, ⟨a⟩⟩ := hG
  let s (x y : G) := a.symm (a x ⊔ a y)
  exact ⟨s, fun x y => a.le_iff_le.mp (by simp [s]),
    fun x y => a.le_iff_le.mp (by simp [s]),
    fun x y z hx hy => a.le_iff_le.mp (by simpa [s] using sup_le (a.monotone hx) (a.monotone hy))⟩

private theorem selectColumns {G : Type} [PartialOrder G] [Finite G] {s t : ℕ}
    (hs : s = 1 + 4 * Nat.card G) (ht : s ≤ t) (S : Spread (Fin t × G)) :
    ∃ d : Fin s ↪o Fin t, (∀ i : Fin t, ∃ j, d j ≤ i) ∧
      stabilizingLevels S.set ⊆ Set.range d := by
  let Z := Set.toFinite (stabilizingLevels S.set)
  have hZ : Z.toFinset.card ≤ s := by
    rw [hs, ← Set.ncard_eq_toFinset_card _ Z]
    exact stabilizingLevels_card_le S
  obtain ⟨V, hV, _, hc⟩ := Finset.exists_subsuperset_card_eq
    (s := Z.toFinset) (t := Finset.univ) (Finset.subset_univ _) hZ (by simpa using ht)
  let d := V.orderEmbOfFin hc
  have h : stabilizingLevels S.set ⊆ Set.range d := by
    intro i hi
    have hmem : i ∈ V := hV (Z.mem_toFinset.mpr hi)
    exact ⟨(V.orderIsoOfFin hc).symm ⟨i, hmem⟩,
      congrArg Subtype.val ((V.orderIsoOfFin hc).apply_symm_apply ⟨i, hmem⟩)⟩
  refine ⟨d, ?_, h⟩
  intro i
  let z : Fin t := ⟨0, by have := i.isLt; omega⟩
  have hz : z ∈ stabilizingLevels S.set := Or.inl (Or.inl (Or.inl (Or.inl rfl)))
  obtain ⟨j, hj⟩ := h hz
  exact ⟨j, hj.symm ▸ (Nat.zero_le i.val : z ≤ i)⟩

open CategoryTheory.Limits in
private theorem longChainBound {G : Type} [PartialOrder G] [Finite G] (hG : IsGrid G) {s t : ℕ}
    (hs : s = 1 + 4 * Nat.card G) (ht : s ≤ t) :
    spreadGlobalDim (Fin t × G) k ≤ spreadGlobalDim (Fin s × G) k := by
  obtain ⟨supG, lG, rG, mG⟩ := gridSupData hG
  letI : SemilatticeSup G := {
    toPartialOrder := ‹PartialOrder G›
    sup := supG
    le_sup_left := lG
    le_sup_right := rG
    sup_le := mG }
  let P₀ := Fin t × G
  let Q₀ := Fin s × G
  let I := {d : Fin s ↪o Fin t // ∀ i : Fin t, ∃ j, d j ≤ i}
  letI : Finite (Fin s ↪o Fin t) := Finite.of_injective (fun d : Fin s ↪o Fin t => ⇑d)
    (fun _ _ eq => DFunLike.coe_injective eq)
  letI : Finite I := inferInstanceAs (Finite {d : Fin s ↪o Fin t // ∀ i : Fin t, ∃ j, d j ≤ i})
  letI : Nonempty I := ⟨⟨Fin.castLEOrderEmb ht, fun i =>
    ⟨⟨0, by omega⟩, Nat.zero_le i.val⟩⟩⟩
  choose e heq using fun j : I => productEmbedding j.1 (OrderIso.refl G).toOrderEmbedding
  have he (j : I) : Aligned (e j) := chainAligned hG j.1 _ (heq j)
  have hsup (j : I) : PreservesSup (e j) := lemma2_7 _ (he j)
  have hbelow (j : I) : BelowEvery (e j) := fun p => by
    obtain ⟨i, hi⟩ := j.2 p.1
    exact ⟨(i, p.2), by rw [heq]; exact ⟨hi, le_rfl⟩⟩
  choose f hf using fun j => lemma3_1 (e j) (hsup j) (hbelow j)
  obtain ⟨A, _, _, hA, _⟩ := finiteSpread_class (P := Q₀) (k := k)
  obtain ⟨B, v, hv, hB, hInj⟩ := finiteSpread_class (P := P₀) (k := k)
  let ff := (finiteRepresentation_ambient (P := P₀) (k := k)).1.some
  letI : Finite (Spread P₀) := Finite.of_injective (fun S : Spread P₀ => S.set) (by
    intro S T h
    cases S with
    | mk U hU =>
      cases T with
      | mk V hV =>
        cases U with
        | mk A hA =>
          cases V with
          | mk B hB =>
            cases h
            rfl)
  letI (S : Spread P₀) : Finite (SpreadRadicalIndex S) :=
    inferInstanceAs (Finite {T : Spread P₀ // SpreadRadicalDomain S T})
  choose X hX using fun i : B.Index =>
    spreadFamilyLift (k := k) (fun w : SpreadRadicalIndex (v i) => w.1)
  choose r hr using fun i : B.Index => exists_spread_radical_approximation (k := k) (v i)
  choose u hu using fun i : B.Index => liftRadical B hB (hX i).some (hv i).some (r i) (hr i)
  let R : RadicalFamily B := ⟨X, u, hu⟩
  choose F hF using fun j : I => alignedTransfer A B hA hB (e j) (he j) (f j) (hf j).1
  have hcover (i : B.Index) : ∃ (j : I) (U V : FiniteRepresentation Q₀ k),
      A.objects U ∧ A.objects V ∧ Nonempty ((F j).functor.obj U ≅ R.source i) ∧
        Nonempty ((F j).functor.obj V ≅ B.indecomposable i) := by
    let S := v i
    obtain ⟨d, hd, hlevels⟩ := selectColumns hs ht S
    let j : I := ⟨d, hd⟩
    have descend (T : Spread P₀)
        (hT : firstLevels (minima T.set ∪ covers T.set) ⊆ stabilizingLevels S.set) :
        ∃ W : Spread Q₀, Nonempty ((extend k (e j)).obj (W.module k) ≅ T.module k) := by
      have hh : minima T.set ∪ covers T.set ⊆ Set.range (e j) := by
        intro p hp
        obtain ⟨q, hq⟩ := hlevels (hT ⟨p, hp, rfl⟩)
        exact ⟨(q, p.2), by rw [heq]; exact Prod.ext hq rfl⟩
      obtain ⟨W, _, hW⟩ := proposition5_2 (k := k) (e j) (hsup j) (f j) (hf j).1 T
        (fun _ h => hh (Or.inl h)) (fun _ h => hh (Or.inr h))
      exact ⟨W, hW⟩
    obtain ⟨hS, hT⟩ := proposition5_6 hG S
    obtain ⟨V', ⟨cV⟩⟩ := descend S hS
    obtain ⟨V, ⟨lV⟩⟩ := finiteSpreadLift (k := k) V'
    choose W hW using fun a : SpreadRadicalIndex S => descend a.1 (hT a.1 a.2)
    obtain ⟨U, ⟨lU⟩⟩ := spreadFamilyLift (k := k) W
    let E := extend k (e j)
    letI : E.IsLeftAdjoint := ((propositionB (k := k) (e j) (he j)).1.some).isLeftAdjoint
    let cU : E.obj (∐ fun a => (W a).module k) ≅ spreadRadicalSource k S :=
      PreservesCoproduct.iso E (fun a => (W a).module k) ≪≫
        HasColimit.isoOfNatIso (Discrete.natIso fun a => (hW a.as).some)
    let z := (ambientPullbackIso (k := k) (e j) (f j) (hf j).1).some
    refine ⟨j, U, V, (hA U).mpr (decompTransport lU.symm (spreadFamilyDecomp W)),
      (hA V).mpr (decompTransport lV.symm (spreadModuleDecomp V')), ?_, ?_⟩
    · rw [hF]
      exact ⟨ff.preimageIso ((z.app U).symm ≪≫ E.mapIso lU ≪≫ cU ≪≫ (hX i).some.symm)⟩
    · rw [hF]
      exact ⟨ff.preimageIso ((z.app V).symm ≪≫ E.mapIso lV ≪≫ cV ≪≫ (hv i).some.symm)⟩
  letI : EnoughInjectives (FiniteRepresentation P₀ k) :=
    finiteRepresentation_enoughInjectives (P := P₀) (k := k)
  have h := proposition4_6_injective A B R F hcover hInj
  rw [(finiteSpread_approximation_dim B hB).2.2, (finiteSpread_approximation_dim A hA).2.2] at h
  exact h.le

private theorem leStabilized (m : ℕ) : spreadGlobalDim (Fin m × Q) k ≤ stabilizedDim k Q :=
  le_iSup (fun n : ℕ => spreadGlobalDim (Fin n × Q) k) m

/-- Theorem C, grid case. The supremum is realized at the stated chain length. -/
theorem theoremC_grid {G : Type} [PartialOrder G] [Finite G] (hG : IsGrid G) :
    stabilizedDim k G = spreadGlobalDim (Fin (1 + 4 * Nat.card G) × G) k := by
  apply le_antisymm
  · unfold stabilizedDim
    apply iSup_le
    intro t
    rcases le_total t (1 + 4 * Nat.card G) with ht | ht
    · exact chainDimMono ht G
    · exact longChainBound hG rfl ht
  · exact leStabilized _

/-- Theorem C. The spread-global dimensions of finite chain products are uniformly finite. -/
theorem theoremC [Finite Q] : stabilizedDim k Q < ⊤ := by
  let G := Fin (Nat.card Q) → Fin 2
  have hG : IsGrid G := ⟨Nat.card Q, ⟨fun _ => Fin 2, fun _ => inferInstance⟩,
    ⟨OrderIso.refl G⟩⟩
  have hle : stabilizedDim k Q ≤ stabilizedDim k G := by
    change (⨆ m : ℕ, spreadGlobalDim (Fin m × Q) k) ≤ stabilizedDim k G
    apply iSup_le
    intro m
    obtain ⟨e, _⟩ := productEmbedding (OrderIso.refl (Fin m)).toOrderEmbedding
      (downsetEmbedding (Q := Q)).some
    exact (spreadGlobalDim_mono (k := k) e).trans (leStabilized m)
  rw [theoremC_grid (k := k) hG] at hle
  exact hle.trans_lt finite_spreadGlobalDim

/-- Corollary E. For a fixed positive second chain length, the function stabilizes by one plus four times that length. -/
theorem corollaryE (m t : ℕ) (hm : 1 ≤ m) (ht : 1 + 4 * m ≤ t) :
    spreadGlobalDim (Fin t × Fin m) k = spreadGlobalDim (Fin (1 + 4 * m) × Fin m) k := by
  let U : GridFactors 1 := ⟨fun _ => Fin m, fun _ => inferInstance⟩
  have hG : IsGrid (Fin m) := ⟨1, U, ⟨{
    toFun := fun x _ => x
    invFun := fun f => f 0
    left_inv := fun _ => rfl
    right_inv := fun f => funext fun i => congrArg f (Subsingleton.elim 0 i)
    map_rel_iff' := ⟨fun h => h 0, fun h _ => h⟩ }⟩⟩
  apply le_antisymm
  · have h := leStabilized (k := k) (Q := Fin m) t
    rw [theoremC_grid hG, Nat.card_fin] at h
    exact h
  · exact chainDimMono ht (Fin m)

/-- Corollary F. The same finite bound controls an arbitrary chain times a finite grid. -/
theorem corollaryF {G T : Type} [PartialOrder G] [Finite G] [LinearOrder T] (hG : IsGrid G) :
    spreadGlobalDim (T × G) k ≤ stabilizedDim k G ∧ stabilizedDim k G < ⊤ := by
  refine ⟨?_, theoremC⟩
  refine iSup_le fun M => iSup_le fun hM => ?_
  obtain ⟨m, e, N, he, hN, ⟨i⟩⟩ := lemma3_13_chain_factor hG M hM
  have h : spreadDim M ≤ spreadDim N := by
    refine le_iInf₂ fun d ⟨R, hR⟩ => ?_
    obtain ⟨R', _, _, hR', _⟩ := extend_spread_resolution e he R d hR
    let R'' : FiniteRelativeResolution (spreadExact (T × G) k) M :=
      { R' with start := R'.start ≪≫ i }
    exact iInf_le_of_le d (iInf_le _ (show ∃ R : FiniteRelativeResolution _ M, R.LengthLE d
      from ⟨R'', hR'⟩))
  exact h.trans ((le_iSup_of_le N (le_iSup_of_le hN le_rfl) :
    spreadDim N ≤ spreadGlobalDim (Fin m × G) k).trans (leStabilized m))

def Question1 (k : Type) [Field k] : Prop :=
  ∀ (Q T : Type) [PartialOrder Q] [Finite Q] [LinearOrder T],
    spreadGlobalDim (T × Q) k < ⊤

end P2506_01828
