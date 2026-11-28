import P2010_05378.Basic

/-!
# Rectification of interleavings: Sections 2.2 and 3.1

Statements of Lanari and Scoccola, arXiv 2010.05378, Sections 2.2 and 3.1, up to Theorem A.
Remark 2.1 is not stated: it needs Quillen equivalences, which this library does not define.
-/

open CategoryTheory Limits

noncomputable section

namespace P2010_05378

universe u

variable {C : Type u} [Category.{0} C]
variable {P : Type} [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]

private theorem shift_naturality {D : Type*} [Category* D] {X Y : P ⥤ D} {s : P} (f : X ⟶ shift s Y)
    {a b : P} (h : a ≤ b) :
    X.map (homOfLE h) ≫ f.app b = f.app a ≫ Y.map (homOfLE (add_le_add_left h s)) :=
  f.naturality (homOfLE h)

private theorem poset_map_comp {R : Type*} [Preorder R] {D : Type*} [Category* D]
    (X : R ⥤ D) {a b c : R} (hab : a ≤ b) (hbc : b ≤ c) :
    X.map (homOfLE hab) ≫ X.map (homOfLE hbc) = X.map (homOfLE (hab.trans hbc)) := by
  rw [← X.map_comp]
  rfl

private theorem interleaving_gf {D : Type*} [Category* D] {X Y : P ⥤ D} {ε δ : P} (I : Interleaving X Y ε δ) (r : P) :
    I.f.app r ≫ I.g.app (r + ε) = X.map (homOfLE (le_add_add I.hε I.hδ)) :=
  congrArg (fun α => α.app r) I.gf

private theorem interleaving_fg {D : Type*} [Category* D] {X Y : P ⥤ D} {ε δ : P} (I : Interleaving X Y ε δ) (r : P) :
    I.g.app r ≫ I.f.app (r + δ) = Y.map (homOfLE (le_add_add I.hδ I.hε)) :=
  congrArg (fun α => α.app r) I.fg

private theorem addShiftHom_exists {D : Type*} [Category* D] {X Y Z : P ⥤ D} {ε δ t : P}
    (f : X ⟶ shift ε Y) (g : Y ⟶ shift δ Z) (ht : ε + δ = t) :
    ∃ k : X ⟶ shift t Z, ∀ r, k.app r = f.app r ≫ g.app (r + ε) ≫
      Z.map (homOfLE ((add_assoc r ε δ).trans (congrArg (r + ·) ht)).le) := by
  let l (r : P) : X.obj r ⟶ Z.obj (r + t) := f.app r ≫ g.app (r + ε) ≫
    Z.map (homOfLE ((add_assoc r ε δ).trans (congrArg (r + ·) ht)).le)
  refine ⟨⟨l, ?_⟩, fun _ => rfl⟩
  intro a b h
  change X.map (homOfLE (leOfHom h)) ≫ l b = l a ≫
    Z.map (homOfLE (add_le_add_left (leOfHom h) t))
  dsimp only [l]
  erw [← Category.assoc, shift_naturality f, Category.assoc, ← Category.assoc (Y.map _),
    shift_naturality g, Category.assoc, Category.assoc, Category.assoc,
    poset_map_comp, poset_map_comp]
  rfl

private theorem addShiftHom_cancel {D : Type*} [Category* D] {X Y Z : P ⥤ D} {ε₁ ε₂ δ₁ δ₂ s t : P}
    (I : Interleaving X Y ε₁ ε₂) (J : Interleaving Y Z δ₁ δ₂)
    (hs : ε₁ + δ₁ = s) (ht : δ₂ + ε₂ = t) (hs' : 0 ≤ s) (ht' : 0 ≤ t)
    (f : X ⟶ shift s Z) (g : Z ⟶ shift t X)
    (hf : ∀ r, f.app r = I.f.app r ≫ J.f.app (r + ε₁) ≫
      Z.map (homOfLE ((add_assoc r ε₁ δ₁).trans (congrArg (r + ·) hs)).le))
    (hg : ∀ r, g.app r = J.g.app r ≫ I.g.app (r + δ₂) ≫
      X.map (homOfLE ((add_assoc r δ₂ ε₂).trans (congrArg (r + ·) ht)).le)) :
    f ≫ (shiftFunctor s).map g = shiftUnit₂ hs' ht' X := by
  apply NatTrans.ext
  funext r
  change f.app r ≫ g.app (r + s) = X.map (homOfLE (le_add_add hs' ht'))
  erw [hf, hg, Category.assoc, Category.assoc (J.f.app _),
    ← Category.assoc (Z.map _), shift_naturality J.g, Category.assoc,
    ← Category.assoc (J.f.app _), interleaving_gf J,
    ← Category.assoc (Y.map _), poset_map_comp,
    ← Category.assoc (Y.map _), shift_naturality I.g, Category.assoc,
    ← Category.assoc (I.f.app r), interleaving_gf I,
    ← Category.assoc (X.map _), poset_map_comp, poset_map_comp]

private theorem scheduledInterleaved {D : Type*} [Category* D]
    {Q : Type} [AddCommGroup Q] [PartialOrder Q] [IsOrderedAddMonoid Q]
    {X Y : P ⥤ D} {ε δ : P} {s t : Q} {a b : Q → P}
    (ha : Monotone a) (hb : Monotone b) (I : Interleaved X Y ε δ)
    (hf : ∀ r, a r + ε ≤ b (r + s)) (hg : ∀ r, b r + δ ≤ a (r + t))
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Interleaved (Monotone.functor ha ⋙ X) (Monotone.functor hb ⋙ Y) s t := by
  let sched {U V : P ⥤ D} {d : P} {z : Q} {α β : Q → P} (hα : Monotone α)
      (hβ : Monotone β) (f : U ⟶ shift d V) (h : ∀ r, α r + d ≤ β (r + z)) :
      Monotone.functor hα ⋙ U ⟶ shift z (Monotone.functor hβ ⋙ V) := {
    app := fun r => f.app (α r) ≫ V.map (homOfLE (h r))
    naturality := fun i j v => by
      change U.map (homOfLE (hα (leOfHom v))) ≫ (f.app (α j) ≫ V.map (homOfLE (h j))) =
        (f.app (α i) ≫ V.map (homOfLE (h i))) ≫
          V.map (homOfLE (hβ (add_le_add_left (leOfHom v) z)))
      erw [← Category.assoc, shift_naturality f, Category.assoc, Category.assoc,
        poset_map_comp, poset_map_comp] }
  have cancel {U V : P ⥤ D} {d e : P} {z w : Q} {α β : Q → P}
      (hα : Monotone α) (hβ : Monotone β) (J : Interleaving U V d e)
      (h₁ : ∀ r, α r + d ≤ β (r + z)) (h₂ : ∀ r, β r + e ≤ α (r + w))
      (hz : 0 ≤ z) (hw : 0 ≤ w) :
      sched hα hβ J.f h₁ ≫ (shiftFunctor z).map (sched hβ hα J.g h₂) =
        shiftUnit₂ hz hw (Monotone.functor hα ⋙ U) := by
    apply NatTrans.ext
    funext r
    change (J.f.app (α r) ≫ V.map (homOfLE (h₁ r))) ≫
      (J.g.app (β (r + z)) ≫ U.map (homOfLE (h₂ (r + z)))) =
        U.map (homOfLE (hα (le_add_add hz hw)))
    erw [Category.assoc, ← Category.assoc (V.map _), shift_naturality J.g,
      Category.assoc, ← Category.assoc (J.f.app _), interleaving_gf J, poset_map_comp, poset_map_comp]
  obtain ⟨J⟩ := I
  refine ⟨⟨hs, ht, sched ha hb J.f hf, sched hb ha J.g hg, cancel ha hb J hf hg hs ht, ?_⟩⟩
  exact cancel hb ha ⟨J.hδ, J.hε, J.g, J.f, J.fg, J.gf⟩ hg hf ht hs

/-- Section 2.2.1: an `(ε₁, ε₂)`-interleaving and a `(δ₁, δ₂)`-interleaving compose to an
`(ε₁ + δ₁, ε₂ + δ₂)`-interleaving. -/
theorem interleaved_trans {X Y Z : P ⥤ C} {ε₁ ε₂ δ₁ δ₂ : P} (h₁ : Interleaved X Y ε₁ ε₂)
    (h₂ : Interleaved Y Z δ₁ δ₂) : Interleaved X Z (ε₁ + δ₁) (ε₂ + δ₂) := by
  obtain ⟨I⟩ := h₁
  obtain ⟨J⟩ := h₂
  let Is : Interleaving Y X ε₂ ε₁ := ⟨I.hδ, I.hε, I.g, I.f, I.fg, I.gf⟩
  let Js : Interleaving Z Y δ₂ δ₁ := ⟨J.hδ, J.hε, J.g, J.f, J.fg, J.gf⟩
  obtain ⟨f, hf⟩ := addShiftHom_exists I.f J.f rfl
  obtain ⟨g, hg⟩ := addShiftHom_exists J.g I.g (add_comm δ₂ ε₂)
  refine ⟨⟨add_nonneg I.hε J.hε, add_nonneg I.hδ J.hδ, f, g, ?_, ?_⟩⟩
  · exact addShiftHom_cancel I J rfl (add_comm δ₂ ε₂) _ _ f g hf hg
  · exact addShiftHom_cancel Js Is (add_comm δ₂ ε₂) rfl _ _ g f hg hf

/-- Lemma 2.2. Let `C` have pullbacks, let `f : X ↔ Y : g` be an `(ε, δ)`-interleaving, and let
`h : B → Y`. The pullback `k : A → B^ε` of `f : X → Y^ε` along `h^ε : B^ε → Y^ε` is part of an
`(ε, δ)`-interleaving `k : A ↔ B : l`. -/
theorem lemma2_2 [HasPullbacks C] {X Y B : P ⥤ C} {ε δ : P} (I : Interleaving X Y ε δ)
    (h : B ⟶ Y) {A : P ⥤ C} (p : A ⟶ X) (k : A ⟶ shift ε B)
    (hpb : IsPullback p k I.f ((shiftFunctor ε).map h)) :
    ∃ I' : Interleaving A B ε δ, I'.f = k := by
  let pb (r : P) : IsPullback (p.app r) (k.app r) (I.f.app r) (h.app (r + ε)) :=
    hpb.map ((evaluation P C).obj r)
  let l (r : P) : B.obj r ⟶ A.obj (r + δ) := (pb (r + δ)).lift
    (h.app r ≫ I.g.app r) (B.map (homOfLE (le_add_add I.hδ I.hε))) (by
      erw [Category.assoc, interleaving_fg]
      exact (h.naturality (homOfLE (le_add_add (r := r) I.hδ I.hε))).symm)
  have lp (r : P) : l r ≫ p.app (r + δ) = h.app r ≫ I.g.app r :=
    IsPullback.lift_fst ..
  have lk (r : P) : l r ≫ k.app (r + δ) = B.map (homOfLE (le_add_add I.hδ I.hε)) :=
    IsPullback.lift_snd ..
  let L : B ⟶ shift δ A := {
    app := l
    naturality := fun a b f => by
      have hh : f = homOfLE (leOfHom f) := Subsingleton.elim _ _
      rw [hh]
      change B.map _ ≫ l b = l a ≫ A.map (homOfLE (add_le_add_left (leOfHom f) δ))
      apply (pb (b + δ)).hom_ext
      · erw [Category.assoc, lp b, Category.assoc, p.naturality,
          ← Category.assoc (l a), lp a, ← Category.assoc (B.map _), h.naturality,
          Category.assoc, shift_naturality I.g]
        exact (Category.assoc _ _ _).symm
      · erw [Category.assoc, lk, Category.assoc, shift_naturality k, ← Category.assoc, lk,
          poset_map_comp, poset_map_comp] }
  refine ⟨⟨I.hε, I.hδ, k, L, ?_, ?_⟩, rfl⟩
  · ext r
    change k.app r ≫ l (r + ε) = A.map (homOfLE (le_add_add I.hε I.hδ))
    apply (pb (r + ε + δ)).hom_ext
    · erw [Category.assoc, lp, ← Category.assoc, ← (pb r).w, Category.assoc, interleaving_gf]
      exact (p.naturality _).symm
    · erw [Category.assoc, lk, shift_naturality k]
      rfl
  · ext r
    exact lk r

private theorem postcompose_interleaved {D E : Type*} [Category* D] [Category* E]
    (F : D ⥤ E) {X Y : P ⥤ D} {s t : P} (h : Interleaved X Y s t) :
    Interleaved (X ⋙ F) (Y ⋙ F) s t := by
  obtain ⟨I⟩ := h
  refine ⟨⟨I.hε, I.hδ, Functor.whiskerRight I.f F, Functor.whiskerRight I.g F, ?_, ?_⟩⟩
  · apply NatTrans.ext
    funext r
    change F.map (I.f.app r) ≫ F.map (I.g.app (r + s)) = _
    erw [← Functor.map_comp, interleaving_gf I]
    rfl
  · apply NatTrans.ext
    funext r
    change F.map (I.g.app r) ≫ F.map (I.f.app (r + t)) = _
    erw [← Functor.map_comp, interleaving_fg I]
    rfl

private theorem pointwise_pullback [HasLimits C] {D : Type} [Category D] {W : MorphismProperty C}
    [W.IsStableUnderBaseChange] {X Y Z U : D ⥤ C} {a : U ⟶ X} {b : U ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (sq : IsPullback a b f g)
    (hg : W.functorCategory D g) : W.functorCategory D a :=
  fun i => W.of_isPullback (sq.flip.map ((evaluation D C).obj i)) (hg i)

private theorem fibrant_span [HasLimits C] (N : ScoccolaPhd.ModelStructure C)
    {D : Type} [Category D] {A B : {X : D ⥤ C // N.Fib.functorCategory D (terminal.from X)}}
    (h : Relation.EqvGen (fun X Y : {X : D ⥤ C // N.Fib.functorCategory D (terminal.from X)} =>
      ∃ f : X.val ⟶ Y.val, N.W.functorCategory D f) A B) :
    ∃ (T : D ⥤ C) (a : T ⟶ A.val) (b : T ⟶ B.val),
      (N.Fib ⊓ N.W).functorCategory D a ∧ (N.Fib ⊓ N.W).functorCategory D b := by
  let := N.twoOutOfThree
  have hFib : N.Fib = (N.Cof ⊓ N.W).rlp := by
    rw [← N.wfs₂_L, ← N.wfs₂_R, N.wfs₂.R_eq]
  have hTF : N.Fib ⊓ N.W = N.Cof.rlp := by
    rw [← N.wfs₁_R, N.wfs₁.R_eq, N.wfs₁_L]
  have : N.Fib.IsStableUnderBaseChange := hFib ▸ inferInstanceAs ((N.Cof ⊓ N.W).rlp.IsStableUnderBaseChange)
  have : N.Fib.IsStableUnderComposition := hFib ▸ inferInstanceAs ((N.Cof ⊓ N.W).rlp.IsStableUnderComposition)
  have : (N.Fib ⊓ N.W).IsStableUnderBaseChange := hTF ▸ inferInstanceAs (N.Cof.rlp.IsStableUnderBaseChange)
  have : (N.Fib ⊓ N.W).ContainsIdentities := hTF ▸ inferInstanceAs (N.Cof.rlp.ContainsIdentities)
  have : (N.Fib ⊓ N.W).IsStableUnderComposition := hTF ▸ inferInstanceAs (N.Cof.rlp.IsStableUnderComposition)
  let R := N.wfs₂
  have span {X Y : D ⥤ C} (hX : N.Fib.functorCategory D (terminal.from X))
      (hY : N.Fib.functorCategory D (terminal.from Y)) (f : X ⟶ Y)
      (hf : N.W.functorCategory D f) :
      ∃ (T : D ⥤ C) (a : T ⟶ X) (b : T ⟶ Y),
        (N.Fib ⊓ N.W).functorCategory D a ∧ (N.Fib ⊓ N.W).functorCategory D b := by
    let k := prod.lift (𝟙 X) f
    let G : D ⥤ Arrow C := {
      obj := fun i => Arrow.mk (k.app i)
      map := fun v => Arrow.homMk (X.map v) ((X ⨯ Y).map v) (k.naturality v)
      map_id := fun i => by
        apply Arrow.hom_ext
        · exact X.map_id i
        · exact (X ⨯ Y).map_id i
      map_comp := fun v w => by
        apply Arrow.hom_ext
        · exact X.map_comp v w
        · exact (X ⨯ Y).map_comp v w }
    let j := Functor.whiskerLeft G R.ι
    let p := Functor.whiskerLeft G R.π
    have fac : j ≫ p = k := NatTrans.ext (funext fun i => R.fac (G.obj i))
    have hj (i : D) : N.W (j.app i) := by
      have h := R.ι_mem (G.obj i)
      exact (show (N.Cof ⊓ N.W) (j.app i) by rwa [← N.wfs₂_L]).2
    have hp (i : D) : N.Fib (p.app i) := by
      rw [← N.wfs₂_R]
      exact R.π_mem (G.obj i)
    have hpb := IsPullback.of_hasBinaryProduct' X Y
    have hfst := pointwise_pullback hpb hY
    have hsnd := pointwise_pullback hpb.flip hX
    refine ⟨_, p ≫ prod.fst, p ≫ prod.snd,
      fun i => ⟨N.Fib.comp_mem _ _ (hp i) (hfst i), ?_⟩,
      fun i => ⟨N.Fib.comp_mem _ _ (hp i) (hsnd i), ?_⟩⟩
    · refine N.W.of_precomp (j.app i) _ (hj i) ?_
      change N.W ((j ≫ p ≫ prod.fst).app i)
      rw [← Category.assoc, fac, prod.lift_fst]
      exact ((N.Fib ⊓ N.W).id_mem (X.obj i)).2
    · refine N.W.of_precomp (j.app i) _ (hj i) ?_
      change N.W ((j ≫ p ≫ prod.snd).app i)
      rw [← Category.assoc, fac, prod.lift_snd]
      exact hf i
  induction h with
  | rel X Y h =>
    obtain ⟨f, hf⟩ := h
    exact span X.property Y.property f hf
  | refl X =>
    exact ⟨X.val, 𝟙 _, 𝟙 _, fun i => (N.Fib ⊓ N.W).id_mem (X.val.obj i),
      fun i => (N.Fib ⊓ N.W).id_mem (X.val.obj i)⟩
  | symm X Y _ ih =>
    obtain ⟨T, a, b, ha, hb⟩ := ih
    exact ⟨T, b, a, hb, ha⟩
  | trans X Y Z _ _ ih₁ ih₂ =>
    obtain ⟨T, a, b, ha, hb⟩ := ih₁
    obtain ⟨U, c, d, hc, hd⟩ := ih₂
    have sq := IsPullback.of_hasPullback b c
    exact ⟨pullback b c, pullback.fst _ _ ≫ a, pullback.snd _ _ ≫ d,
      fun i => (N.Fib ⊓ N.W).comp_mem _ _ (pointwise_pullback sq hc i) (ha i),
      fun i => (N.Fib ⊓ N.W).comp_mem _ _ (pointwise_pullback sq.flip hb i) (hd i)⟩

private theorem homotopyInterleaved_trans (M : ScoccolaPhd.ModelCategory C)
    {X Y Z : P ⥤ C} {ε₁ ε₂ δ₁ δ₂ : P}
    (h₁ : HomotopyInterleaved M.str.W X Y ε₁ ε₂)
    (h₂ : HomotopyInterleaved M.str.W Y Z δ₁ δ₂) :
    HomotopyInterleaved M.str.W X Z (ε₁ + δ₁) (ε₂ + δ₂) := by
  let : HasLimits C := M.hasLimits
  let := M.str.twoOutOfThree
  let N := M.str
  let K : C ⥤ Arrow C := {
    obj := fun A => Arrow.mk (terminal.from A)
    map := fun f => Arrow.homMk f (𝟙 _) (by simp)
    map_id := fun A => by apply Arrow.hom_ext <;> rfl
    map_comp := fun f g => by apply Arrow.hom_ext <;> simp }
  let R := M.str.wfs₂
  let F := K ⋙ R.mid
  let q : 𝟭 C ⟶ F := Functor.whiskerLeft K R.ι
  have hq (A : C) : M.str.W (q.app A) := by
    have h := R.ι_mem (K.obj A)
    rw [show R.L = M.str.Cof ⊓ M.str.W from M.str.wfs₂_L] at h
    exact h.2
  have hF {A B : C} (f : A ⟶ B) (hf : M.str.W f) : M.str.W (F.map f) := by
    refine M.str.W.of_precomp (q.app A) _ (hq _) ?_
    erw [← q.naturality f]
    exact M.str.W.comp_mem _ _ hf (hq _)
  have hFib : M.str.Fib = (M.str.Cof ⊓ M.str.W).rlp := by
    rw [← M.str.wfs₂_L, ← M.str.wfs₂_R, M.str.wfs₂.R_eq]
  have : M.str.Fib.IsStableUnderBaseChange := hFib ▸
    inferInstanceAs ((M.str.Cof ⊓ M.str.W).rlp.IsStableUnderBaseChange)
  have hRF (A : P ⥤ C) : N.Fib.functorCategory P (terminal.from (A ⋙ F)) := by
    intro r
    let e := PreservesTerminal.iso ((evaluation P C).obj r)
    have hπ : M.str.Fib (R.π.app (K.obj (A.obj r))) := by
      rw [← M.str.wfs₂_R]
      exact R.π_mem _
    have he : (terminal.from (A ⋙ F)).app r ≫ e.hom = R.π.app (K.obj (A.obj r)) :=
      terminalIsTerminal.hom_ext _ _
    exact (M.str.Fib.cancel_right_of_respectsIso _ e.hom).mp (by rwa [he])
  let Rf (A : P ⥤ C) : {B : P ⥤ C // N.Fib.functorCategory P (terminal.from B)} := ⟨A ⋙ F, hRF A⟩
  have hRf {A B : P ⥤ C} (h : WeaklyEquivalent M.str.W A B) :
      Relation.EqvGen (fun V U : {D : P ⥤ C // N.Fib.functorCategory P (terminal.from D)} =>
        ∃ f : V.val ⟶ U.val, N.W.functorCategory P f) (Rf A) (Rf B) := by
    induction h with
    | rel A B h =>
      obtain ⟨f, hf⟩ := h
      refine .rel _ _ ⟨Functor.whiskerRight f F, ?_⟩
      exact fun r => hF _ (hf r)
    | refl A => exact .refl _
    | symm A B _ ih => exact .symm _ _ ih
    | trans A B D _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  obtain ⟨X', Y', hX, hY, hI⟩ := h₁
  obtain ⟨Y'', Z', hY', hZ, hJ⟩ := h₂
  obtain ⟨T, a, b, ha, hb⟩ := fibrant_span N (hRf (.trans _ _ _ (.symm _ _ hY) hY'))
  obtain ⟨I⟩ := postcompose_interleaved F hI
  obtain ⟨J⟩ := postcompose_interleaved F hJ
  let J' : Interleaving (Z' ⋙ F) (Y'' ⋙ F) δ₂ δ₁ := ⟨J.hδ, J.hε, J.g, J.f, J.fg, J.gf⟩
  have hTF : N.Fib ⊓ N.W = N.Cof.rlp := by
    rw [← N.wfs₁_R, N.wfs₁.R_eq, N.wfs₁_L]
  have : (N.Fib ⊓ N.W).IsStableUnderBaseChange := hTF ▸ inferInstanceAs (N.Cof.rlp.IsStableUnderBaseChange)
  have pull {A B : P ⥤ C} {s t : P} (I : Interleaving A B s t) (f : T ⟶ B)
      (hf : (N.Fib ⊓ N.W).functorCategory P f) :
      ∃ A' : P ⥤ C, WeaklyEquivalent M.str.W A A' ∧ Interleaved A' T s t := by
    let g := (shiftFunctor s).map f
    have hg : (N.Fib ⊓ N.W).functorCategory P g := fun r => hf (r + s)
    have hw : projW M.str.W P (pullback.fst I.f g) := fun r =>
      (pointwise_pullback (IsPullback.of_hasPullback I.f g) hg r).2
    obtain ⟨I', _⟩ := lemma2_2 I f _ _ (IsPullback.of_hasPullback I.f g)
    exact ⟨_, .symm _ _ (.rel _ _ ⟨pullback.fst I.f g, hw⟩), ⟨I'⟩⟩
  obtain ⟨X'', hX'', hIX⟩ := pull I a ha
  obtain ⟨Z'', hZ'', ⟨hJZ⟩⟩ := pull J' b hb
  have hZJ : Interleaved T Z'' δ₁ δ₂ := ⟨⟨hJZ.hδ, hJZ.hε, hJZ.g, hJZ.f, hJZ.fg, hJZ.gf⟩⟩
  have hrep (A : P ⥤ C) : WeaklyEquivalent M.str.W A (A ⋙ F) :=
    .rel _ _ ⟨Functor.whiskerLeft A q, fun r => hq (A.obj r)⟩
  exact ⟨X'', Z'', .trans _ _ _ hX (.trans _ _ _ (hrep X') hX''),
    .trans _ _ _ hZ (.trans _ _ _ (hrep Z') hZ''), interleaved_trans hIX hZJ⟩

/-- Proposition 2.3. Let `M` be cofibrantly generated and `X, Y, Z : ℝ^m → M`. If `X` and `Y`
are `(ε₁, ε₂)`-homotopy interleaved and `Y` and `Z` are `(δ₁, δ₂)`-homotopy interleaved, then
`X` and `Z` are `(ε₁ + δ₁, ε₂ + δ₂)`-homotopy interleaved. -/
theorem proposition2_3 (M : ScoccolaPhd.ModelCategory C)
    (hM : ScoccolaPhd.IsCofibrantlyGenerated M.str) {m : ℕ} {X Y Z : Rm m ⥤ C}
    {ε₁ ε₂ δ₁ δ₂ : Rm m} (h₁ : HomotopyInterleaved M.str.W X Y ε₁ ε₂)
    (h₂ : HomotopyInterleaved M.str.W Y Z δ₁ δ₂) :
    HomotopyInterleaved M.str.W X Z (ε₁ + δ₁) (ε₂ + δ₂) := by
  clear hM
  exact homotopyInterleaved_trans M h₁ h₂

private theorem hoShift_map_Q (W : MorphismProperty C) (s : P) {X Y : P ⥤ C} (f : X ⟶ Y) :
    (hoShift W s).map ((projW W P).Q.map f) = (projW W P).Q.map ((shiftFunctor s).map f) := by
  have h := Localization.Construction.fac (W := projW W P)
    (shiftFunctor s ⋙ (projW W P).Q)
    (fun _ _ _ hf => (projW W P).Q_inverts _ (fun _ => hf _))
  exact Functor.congr_hom h f

private theorem hFunctor_map_Q (W : MorphismProperty C) {D : Type} [PartialOrder D]
    {X Y : D ⥤ C} (f : X ⟶ Y) :
    (hFunctor W).map ((projW W D).Q.map f) = Functor.whiskerRight f W.Q := by
  have h := Localization.Construction.fac (W := projW W D)
    ((Functor.whiskeringRight D C W.Localization).obj W.Q)
    (fun _ _ f hf => by
      have : ∀ r, IsIso ((((Functor.whiskeringRight D C W.Localization).obj W.Q).map f).app r) :=
        fun r => W.Q_inverts _ (hf r)
      exact NatIso.isIso_of_isIso_app _)
  exact Functor.congr_hom h f

private theorem hFunctor_map_hoShift (W : MorphismProperty C) (s : P)
    {X Y : (projW W P).Localization} (f : X ⟶ Y) :
    (hFunctor W).map ((hoShift W s).map f) = (shiftFunctor s).map ((hFunctor W).map f) := by
  have h : hoShift W s ⋙ hFunctor W = hFunctor W ⋙ shiftFunctor s := by
    apply Localization.Construction.uniq
    apply CategoryTheory.Functor.ext (fun _ => rfl)
  have e := Functor.congr_hom h f
  change (hFunctor W).map ((hoShift W s).map f) =
    (𝟙 _ : (shiftFunctor s).obj ((hFunctor W).obj X) ⟶ _) ≫
      (shiftFunctor s).map ((hFunctor W).map f) ≫ 𝟙 _ at e
  simpa only [Category.id_comp, Category.comp_id] using e

private theorem weaklyEquivalent_iso (W : MorphismProperty C) {D : Type} [Category D]
    {X Y : D ⥤ C} (h : WeaklyEquivalent W X Y) :
    Nonempty ((projW W D).Q.obj X ≅ (projW W D).Q.obj Y) := by
  induction h with
  | rel _ _ h =>
    obtain ⟨f, hf⟩ := h
    let := (projW W D).Q_inverts f hf
    exact ⟨asIso ((projW W D).Q.map f)⟩
  | refl _ => exact ⟨Iso.refl _⟩
  | symm _ _ _ ih => exact ⟨ih.some.symm⟩
  | trans _ _ _ _ _ ih₁ ih₂ => exact ⟨ih₁.some.trans ih₂.some⟩

private theorem hoUnit_naturality (W : MorphismProperty C) {s t : P} (hs : 0 ≤ s) (ht : 0 ≤ t)
    {X Y : P ⥤ C} (f : (projW W P).Q.obj X ⟶ (projW W P).Q.obj Y) :
    f ≫ (projW W P).Q.map (shiftUnit₂ hs ht Y) = (projW W P).Q.map (shiftUnit₂ hs ht X) ≫
      (hoShift W t ⋙ hoShift W s).map f := by
  let α : (projW W P).Q ⋙ 𝟭 _ ⟶ (projW W P).Q ⋙ (hoShift W t ⋙ hoShift W s) := {
    app := fun A => (projW W P).Q.map (shiftUnit₂ hs ht A)
    naturality := by
      intro A B g
      change (projW W P).Q.map g ≫ (projW W P).Q.map (shiftUnit₂ hs ht B) =
        (projW W P).Q.map (shiftUnit₂ hs ht A) ≫
          (hoShift W s).map ((hoShift W t).map ((projW W P).Q.map g))
      erw [hoShift_map_Q W t g, hoShift_map_Q W s ((shiftFunctor t).map g),
        ← Functor.map_comp, ← Functor.map_comp]
      congr 1
      apply NatTrans.ext
      funext r
      exact g.naturality (homOfLE (le_add_add hs ht)) |>.symm }
  have h := (Localization.Construction.natTransExtension α).naturality f
  simp only [Localization.Construction.natTransExtension_app,
    Localization.Construction.NatTransExtension.app_eq, Functor.id_map] at h
  exact h

private theorem hoInterleaved_of_homotopy (W : MorphismProperty C) {X Y : P ⥤ C} {s t : P}
    (h : HomotopyInterleaved W X Y s t) : HoInterleaved W X Y s t := by
  obtain ⟨X', Y', hX, hY, ⟨I⟩⟩ := h
  obtain ⟨e⟩ := weaklyEquivalent_iso W hX
  obtain ⟨d⟩ := weaklyEquivalent_iso W hY
  let L := (projW W P).Q
  let S := hoShift W s
  let T := hoShift W t
  have cancel {A B A' B' : P ⥤ C} {a b : P} (J : Interleaving A' B' a b)
      (i : L.obj A ≅ L.obj A') (j : L.obj B ≅ L.obj B') :
      (i.hom ≫ L.map J.f ≫ (hoShift W a).map j.inv) ≫
        (hoShift W a).map (j.hom ≫ L.map J.g ≫ (hoShift W b).map i.inv) =
      L.map (shiftUnit₂ J.hε J.hδ A) := by
    let S := hoShift W a
    let T := hoShift W b
    change (i.hom ≫ L.map J.f ≫ S.map j.inv) ≫ S.map (j.hom ≫ L.map J.g ≫ T.map i.inv) = _
    have hj : S.map j.inv ≫ S.map j.hom = 𝟙 _ := by
      rw [← Functor.map_comp, Iso.inv_hom_id, S.map_id]
    have hi : S.map (T.map i.hom) ≫ S.map (T.map i.inv) = 𝟙 _ := by
      rw [← Functor.map_comp, ← Functor.map_comp, Iso.hom_inv_id, T.map_id, S.map_id]
    erw [Functor.map_comp S, Functor.map_comp S, Category.assoc,
      Category.assoc (L.map J.f), ← Category.assoc (S.map j.inv),
      hj, Category.id_comp, hoShift_map_Q W a, ← Category.assoc (L.map J.f),
      ← Functor.map_comp, J.gf, ← Category.assoc (i.hom), hoUnit_naturality W,
      Category.assoc]
    change L.map (shiftUnit₂ J.hε J.hδ A) ≫ (S.map (T.map i.hom) ≫ S.map (T.map i.inv)) = _
    erw [hi, Category.comp_id]
  exact ⟨⟨I.hε, I.hδ, e.hom ≫ L.map I.f ≫ S.map d.inv,
    d.hom ≫ L.map I.g ≫ T.map e.inv, cancel I e d,
    cancel ⟨I.hδ, I.hε, I.g, I.f, I.fg, I.gf⟩ d e⟩⟩

/-- Section 2.2.2: `d_IHC ≤ d_HI`. -/
theorem dIHC_le_dHI (M : ScoccolaPhd.ModelCategory C) (X Y : ℝ ⥤ C) :
    dIHC M.str.W X Y ≤ dHI M.str.W X Y := by
  refine le_iInf fun δ => le_iInf fun h => ?_
  exact (iInf_le _ δ).trans (iInf_le _ (hoInterleaved_of_homotopy M.str.W h))

/-- Section 2.2.2: `d_HC ≤ d_IHC`. -/
theorem dHC_le_dIHC (M : ScoccolaPhd.ModelCategory C) (X Y : ℝ ⥤ C) :
    dHC M.str.W X Y ≤ dIHC M.str.W X Y := by
  refine le_iInf fun δ => le_iInf fun ⟨I⟩ => ?_
  have h : HomotopyCommutativeInterleaved M.str.W X Y δ δ := by
    refine ⟨⟨I.hε, I.hδ, (hFunctor M.str.W).map I.f, (hFunctor M.str.W).map I.g, ?_, ?_⟩⟩
    · erw [← hFunctor_map_hoShift, ← Functor.map_comp, I.gf, hFunctor_map_Q]
      rfl
    · erw [← hFunctor_map_hoShift, ← Functor.map_comp, I.fg, hFunctor_map_Q]
      rfl
  exact (iInf_le _ δ).trans (iInf_le _ h)

private theorem scale_interleaved {D : Type*} [Category* D] {δ : ℝ} (hδ : 0 < δ)
    {m : ℕ} (hm : 1 ≤ m) (X Y : ℝ ⥤ D) :
    Interleaved X Y δ δ ↔
      Interleaved (scaleF (div_pos hδ (Nat.cast_pos.mpr hm)) ⋙ X)
        (scaleF (div_pos hδ (Nat.cast_pos.mpr hm)) ⋙ Y) (m : ℝ) (m : ℝ) := by
  let a : ℝ := δ / m
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have ha : 0 < a := div_pos hδ hm'
  have hmul : a * m = δ := div_mul_cancel₀ δ hm'.ne'
  have hmul' : a⁻¹ * δ = m := by rw [← hmul, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
  have hscale {b t s : ℝ} (h : b * s = t) (r : ℝ) : b * r + t ≤ b * (r + s) := by
    rw [mul_add, h]
  let mono (b : ℝ) (hb : 0 < b) : Monotone (fun r : ℝ => b * r) :=
    fun _ _ h => mul_le_mul_of_nonneg_left h hb.le
  constructor
  · intro h
    exact scheduledInterleaved (mono a ha) (mono a ha) h (hscale hmul) (hscale hmul) hm'.le hm'.le
  · intro h
    have h' := scheduledInterleaved (mono a⁻¹ (inv_pos.mpr ha)) (mono a⁻¹ (inv_pos.mpr ha)) h
      (hscale hmul') (hscale hmul') hδ.le hδ.le
    have eq : scaleF (inv_pos.mpr ha) ⋙ scaleF ha = 𝟭 ℝ := by
      apply CategoryTheory.Functor.ext (fun r => show a * (a⁻¹ * r) = r by
        rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul])
    change Interleaved (scaleF (inv_pos.mpr ha) ⋙ scaleF ha ⋙ X)
      (scaleF (inv_pos.mpr ha) ⋙ scaleF ha ⋙ Y) δ δ at h'
    rw [← Functor.assoc, eq, Functor.id_comp, ← Functor.assoc, eq, Functor.id_comp] at h'
    exact h'

/-- Lemma 3.1. Let `δ > 0` and `m ≥ 1`. Then `X, Y ∈ C^ℝ` are `δ`-interleaved if and only if
`M_{δ/m}^* X` and `M_{δ/m}^* Y` are `m`-interleaved. -/
theorem lemma3_1 {δ : ℝ} (hδ : 0 < δ) {m : ℕ} (hm : 1 ≤ m) (X Y : ℝ ⥤ C) :
    Interleaved X Y δ δ ↔
      Interleaved (scaleF (div_pos hδ (Nat.cast_pos.mpr hm)) ⋙ X)
        (scaleF (div_pos hδ (Nat.cast_pos.mpr hm)) ⋙ Y) (m : ℝ) (m : ℝ) := by
  exact scale_interleaved hδ hm X Y

private theorem reindex_weaklyEquivalent (W : MorphismProperty C) {D E : Type}
    [Category D] [Category E] (F : E ⥤ D) {X Y : D ⥤ C} (h : WeaklyEquivalent W X Y) :
    WeaklyEquivalent W (F ⋙ X) (F ⋙ Y) := by
  induction h with
  | rel _ _ h =>
    obtain ⟨g, hg⟩ := h
    exact Relation.EqvGen.rel _ _ ⟨Functor.whiskerLeft F g, fun r => hg (F.obj r)⟩
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

private theorem scheduledHomotopyInterleaved (W : MorphismProperty C)
    {Q : Type} [AddCommGroup Q] [PartialOrder Q] [IsOrderedAddMonoid Q]
    {X Y : P ⥤ C} {ε δ : P} {s t : Q} {a b : Q → P}
    (ha : Monotone a) (hb : Monotone b) (I : HomotopyInterleaved W X Y ε δ)
    (hf : ∀ r, a r + ε ≤ b (r + s)) (hg : ∀ r, b r + δ ≤ a (r + t))
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    HomotopyInterleaved W (Monotone.functor ha ⋙ X) (Monotone.functor hb ⋙ Y) s t := by
  obtain ⟨X', Y', hX, hY, hXY⟩ := I
  exact ⟨_, _, reindex_weaklyEquivalent W _ hX, reindex_weaklyEquivalent W _ hY,
    scheduledInterleaved ha hb hXY hf hg hs ht⟩

/-- Lemma 3.2. Let `M` be cofibrantly generated, `X, Y ∈ M^ℝ`, and `m ≥ 1`. If `i^* X` and
`i^* Y` are `m`-homotopy interleaved in `M^ℤ`, then `X` and `Y` are `(m + 2)`-homotopy
interleaved. -/
theorem lemma3_2 (M : ScoccolaPhd.ModelCategory C)
    (hM : ScoccolaPhd.IsCofibrantlyGenerated M.str) (X Y : ℝ ⥤ C) {m : ℕ} (hm : 1 ≤ m)
    (h : HomotopyInterleaved M.str.W (intIncl ⋙ X) (intIncl ⋙ Y) (m : ℤ) (m : ℤ)) :
    HomotopyInterleaved M.str.W X Y ((m : ℝ) + 2) ((m : ℝ) + 2) := by
  clear hM
  have hfloor (r : ℝ) : ⌊r⌋ + (m : ℤ) ≤ ⌊r + (m : ℝ)⌋ := by
    rw [Int.floor_add_natCast]
  have hmid := scheduledHomotopyInterleaved M.str.W Int.floor_mono Int.floor_mono h
    hfloor hfloor (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  let k : ℝ → ℝ := fun r => (⌊r⌋ : ℝ)
  have hk : Monotone k := Int.cast_mono.comp Int.floor_mono
  have hleft (A : ℝ ⥤ C) : Interleaved A (floorF ⋙ intIncl ⋙ A) (1 : ℝ) 0 := by
    have hrefl : Interleaved A A (0 : ℝ) 0 := by
      refine ⟨⟨le_rfl, le_rfl, shiftUnit le_rfl A, shiftUnit le_rfl A, ?_, ?_⟩⟩ <;>
        (apply NatTrans.ext; funext r; exact poset_map_comp A _ _)
    have h₁ (r : ℝ) : id r + 0 ≤ k (r + 1) := by
      change r + 0 ≤ (⌊r + 1⌋ : ℝ)
      rw [Int.floor_add_one, Int.cast_add, Int.cast_one, add_zero]
      exact (Int.lt_floor_add_one r).le
    have h₂ (r : ℝ) : k r + 0 ≤ id (r + 0) := by
      change (⌊r⌋ : ℝ) + 0 ≤ r + 0
      simpa only [add_zero] using Int.floor_le r
    have h' := scheduledInterleaved monotone_id hk hrefl h₁ h₂ zero_le_one le_rfl
    have eq : Monotone.functor (monotone_id : Monotone (id : ℝ → ℝ)) = 𝟭 ℝ := by
      apply CategoryTheory.Functor.ext (fun _ => rfl)
    rw [eq, Functor.id_comp] at h'
    exact h'
  have hh {A B : ℝ ⥤ C} {s t : ℝ} (i : Interleaved A B s t) :
      HomotopyInterleaved M.str.W A B s t :=
    ⟨A, B, .refl _, .refl _, i⟩
  obtain ⟨J⟩ := hleft Y
  have hy : Interleaved (floorF ⋙ intIncl ⋙ Y) Y (0 : ℝ) 1 :=
    ⟨⟨J.hδ, J.hε, J.g, J.f, J.fg, J.gf⟩⟩
  have hmid' : HomotopyInterleaved M.str.W (floorF ⋙ intIncl ⋙ X) (floorF ⋙ intIncl ⋙ Y)
      (m : ℝ) (m : ℝ) := hmid
  have hz := homotopyInterleaved_trans M
    (homotopyInterleaved_trans M (hh (hleft X)) hmid') (hh hy)
  have e₁ : 1 + (m : ℝ) + 0 = (m : ℝ) + 1 := by ring
  have e₂ : 0 + (m : ℝ) + 1 = (m : ℝ) + 1 := by ring
  rw [e₁, e₂] at hz
  have h₁ (r : ℝ) : id r + ((m : ℝ) + 1) ≤ id (r + ((m : ℝ) + 2)) := by
    change r + ((m : ℝ) + 1) ≤ r + ((m : ℝ) + 2)
    linarith
  have hn : 0 ≤ (m : ℝ) + 2 := by positivity
  have hc := scheduledHomotopyInterleaved M.str.W monotone_id monotone_id hz h₁ h₁ hn hn
  have eq : Monotone.functor (monotone_id : Monotone (id : ℝ → ℝ)) = 𝟭 ℝ := by
    apply CategoryTheory.Functor.ext (fun _ => rfl)
  rw [eq, Functor.id_comp, Functor.id_comp] at hc
  exact hc

private theorem int_chain {D : Type*} [Category* D] (X : ℤ → D)
    (f : ∀ i, X i ⟶ X (i + 1)) :
    ∃ m : ∀ i j : ℤ, i ≤ j → (X i ⟶ X j),
      (∀ i, m i i le_rfl = 𝟙 _) ∧
      (∀ i j k hij hjk, m i k (hij.trans hjk) = m i j hij ≫ m j k hjk) ∧
      (∀ i, m i (i + 1) (by omega) = f i) := by
  let μ (i : ℤ) (j : {j : ℤ // i ≤ j}) : ℕ := (j.val - i).toNat
  have hdec (i : ℤ) (j : {j : ℤ // i ≤ j}) (h : j.val ≠ i) : i ≤ j.val - 1 := by
    have := j.property
    omega
  have hlt (i : ℤ) (j : {j : ℤ // i ≤ j}) (h : j.val ≠ i) :
      μ i ⟨j.val - 1, hdec i j h⟩ < μ i j := by
    have := j.property
    dsimp [μ]
    omega
  let step (i : ℤ) (j : {j : ℤ // i ≤ j})
      (rec : ∀ k : {k : ℤ // i ≤ k}, μ i k < μ i j → (X i ⟶ X k.val)) : X i ⟶ X j.val :=
    if h : j.val = i then eqToHom (congrArg X h.symm)
    else rec ⟨j.val - 1, hdec i j h⟩ (hlt i j h) ≫ f (j.val - 1) ≫
      eqToHom (congrArg X (by omega : j.val - 1 + 1 = j.val))
  let F (i : ℤ) : ∀ j : {j : ℤ // i ≤ j}, X i ⟶ X j.val :=
    (measure (μ i)).wf.fix (step i)
  let m (i j : ℤ) (h : i ≤ j) := F i ⟨j, h⟩
  have mid (i : ℤ) : m i i le_rfl = 𝟙 _ := by
    change (measure (μ i)).wf.fix (step i) ⟨i, le_rfl⟩ = _
    rw [WellFounded.fix_eq]
    simp [step]
  have msucc (i j : ℤ) (h : i ≤ j) :
      m i (j + 1) (by omega) = m i j h ≫ f j := by
    change (measure (μ i)).wf.fix (step i) ⟨j + 1, _⟩ = _
    rw [WellFounded.fix_eq]
    have ne : j + 1 ≠ i := by omega
    simp only [step, dite_eq_right ne]
    have aux (k : ℤ) (hik : i ≤ k) (hk : k + 1 = j + 1) :
        m i k hik ≫ f k ≫ eqToHom (congrArg X hk) = m i j h ≫ f j := by
      obtain rfl : k = j := by omega
      rw [show congrArg X hk = rfl from Subsingleton.elim _ _, eqToHom_refl, Category.comp_id]
    exact aux _ _ (by omega)
  refine ⟨m, mid, ?_, fun i => ?_⟩
  · intro i j k hij hjk
    obtain ⟨n, hn⟩ := Int.le.elim (P := ∃ n : ℕ, j + ↑n = k) hjk (fun n hn => ⟨n, hn⟩)
    let z : ℕ → ℤ := Nat.rec j (fun _ x => x + 1)
    have hz (n : ℕ) : z n = j + (n : ℤ) := by
      induction n with
      | zero => simp [z]
      | succ n ih =>
        change z n + 1 = _
        omega
    have aux (n : ℕ) (h : j ≤ z n) : m i (z n) (hij.trans h) = m i j hij ≫ m j (z n) h := by
      induction n with
      | zero =>
        change m i j hij = m i j hij ≫ m j j le_rfl
        rw [mid, Category.comp_id]
      | succ n ih =>
        have h' : j ≤ z n := by rw [hz]; omega
        change m i (z n + 1) _ = m i j hij ≫ m j (z n + 1) _
        rw [msucc i (z n) (hij.trans h'), msucc j (z n) h', ih h', Category.assoc]
    obtain rfl : z n = k := (hz n).trans hn
    exact aux n hjk
  · rw [msucc i i le_rfl, mid, Category.id_comp]

private theorem int_chain_naturality {D : Type*} [Category* D] {F G : ℤ ⥤ D}
    (a : ∀ i, F.obj i ⟶ G.obj i)
    (ha : ∀ i, F.map (homOfLE (show i ≤ i + 1 by omega)) ≫ a (i + 1) =
      a i ≫ G.map (homOfLE (show i ≤ i + 1 by omega)))
    {i j : ℤ} (h : i ⟶ j) : F.map h ≫ a j = a i ≫ G.map h := by
  have hij := leOfHom h
  obtain ⟨n, hn⟩ := Int.le.elim (P := ∃ n : ℕ, i + ↑n = j) hij (fun n hn => ⟨n, hn⟩)
  let z : ℕ → ℤ := Nat.rec i (fun _ x => x + 1)
  have hz (n : ℕ) : z n = i + (n : ℤ) := by
    induction n with
    | zero => simp [z]
    | succ n ih =>
      change z n + 1 = _
      omega
  have aux (n : ℕ) (le : i ≤ z n) :
      F.map (homOfLE le) ≫ a (z n) = a i ≫ G.map (homOfLE le) := by
    induction n with
    | zero =>
      change F.map (𝟙 i) ≫ a i = a i ≫ G.map (𝟙 i)
      rw [F.map_id, G.map_id, Category.id_comp, Category.comp_id]
    | succ n ih =>
      have le₁ : i ≤ z n := by rw [hz]; omega
      have le₂ : z n ≤ z n + 1 := by omega
      change F.map (homOfLE (le₁.trans le₂)) ≫ a (z n + 1) =
        a i ≫ G.map (homOfLE (le₁.trans le₂))
      erw [← homOfLE_comp le₁ le₂, F.map_comp, G.map_comp, Category.assoc,
        ha, ← Category.assoc (F.map _), ih le₁, Category.assoc]
  obtain rfl : z n = j := (hz n).trans hn
  have he : h = homOfLE hij := (Preorder.subsingleton_hom i (z n)).elim _ _
  rw [he]
  exact aux n hij

/-- Lemma 3.3. For `X ∈ M^ℤ` there is a weak equivalence `X̃ → X` with `X̃(i)` cofibrant for
`i ∈ ℕ` and with cofibrations `X̃(i) → X̃(i + 1)` for `i ≥ 0`. -/
theorem lemma3_3 (M : ScoccolaPhd.ModelCategory C) (X : ℤ ⥤ C) :
    ∃ (X' : ℤ ⥤ C) (w : X' ⟶ X), projW M.str.W ℤ w ∧
      (∀ i : ℕ, IsCofibrantObj M.str.Cof (X'.obj (i : ℤ))) ∧
      ∀ i : ℕ, M.str.Cof (X'.map (homOfLE (show (i : ℤ) ≤ (i : ℤ) + 1 by omega))) := by
  let : HasLimits C := M.hasLimits
  let : HasColimits C := M.hasColimits
  let R := M.str.wfs₁
  have hc {A B : C} (f : A ⟶ B) : M.str.Cof (R.ι.app (Arrow.mk f)) := by
    rw [← M.str.wfs₁_L]
    exact R.ι_mem _
  have hp {A B : C} (f : A ⟶ B) : (M.str.Fib ⊓ M.str.W) (R.π.app (Arrow.mk f)) := by
    rw [← M.str.wfs₁_R]
    exact R.π_mem _
  have heC : M.str.Cof = (M.str.Fib ⊓ M.str.W).llp := by
    rw [← M.str.wfs₁_L, ← M.str.wfs₁_R, M.str.wfs₁.L_eq]
  have heTF : M.str.Fib ⊓ M.str.W = M.str.Cof.rlp := by
    rw [← M.str.wfs₁_R, ← M.str.wfs₁_L, M.str.wfs₁.R_eq]
  have : M.str.Cof.IsStableUnderComposition := heC ▸
    inferInstanceAs ((M.str.Fib ⊓ M.str.W).llp.IsStableUnderComposition)
  have : (M.str.Fib ⊓ M.str.W).IsStableUnderBaseChange := heTF ▸
    inferInstanceAs (M.str.Cof.rlp.IsStableUnderBaseChange)
  let x (n : ℕ) : X.obj (n : ℤ) ⟶ X.obj ((n + 1 : ℕ) : ℤ) := X.map (homOfLE (by omega))
  let T (n : ℕ) : Σ A : C, A ⟶ X.obj (n : ℤ) := Nat.rec
    ⟨R.mid.obj (Arrow.mk (initial.to (X.obj 0))), R.π.app (Arrow.mk (initial.to (X.obj 0)))⟩
    (fun n t => ⟨R.mid.obj (Arrow.mk (t.2 ≫ x n)), R.π.app (Arrow.mk (t.2 ≫ x n))⟩) n
  let f (n : ℕ) : (T n).1 ⟶ (T (n + 1)).1 := R.ι.app (Arrow.mk ((T n).2 ≫ x n))
  have hf (n : ℕ) : f n ≫ (T (n + 1)).2 = (T n).2 ≫ x n := R.fac _
  have ht (n : ℕ) : (M.str.Fib ⊓ M.str.W) (T n).2 := by
    cases n with
    | zero => exact hp _
    | succ n => exact hp _
  have hcof (n : ℕ) : IsCofibrantObj M.str.Cof (T n).1 := by
    induction n with
    | zero =>
      intro I hI
      have hh := hc (initial.to (X.obj 0))
      let e := hI.uniqueUpToIso initialIsInitial
      have he : M.str.Cof e.hom := by
        rw [heC]
        exact MorphismProperty.llp_of_isIso _ e.hom
      have heq : hI.to (T 0).1 = e.hom ≫ R.ι.app (Arrow.mk (initial.to (X.obj 0))) :=
        hI.hom_ext _ _
      rw [heq]
      exact M.str.Cof.comp_mem _ _ he hh
    | succ n ih =>
      intro I hI
      have hh := M.str.Cof.comp_mem _ _ (ih I hI) (hc ((T n).2 ≫ x n))
      convert hh using 1
      exact hI.hom_ext _ _
  let g (n : ℕ) : X.obj (Int.negSucc n) ⟶ X.obj (0 : ℤ) := X.map (homOfLE (by omega))
  let U : ℤ → C := fun i => match i with
    | .ofNat n => (T n).1
    | .negSucc n => pullback (g n) (T 0).2
  let p (i : ℤ) : U i ⟶ X.obj i := match i with
    | .ofNat n => (T n).2
    | .negSucc n => pullback.fst (g n) (T 0).2
  let k (n : ℕ) : U (Int.negSucc n) ⟶ (T 0).1 := pullback.snd (g n) (T 0).2
  let xn (n : ℕ) : X.obj (Int.negSucc (n + 1)) ⟶ X.obj (Int.negSucc n) :=
    X.map (homOfLE (by omega))
  have hpull (n : ℕ) : p (Int.negSucc n) ≫ g n = k n ≫ (T 0).2 := pullback.condition
  have hs (n : ℕ) : (p (Int.negSucc (n+1)) ≫ xn n) ≫ g n = k (n+1) ≫ (T 0).2 := by
    rw [Category.assoc]
    exact (congrArg (p (Int.negSucc (n+1)) ≫ ·) (poset_map_comp X _ _)).trans (hpull (n+1))
  let u (i : ℤ) : U i ⟶ U (i + 1) := match i with
    | .ofNat n => f n
    | .negSucc 0 => k 0
    | .negSucc (n + 1) => pullback.lift (p (Int.negSucc (n+1)) ≫ xn n) (k (n+1)) (hs n)
  have hu (i : ℤ) : u i ≫ p (i + 1) = p i ≫ X.map (homOfLE (show i ≤ i + 1 by omega)) := by
    cases i with
    | ofNat n => exact hf n
    | negSucc n =>
      cases n with
      | zero => exact (hpull 0).symm
      | succ n => exact pullback.lift_fst _ _ _
  obtain ⟨map, map_id, map_comp, map_succ⟩ := int_chain U u
  let A : ℤ ⥤ C := {
    obj := U
    map := fun h => map _ _ (leOfHom h)
    map_id := map_id
    map_comp := fun h j => map_comp _ _ _ (leOfHom h) (leOfHom j) }
  let w : A ⟶ X := {
    app := p
    naturality := fun i j h => int_chain_naturality (F := A) (G := X) p
      (fun l => (congrArg (· ≫ p (l + 1)) (map_succ l)).trans (hu l)) h }
  refine ⟨A, w, ?_, hcof, ?_⟩
  · intro i
    change M.str.W (p i)
    cases i with
    | ofNat n => exact (ht n).2
    | negSucc n =>
      exact (MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (P := M.str.Fib ⊓ M.str.W) (IsPullback.of_hasPullback (g n) (T 0).2).flip (ht 0)).2
  · intro n
    change M.str.Cof (map (n : ℤ) ((n : ℤ) + 1) _)
    rw [map_succ]
    exact hc ((T n).2 ≫ x n)

/-- Lemma 3.3, dual part. For `Y ∈ M^ℤ` there is a weak equivalence `Y → Ỹ` with `Ỹ`
pointwise fibrant and with fibrations `Ỹ(i) → Ỹ(i + 1)` for `i < 0`. -/
theorem lemma3_3_dual (M : ScoccolaPhd.ModelCategory C) (Y : ℤ ⥤ C) :
    ∃ (Y' : ℤ ⥤ C) (w : Y ⟶ Y'), projW M.str.W ℤ w ∧
      (∀ i : ℤ, IsFibrantObj M.str.Fib (Y'.obj i)) ∧
      ∀ i : ℤ, i < 0 → M.str.Fib (Y'.map (homOfLE (show i ≤ i + 1 by omega))) := by
  let : HasLimits C := M.hasLimits
  let : HasColimits C := M.hasColimits
  let R := M.str.wfs₂
  have hc {A B : C} (f : A ⟶ B) : (M.str.Cof ⊓ M.str.W) (R.ι.app (Arrow.mk f)) := by
    rw [← M.str.wfs₂_L]
    exact R.ι_mem _
  have hp {A B : C} (f : A ⟶ B) : M.str.Fib (R.π.app (Arrow.mk f)) := by
    rw [← M.str.wfs₂_R]
    exact R.π_mem _
  have heTC : M.str.Cof ⊓ M.str.W = M.str.Fib.llp := by
    rw [← M.str.wfs₂_L, ← M.str.wfs₂_R, M.str.wfs₂.L_eq]
  have heF : M.str.Fib = (M.str.Cof ⊓ M.str.W).rlp := by
    rw [← M.str.wfs₂_R, ← M.str.wfs₂_L, M.str.wfs₂.R_eq]
  have : (M.str.Cof ⊓ M.str.W).IsStableUnderCobaseChange := heTC ▸
    inferInstanceAs (M.str.Fib.llp.IsStableUnderCobaseChange)
  have : (M.str.Cof ⊓ M.str.W).IsStableUnderComposition := heTC ▸
    inferInstanceAs (M.str.Fib.llp.IsStableUnderComposition)
  have : M.str.Fib.IsStableUnderComposition := heF ▸
    inferInstanceAs ((M.str.Cof ⊓ M.str.W).rlp.IsStableUnderComposition)
  let d (n : ℕ) : ℤ := -↑n
  let ym (n : ℕ) : Y.obj (d (n + 1)) ⟶ Y.obj (d n) := Y.map (homOfLE (by dsimp [d]; omega))
  let T (n : ℕ) : Σ A : C, Y.obj (d n) ⟶ A := Nat.rec
    ⟨R.mid.obj (Arrow.mk (terminal.from (Y.obj 0))), R.ι.app (Arrow.mk (terminal.from (Y.obj 0)))⟩
    (fun n t => ⟨R.mid.obj (Arrow.mk (ym n ≫ t.2)), R.ι.app (Arrow.mk (ym n ≫ t.2))⟩) n
  let f (n : ℕ) : (T (n + 1)).1 ⟶ (T n).1 := R.π.app (Arrow.mk (ym n ≫ (T n).2))
  have hf (n : ℕ) : (T (n+1)).2 ≫ f n = ym n ≫ (T n).2 := R.fac _
  have ht (n : ℕ) : (M.str.Cof ⊓ M.str.W) (T n).2 := by
    cases n with
    | zero => exact hc _
    | succ n => exact hc _
  have htf (n : ℕ) : IsFibrantObj M.str.Fib (T n).1 := by
    induction n with
    | zero =>
      intro I hI
      have hh := hp (terminal.from (Y.obj 0))
      let e := terminalIsTerminal.uniqueUpToIso hI
      have he : M.str.Fib e.hom := by
        rw [heF]
        exact MorphismProperty.rlp_of_isIso _ e.hom
      have heq : hI.from (T 0).1 = R.π.app (Arrow.mk (terminal.from (Y.obj 0))) ≫ e.hom :=
        hI.hom_ext _ _
      rw [heq]
      exact M.str.Fib.comp_mem _ _ hh he
    | succ n ih =>
      intro I hI
      have hh := M.str.Fib.comp_mem _ _ (hp (ym n ≫ (T n).2)) (ih I hI)
      convert hh using 1
      exact hI.hom_ext _ _
  let yp (n : ℕ) : Y.obj (n : ℤ) ⟶ Y.obj ((n+1 : ℕ) : ℤ) := Y.map (homOfLE (by omega))
  let B (n : ℕ) (t : Σ A : C, Y.obj (n : ℤ) ⟶ A) := pushout (yp n) t.2
  let J (n : ℕ) (t : Σ A : C, Y.obj (n : ℤ) ⟶ A) :=
    R.ι.app (Arrow.mk (terminal.from (B n t)))
  let S (n : ℕ) : Σ A : C, Y.obj (n : ℤ) ⟶ A := Nat.rec (T 0)
    (fun n t => ⟨R.mid.obj (Arrow.mk (terminal.from (B n t))), pushout.inl (yp n) t.2 ≫ J n t⟩) n
  let g (n : ℕ) : (S n).1 ⟶ (S (n + 1)).1 := pushout.inr (yp n) (S n).2 ≫ J n (S n)
  have hg (n : ℕ) : (S n).2 ≫ g n = yp n ≫ (S (n+1)).2 := by
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ J n (S n)) pushout.condition.symm).trans (Category.assoc _ _ _))
  have hsw (n : ℕ) : (M.str.Cof ⊓ M.str.W) (S n).2 := by
    induction n with
    | zero => exact ht 0
    | succ n ih =>
      exact (M.str.Cof ⊓ M.str.W).comp_mem _ _
        (MorphismProperty.IsStableUnderCobaseChange.of_isPushout
          (P := M.str.Cof ⊓ M.str.W) (IsPushout.of_hasPushout (yp n) (S n).2) ih)
        (hc (terminal.from (B n (S n))))
  have hsf (n : ℕ) : IsFibrantObj M.str.Fib (S n).1 := by
    cases n with
    | zero => exact htf 0
    | succ n =>
      intro I hI
      have hh := hp (terminal.from (B n (S n)))
      let e := terminalIsTerminal.uniqueUpToIso hI
      have he : M.str.Fib e.hom := by
        rw [heF]
        exact MorphismProperty.rlp_of_isIso _ e.hom
      have heq : hI.from (S (n+1)).1 = R.π.app (Arrow.mk (terminal.from (B n (S n)))) ≫ e.hom :=
        hI.hom_ext _ _
      rw [heq]
      exact M.str.Fib.comp_mem _ _ hh he
  let U : ℤ → C := fun i => match i with
    | .ofNat n => (S n).1
    | .negSucc n => (T (n + 1)).1
  let p (i : ℤ) : Y.obj i ⟶ U i := match i with
    | .ofNat n => (S n).2
    | .negSucc n => (T (n+1)).2
  let u (i : ℤ) : U i ⟶ U (i + 1) := match i with
    | .ofNat n => g n
    | .negSucc 0 => f 0
    | .negSucc (n+1) => f (n+1)
  have hu (i : ℤ) : Y.map (homOfLE (show i ≤ i + 1 by omega)) ≫ p (i + 1) = p i ≫ u i := by
    cases i with
    | ofNat n => exact (hg n).symm
    | negSucc n =>
      cases n with
      | zero => exact (hf 0).symm
      | succ n => exact (hf (n+1)).symm
  obtain ⟨map, map_id, map_comp, map_succ⟩ := int_chain U u
  let A : ℤ ⥤ C := {
    obj := U
    map := fun h => map _ _ (leOfHom h)
    map_id := map_id
    map_comp := fun h j => map_comp _ _ _ (leOfHom h) (leOfHom j) }
  let w : Y ⟶ A := {
    app := p
    naturality := fun i j h => int_chain_naturality (F := Y) (G := A) p
      (fun l => (hu l).trans (congrArg (p l ≫ ·) (map_succ l).symm)) h }
  refine ⟨A, w, ?_, ?_, ?_⟩
  · intro i
    change M.str.W (p i)
    cases i with
    | ofNat n => exact (hsw n).2
    | negSucc n => exact (ht (n+1)).2
  · intro i
    cases i with
    | ofNat n => exact hsf n
    | negSucc n => exact htf (n+1)
  · intro i hi
    change M.str.Fib (map i (i + 1) _)
    rw [map_succ]
    cases i with
    | ofNat n => exact False.elim ((not_lt_of_ge (Int.natCast_nonneg n)) hi)
    | negSucc n =>
      cases n with
      | zero => exact hp _
      | succ n => exact hp _

private theorem mathlibWfs (M : ScoccolaPhd.ModelCategory C) :
    M.str.Cof.IsWeakFactorizationSystem (M.str.Fib ⊓ M.str.W) ∧
    (M.str.Cof ⊓ M.str.W).IsWeakFactorizationSystem M.str.Fib := by
  have make (R : ScoccolaPhd.FunctorialWFS C) : R.L.IsWeakFactorizationSystem R.R := by
    refine ⟨R.R_eq.symm, R.L_eq.symm, ⟨fun f => ⟨{
      Z := R.mid.obj (Arrow.mk f)
      i := R.ι.app (Arrow.mk f)
      p := R.π.app (Arrow.mk f)
      fac := R.fac _
      hi := R.ι_mem _
      hp := R.π_mem _ }⟩⟩⟩
  constructor
  · rw [← M.str.wfs₁_L, ← M.str.wfs₁_R]
    exact make _
  · rw [← M.str.wfs₂_L, ← M.str.wfs₂_R]
    exact make _

open HomotopicalAlgebra in
private theorem chain_essSurj (M : ScoccolaPhd.ModelCategory C) (T : ℤ ⥤ M.str.W.Localization) :
    ∃ D : ℤ ⥤ C, Nonempty (D ⋙ M.str.W.Q ≅ T) := by
  let : HasLimits C := M.hasLimits
  let : HasColimits C := M.hasColimits
  let : CategoryWithWeakEquivalences C := ⟨M.str.W⟩
  let : CategoryWithCofibrations C := ⟨M.str.Cof⟩
  let : CategoryWithFibrations C := ⟨M.str.Fib⟩
  let : (weakEquivalences C).HasTwoOutOfThreeProperty := M.str.twoOutOfThree
  let : (cofibrations C).IsWeakFactorizationSystem (trivialFibrations C) := (mathlibWfs M).1
  let : (trivialCofibrations C).IsWeakFactorizationSystem (fibrations C) := (mathlibWfs M).2
  let : HomotopicalAlgebra.ModelCategory C := HomotopicalAlgebra.ModelCategory.mk' C
  let L := (weakEquivalences C).Q
  let X (i : ℤ) := (Localization.Construction.objEquiv M.str.W).symm (T.obj i)
  have hx (i : ℤ) : M.str.W.Q.obj (X i) = T.obj i :=
    (Localization.Construction.objEquiv M.str.W).apply_symm_apply _
  have rep (i : ℤ) : ∃ U : C, IsCofibrant U ∧ IsFibrant U ∧
      Nonempty (M.str.W.Q.obj U ≅ T.obj i) := by
    obtain ⟨A, _, p, _, _⟩ := CofibrantObject.HoCat.exists_resolution (X i)
    obtain ⟨B, j, _, hj, hB⟩ : ∃ (B : C) (j : A ⟶ B), Cofibration j ∧ WeakEquivalence j ∧
        IsFibrant B :=
      ⟨_, FibrantObject.HoCat.iResolutionObj A, inferInstance, inferInstance, inferInstance⟩
    have : IsIso (M.str.W.Q.map p) := M.str.W.Q_inverts p (mem_weakEquivalences p)
    have : IsIso (M.str.W.Q.map j) := M.str.W.Q_inverts j (mem_weakEquivalences j)
    exact ⟨B, isCofibrant_of_cofibration j, hB,
      ⟨(asIso (M.str.W.Q.map j)).symm.trans ((asIso (M.str.W.Q.map p)).trans (eqToIso (hx i)))⟩⟩
  choose U hc hf e using rep
  let I (i : ℤ) := (e i).some
  let edge (i : ℤ) := homOfLE (show i ≤ i + 1 by omega)
  have lift (i : ℤ) : ∃ f : U i ⟶ U (i + 1),
      M.str.W.Q.map f = (I i).hom ≫ T.map (edge i) ≫ (I (i + 1)).inv := by
    let := hc i
    let := hf (i + 1)
    exact map_surjective_of_isLocalization L (U i) (U (i+1)) _
  choose f h using lift
  obtain ⟨map, mid, mcomp, msucc⟩ := int_chain U f
  let D : ℤ ⥤ C := ⟨U, fun a => map _ _ (leOfHom a), mid,
    fun a b => mcomp _ _ _ (leOfHom a) (leOfHom b)⟩
  refine ⟨D, ⟨NatIso.ofComponents I (fun {_ _} v => int_chain_naturality (F := D ⋙ M.str.W.Q)
    (G := T) (fun i => (I i).hom) (fun i => ?_) v)⟩⟩
  change M.str.W.Q.map (map i (i + 1) _) ≫ (I (i + 1)).hom = _
  rw [msucc, h]
  simp [Category.assoc, edge]

open HomotopicalAlgebra in
private theorem chain_cofibrant (M : ScoccolaPhd.ModelCategory C) (X : ℤ ⥤ C) :
    ∃ (D : ℤ ⥤ C) (p : D ⟶ X), (∀ i, M.str.W (p.app i)) ∧
      (∀ i, IsCofibrantObj M.str.Cof (D.obj i)) ∧
      ∀ n : ℕ, M.str.Cof (D.map (homOfLE (show (n : ℤ) ≤ (n : ℤ) + 1 by omega))) := by
  let : HasLimits C := M.hasLimits
  let : HasColimits C := M.hasColimits
  let : CategoryWithWeakEquivalences C := ⟨M.str.W⟩
  let : CategoryWithCofibrations C := ⟨M.str.Cof⟩
  let : CategoryWithFibrations C := ⟨M.str.Fib⟩
  let : (weakEquivalences C).HasTwoOutOfThreeProperty := M.str.twoOutOfThree
  let : (cofibrations C).IsWeakFactorizationSystem (trivialFibrations C) := (mathlibWfs M).1
  let : (trivialCofibrations C).IsWeakFactorizationSystem (fibrations C) := (mathlibWfs M).2
  let : HomotopicalAlgebra.ModelCategory C := HomotopicalAlgebra.ModelCategory.mk' C
  obtain ⟨Y, q, hq, hc, hs⟩ := lemma3_3 M X
  let Z : ℤ → C := fun i => match i with
    | .ofNat n => Y.obj (n : ℤ)
    | .negSucc n => CofibrantObject.HoCat.resolutionObj (Y.obj (.negSucc n))
  let r (i : ℤ) : Z i ⟶ Y.obj i := match i with
    | .ofNat n => 𝟙 _
    | .negSucc n => CofibrantObject.HoCat.pResolutionObj (Y.obj (.negSucc n))
  let edge (i : ℤ) := Y.map (homOfLE (show i ≤ i + 1 by omega))
  let z (i : ℤ) : Z i ⟶ Z (i + 1) := match i with
    | .ofNat n => edge (.ofNat n)
    | .negSucc 0 => r (.negSucc 0) ≫ edge (.negSucc 0)
    | .negSucc (n+1) => CofibrantObject.HoCat.resolutionMap (edge (.negSucc (n+1)))
  have hz (i : ℤ) : z i ≫ r (i+1) = r i ≫ edge i := by
    cases i with
    | ofNat n => change edge (.ofNat n) ≫ 𝟙 _ = 𝟙 _ ≫ edge (.ofNat n); simp
    | negSucc n =>
      cases n with
      | zero => change (r (.negSucc 0) ≫ edge (.negSucc 0)) ≫ 𝟙 _ = _; simp
      | succ n => exact CofibrantObject.HoCat.resolutionMap_fac _
  obtain ⟨map, mid, mcomp, msucc⟩ := int_chain Z z
  let D : ℤ ⥤ C := ⟨Z, fun a => map _ _ (leOfHom a), mid,
    fun a b => mcomp _ _ _ (leOfHom a) (leOfHom b)⟩
  let v : D ⟶ Y := ⟨r, fun {_ _} e => int_chain_naturality (F := D) (G := Y) r
    (fun i => (congrArg (· ≫ r (i+1)) (msucc i)).trans (hz i)) e⟩
  let := M.str.twoOutOfThree
  refine ⟨D, v ≫ q, fun i => M.str.W.comp_mem _ _ ?_ (hq i), ?_, ?_⟩
  · change M.str.W (r i)
    cases i with
    | ofNat n => exact (weakEquivalences C).id_mem (Y.obj (n : ℤ))
    | negSucc n => exact mem_weakEquivalences (CofibrantObject.HoCat.pResolutionObj (Y.obj (.negSucc n)))
  · intro i
    cases i with
    | ofNat n => exact hc n
    | negSucc n =>
      intro I hI
      exact ((isCofibrant_iff_of_isInitial (hI.to _) hI).mp
        (inferInstanceAs (IsCofibrant (CofibrantObject.HoCat.resolutionObj (Y.obj (.negSucc n)))))).1
  · intro n
    change M.str.Cof (map (n : ℤ) ((n : ℤ) + 1) _)
    rw [msucc]
    exact hs n

private theorem chain_choose {S : ℤ → Type*}
    (start : S 0) (succ : ∀ i : ℕ, S (i : ℤ) → S ((i : ℤ) + 1))
    (pred : ∀ i : ℕ, S (Int.negSucc i + 1) → S (Int.negSucc i))
    (R : ∀ i : ℤ, S i → S (i+1) → Prop)
    (hs : ∀ (i : ℕ) s, R (i : ℤ) s (succ i s))
    (hp : ∀ i s, R (Int.negSucc i) (pred i s) s) :
    ∃ s : ∀ i, S i, ∀ i, R i (s i) (s (i+1)) := by
  let pos (n : ℕ) : S (n : ℤ) := Nat.rec start succ n
  let neg (n : ℕ) : S (Int.negSucc n) := Nat.rec (pred 0 start) (fun n a => pred (n+1) a) n
  let s (i : ℤ) : S i := match i with
    | .ofNat n => pos n
    | .negSucc n => neg n
  refine ⟨s, fun i => ?_⟩
  cases i with
  | ofNat n => exact hs n (pos n)
  | negSucc n =>
    cases n with
    | zero => exact hp 0 start
    | succ n => exact hp (n+1) (neg n)

open HomotopicalAlgebra in
private theorem chain_rectify [HomotopicalAlgebra.ModelCategory C] (X Y : ℤ ⥤ C)
    (hc : ∀ i, IsCofibrant (X.obj i)) (hf : ∀ i, IsFibrant (Y.obj i))
    (hx : ∀ n : ℕ, Cofibration (X.map (homOfLE (show (n : ℤ) ≤ (n : ℤ) + 1 by omega))))
    (hy : ∀ i : ℤ, i < 0 → Fibration (Y.map (homOfLE (show i ≤ i + 1 by omega))))
    (α : X ⋙ (weakEquivalences C).Q ⟶ Y ⋙ (weakEquivalences C).Q) :
    ∃ f : X ⟶ Y, Functor.whiskerRight f (weakEquivalences C).Q = α := by
  let L := (weakEquivalences C).Q
  let edge (i : ℤ) := homOfLE (show i ≤ i + 1 by omega)
  let S (i : ℤ) := {f : X.obj i ⟶ Y.obj i // L.map f = α.app i}
  let R (i : ℤ) (a : S i) (b : S (i + 1)) : Prop := X.map (edge i) ≫ b.val = a.val ≫ Y.map (edge i)
  have rep (i : ℤ) : Nonempty (S i) := by
    let := hc i
    let := hf i
    obtain ⟨f, h⟩ := map_surjective_of_isLocalization L (X.obj i) (Y.obj i) (α.app i)
    exact ⟨⟨f, h⟩⟩
  have mapEq (i : ℤ) (a : S i) (b : S (i+1)) :
      L.map (X.map (edge i) ≫ b.val) = L.map (a.val ≫ Y.map (edge i)) := by
    rw [L.map_comp, L.map_comp, a.property, b.property]
    exact α.naturality (edge i)
  have succ (n : ℕ) (a : S (n : ℤ)) : ∃ b, R (n : ℤ) a b := by
    let i : ℤ := n
    let := hc i
    let := hf (i+1)
    let : Cofibration (X.map (edge i)) := hx n
    let b := (rep (i+1)).some
    have h := (RightHomotopyRel.iff_map_eq L (X.obj i) (Y.obj (i+1))).mpr (mapEq i a b)
    obtain ⟨P, _, ⟨H⟩⟩ := h.exists_good_pathObject
    obtain ⟨b', H', h'⟩ := H.homotopy_extension (X.map (edge i)) b.val rfl
    let := hc (i+1)
    refine ⟨⟨b', ((RightHomotopyRel.iff_map_eq L (X.obj (i+1)) (Y.obj (i+1))).mp
      H'.rightHomotopyRel).symm.trans b.property⟩, ?_⟩
    dsimp [R]
    rw [← H'.h₁, ← Category.assoc, h', H.h₁]
  have pred (n : ℕ) (b : S (Int.negSucc n + 1)) : ∃ a, R (Int.negSucc n) a b := by
    let i := Int.negSucc n
    let := hc i
    let := hf (i+1)
    let : Fibration (Y.map (edge i)) := hy i (by dsimp [i]; omega)
    let a := (rep i).some
    have h := (LeftHomotopyRel.iff_map_eq L (X.obj i) (Y.obj (i+1))).mpr (mapEq i a b).symm
    obtain ⟨P, _, ⟨H⟩⟩ := h.exists_good_cylinder
    obtain ⟨a', H', h'⟩ := H.covering_homotopy (Y.map (edge i)) a.val rfl
    let := hf i
    refine ⟨⟨a', ((LeftHomotopyRel.iff_map_eq L (X.obj i) (Y.obj i)).mp
      H'.leftHomotopyRel).symm.trans a.property⟩, ?_⟩
    dsimp [R]
    rw [← H'.h₁, Category.assoc, h', H.h₁]
  obtain ⟨f, hn⟩ := chain_choose (rep 0).some (fun n a => (succ n a).choose)
    (fun n b => (pred n b).choose) R (fun n a => (succ n a).choose_spec)
    (fun n b => (pred n b).choose_spec)
  let F : X ⟶ Y := ⟨fun i => (f i).val, fun {_ _} e =>
    int_chain_naturality (F := X) (G := Y) (fun i => (f i).val) hn e⟩
  exact ⟨F, NatTrans.ext (funext fun i => (f i).property)⟩

open HomotopicalAlgebra in
private theorem chain_rectify_replacement (M : ScoccolaPhd.ModelCategory C) (X Y : ℤ ⥤ C)
    (α : X ⋙ M.str.W.Q ⟶ Y ⋙ M.str.W.Q) :
    ∃ (A B : ℤ ⥤ C) (p : A ⟶ X) (q : Y ⟶ B) (f : A ⟶ B),
      projW M.str.W ℤ p ∧ projW M.str.W ℤ q ∧
      Functor.whiskerRight f M.str.W.Q = Functor.whiskerRight p M.str.W.Q ≫ α ≫
        Functor.whiskerRight q M.str.W.Q := by
  let : HasLimits C := M.hasLimits
  let : HasColimits C := M.hasColimits
  let : CategoryWithWeakEquivalences C := ⟨M.str.W⟩
  let : CategoryWithCofibrations C := ⟨M.str.Cof⟩
  let : CategoryWithFibrations C := ⟨M.str.Fib⟩
  let : (weakEquivalences C).HasTwoOutOfThreeProperty := M.str.twoOutOfThree
  let : (cofibrations C).IsWeakFactorizationSystem (trivialFibrations C) := (mathlibWfs M).1
  let : (trivialCofibrations C).IsWeakFactorizationSystem (fibrations C) := (mathlibWfs M).2
  let : HomotopicalAlgebra.ModelCategory C := HomotopicalAlgebra.ModelCategory.mk' C
  obtain ⟨A, p, hp, hAc, hA⟩ := chain_cofibrant M X
  obtain ⟨B, q, hq, hBf, hB⟩ := lemma3_3_dual M Y
  have hf (i : ℤ) : IsFibrant (B.obj i) := (isFibrant_iff _).mpr ⟨hBf i _ terminalIsTerminal⟩
  have hc (i : ℤ) : IsCofibrant (A.obj i) := (isCofibrant_iff _).mpr ⟨hAc i _ initialIsInitial⟩
  obtain ⟨f, h⟩ := chain_rectify A B hc hf (fun n => ⟨hA n⟩) (fun i hi => ⟨hB i hi⟩)
    (Functor.whiskerRight p M.str.W.Q ≫ α ≫ Functor.whiskerRight q M.str.W.Q)
  exact ⟨A, B, p, q, f, hp, hq, h⟩

open HomotopicalAlgebra in
private theorem weak_of_localized_iso [HomotopicalAlgebra.ModelCategory C] {X Y : C} (f : X ⟶ Y)
    (hf : IsIso ((weakEquivalences C).Q.map f)) : WeakEquivalence f := by
  let L := (weakEquivalences C).Q
  have aux {A B : C} [IsCofibrant A] [IsCofibrant B] [IsFibrant A] [IsFibrant B]
      (g : A ⟶ B) (hg : IsIso (L.map g)) : WeakEquivalence g := by
    obtain ⟨Z, i, p, eq, hi, hp⟩ := MorphismProperty.factorizationData (cofibrations C) (trivialFibrations C) g
    have : Cofibration i := ⟨hi⟩
    have : Fibration p := ⟨hp.1⟩
    have : WeakEquivalence p := ⟨hp.2⟩
    have : IsCofibrant Z := isCofibrant_of_cofibration i
    have : IsFibrant Z := isFibrant_of_fibration p
    have : IsIso (L.map p) := (weakEquivalences C).Q_inverts p hp.2
    have : IsIso (L.map i ≫ L.map p) := by rw [← L.map_comp, eq]; exact hg
    have : IsIso (L.map i) := IsIso.of_isIso_comp_right (L.map i) (L.map p)
    obtain ⟨r, hr⟩ := map_surjective_of_isLocalization L Z A (inv (L.map i))
    have hh : L.map (i ≫ r) = L.map (𝟙 A) := by simp [L.map_comp, hr]
    have h := (RightHomotopyRel.iff_map_eq L A A).mpr hh
    obtain ⟨P, _, ⟨H⟩⟩ := h.exists_good_pathObject
    obtain ⟨s, H', hs⟩ := H.homotopy_extension i r rfl
    have his : i ≫ s = 𝟙 A := by rw [← H'.h₁, ← Category.assoc, hs, H.h₁]
    have hsi : L.map (s ≫ i) = L.map (𝟙 Z) := by
      rw [L.map_comp, ← (RightHomotopyRel.iff_map_eq L Z A).mp H'.rightHomotopyRel, hr]
      simp
    obtain ⟨_, ⟨K⟩⟩ := (RightHomotopyRel.iff_map_eq L Z Z).mpr hsi
    have hw : WeakEquivalence (s ≫ i) := K.weakEquivalence_iff.mpr inferInstance
    have hret : RetractArrow i (s ≫ i) := {
      i := Arrow.homMk i (𝟙 _) (by simp [← Category.assoc, his])
      r := Arrow.homMk s (𝟙 _) (by simp)
      retract := by ext <;> simp [his] }
    have : WeakEquivalence i := ⟨MorphismProperty.of_retract hret (mem_weakEquivalences (s ≫ i))⟩
    rw [← eq]
    infer_instance
  let Q := CofibrantObject.HoCat.resolutionMap f
  let R := FibrantObject.HoCat.resolutionMap Q
  let pX := CofibrantObject.HoCat.pResolutionObj X
  let pY := CofibrantObject.HoCat.pResolutionObj Y
  let iX := FibrantObject.HoCat.iResolutionObj (CofibrantObject.HoCat.resolutionObj X)
  let iY := FibrantObject.HoCat.iResolutionObj (CofibrantObject.HoCat.resolutionObj Y)
  have : IsIso (L.map pX) := (weakEquivalences C).Q_inverts _ (mem_weakEquivalences pX)
  have : IsIso (L.map pY) := (weakEquivalences C).Q_inverts _ (mem_weakEquivalences pY)
  have : IsIso (L.map iX) := (weakEquivalences C).Q_inverts _ (mem_weakEquivalences iX)
  have : IsIso (L.map iY) := (weakEquivalences C).Q_inverts _ (mem_weakEquivalences iY)
  have hQ : IsIso (L.map Q ≫ L.map pY) := by
    rw [← L.map_comp, show Q ≫ pY = pX ≫ f from CofibrantObject.HoCat.resolutionMap_fac f, L.map_comp]
    exact inferInstanceAs (IsIso (L.map pX ≫ L.map f))
  have : IsIso (L.map Q) := IsIso.of_isIso_comp_right (L.map Q) (L.map pY)
  have hR : IsIso (L.map iX ≫ L.map R) := by
    rw [← L.map_comp, show iX ≫ R = Q ≫ iY from FibrantObject.HoCat.resolutionMap_fac Q, L.map_comp]
    infer_instance
  have : IsCofibrant (FibrantObject.HoCat.resolutionObj (CofibrantObject.HoCat.resolutionObj X)) :=
    isCofibrant_of_cofibration iX
  have : IsCofibrant (FibrantObject.HoCat.resolutionObj (CofibrantObject.HoCat.resolutionObj Y)) :=
    isCofibrant_of_cofibration iY
  have : WeakEquivalence R := aux R (IsIso.of_isIso_comp_left (L.map iX) (L.map R))
  exact (CofibrantObject.HoCat.weakEquivalence_resolutionMap_iff f).1
    ((FibrantObject.HoCat.weakEquivalence_resolutionMap_iff Q).1 (show WeakEquivalence R from inferInstance))

open HomotopicalAlgebra in
private theorem model_weak_of_localized_iso (M : ScoccolaPhd.ModelCategory C) {X Y : C} (f : X ⟶ Y)
    (hf : IsIso (M.str.W.Q.map f)) : M.str.W f := by
  let : HasLimits C := M.hasLimits
  let : HasColimits C := M.hasColimits
  let : CategoryWithWeakEquivalences C := ⟨M.str.W⟩
  let : CategoryWithCofibrations C := ⟨M.str.Cof⟩
  let : CategoryWithFibrations C := ⟨M.str.Fib⟩
  let : (weakEquivalences C).HasTwoOutOfThreeProperty := M.str.twoOutOfThree
  let : (cofibrations C).IsWeakFactorizationSystem (trivialFibrations C) := (mathlibWfs M).1
  let : (trivialCofibrations C).IsWeakFactorizationSystem (fibrations C) := (mathlibWfs M).2
  let : HomotopicalAlgebra.ModelCategory C := HomotopicalAlgebra.ModelCategory.mk' C
  exact (weak_of_localized_iso f hf).1

private theorem chain_localized_fraction (M : ScoccolaPhd.ModelCategory C) {X Y : ℤ ⥤ C}
    (φ : (projW M.str.W ℤ).Q.obj X ⟶ (projW M.str.W ℤ).Q.obj Y) :
    ∃ (U V T : ℤ ⥤ C) (x : X ⟶ U) (y : Y ⟶ V) (s : T ⟶ U) (t : T ⟶ V),
      ∃ (hx : projW M.str.W ℤ x) (_ : projW M.str.W ℤ y) (_ : projW M.str.W ℤ s),
      (projW M.str.W ℤ).Q.map s ≫ (Localization.isoOfHom (projW M.str.W ℤ).Q _ x hx).inv ≫
        φ ≫ (projW M.str.W ℤ).Q.map y = (projW M.str.W ℤ).Q.map t := by
  let E := ℤ ⥤ C
  let : HasLimits C := M.hasLimits
  let := M.str.twoOutOfThree
  let W := projW M.str.W ℤ
  let L := W.Q
  let N := M.str.wfs₂
  let TF := M.str.Fib ⊓ M.str.W
  have hFib : M.str.Fib = (M.str.Cof ⊓ M.str.W).rlp := by
    rw [← M.str.wfs₂_L, ← M.str.wfs₂_R, M.str.wfs₂.R_eq]
  have hTF : TF = M.str.Cof.rlp := by
    dsimp [TF]
    rw [← M.str.wfs₁_R, M.str.wfs₁.R_eq, M.str.wfs₁_L]
  have : M.str.Fib.IsStableUnderBaseChange := hFib ▸ inferInstanceAs ((M.str.Cof ⊓ M.str.W).rlp.IsStableUnderBaseChange)
  have : M.str.Fib.IsStableUnderComposition := hFib ▸ inferInstanceAs ((M.str.Cof ⊓ M.str.W).rlp.IsStableUnderComposition)
  have : TF.IsStableUnderBaseChange := hTF ▸ inferInstanceAs (M.str.Cof.rlp.IsStableUnderBaseChange)
  have : TF.ContainsIdentities := hTF ▸ inferInstanceAs (M.str.Cof.rlp.ContainsIdentities)
  have : TF.IsStableUnderComposition := hTF ▸ inferInstanceAs (M.str.Cof.rlp.IsStableUnderComposition)
  let K : C ⥤ Arrow C := {
    obj := fun A => Arrow.mk (terminal.from A)
    map := fun f => Arrow.homMk f (𝟙 _) (by simp)
    map_id := fun A => by apply Arrow.hom_ext <;> rfl
    map_comp := fun f g => by apply Arrow.hom_ext <;> simp }
  let F := K ⋙ N.mid
  let η₀ : 𝟭 C ⟶ F := Functor.whiskerLeft K N.ι
  let R := (Functor.whiskeringRight ℤ C C).obj F
  let η (A : E) : A ⟶ R.obj A := Functor.whiskerLeft A η₀
  have hι (g : Arrow C) : M.str.W (N.ι.app g) := by
    have h := N.ι_mem g
    rw [show N.L = M.str.Cof ⊓ M.str.W from M.str.wfs₂_L] at h
    exact h.2
  have hπ (g : Arrow C) : M.str.Fib (N.π.app g) := by
    rw [← M.str.wfs₂_R]
    exact N.π_mem _
  have hη (A : E) : W (η A) := fun i => hι (K.obj (A.obj i))
  have hwR {A B : E} (g : A ⟶ B) (hg : W g) : W (R.map g) := by
    intro i
    refine M.str.W.of_precomp (η₀.app (A.obj i)) _ (hη A i) ?_
    erw [← η₀.naturality (g.app i)]
    exact M.str.W.comp_mem _ _ (hg i) (hη B i)
  have nη {A B : E} (g : A ⟶ B) : g ≫ η B = η A ≫ R.map g := by
    apply NatTrans.ext
    funext i
    exact η₀.naturality (g.app i)
  have nηL {A B : E} (g : A ⟶ B) : L.map g ≫ L.map (η B) = L.map (η A) ≫ L.map (R.map g) := by
    rw [← L.map_comp, ← L.map_comp, nη]
  have hRF (A : E) (i : ℤ) : M.str.Fib (terminal.from ((R.obj A).obj i)) := by
    have h : N.π.app (K.obj (A.obj i)) = terminal.from ((R.obj A).obj i) :=
      terminalIsTerminal.hom_ext _ _
    exact h ▸ hπ (K.obj (A.obj i))
  let TF' (A B : E) (g : A ⟶ B) := ∀ i, TF (g.app i)
  have rev {A B : E} (w : A ⟶ B) (hw : W w) :
      ∃ (T : E) (a : T ⟶ R.obj B) (b : T ⟶ R.obj A), TF' _ _ a ∧
        L.map b ≫ L.map (R.map w) = L.map a := by
    let V := R.obj A
    let U := R.obj B
    let u := R.map w
    let f := prod.lift (𝟙 V) u
    let G : ℤ ⥤ Arrow C := {
      obj := fun i => Arrow.mk (f.app i)
      map := fun g => Arrow.homMk (V.map g) ((V ⨯ U).map g) (f.naturality g)
      map_id := fun i => by
        apply Arrow.hom_ext
        · exact V.map_id i
        · exact (V ⨯ U).map_id i
      map_comp := fun g k => by
        apply Arrow.hom_ext
        · exact V.map_comp g k
        · exact (V ⨯ U).map_comp g k }
    let T := G ⋙ N.mid
    let j : V ⟶ T := Functor.whiskerLeft G N.ι
    let p : T ⟶ V ⨯ U := Functor.whiskerLeft G N.π
    have fac : j ≫ p = f := NatTrans.ext (funext fun i => N.fac (G.obj i))
    have hj : W j := fun i => hι (G.obj i)
    have ej : IsIso (L.map j) := W.Q_inverts j hj
    let a : T ⟶ U := p ≫ prod.snd
    let b : T ⟶ V := p ≫ prod.fst
    have ea : j ≫ a = u := by rw [← Category.assoc, fac, prod.lift_snd]
    have eb : j ≫ b = 𝟙 V := by rw [← Category.assoc, fac, prod.lift_fst]
    refine ⟨T, a, b, fun i => ⟨?_, ?_⟩, ?_⟩
    · have pb := (IsPullback.of_hasBinaryProduct' V U).map ((evaluation ℤ C).obj i)
      have hV : M.str.Fib ((terminal.from V).app i) := by
        let e := PreservesTerminal.iso ((evaluation ℤ C).obj i)
        apply (M.str.Fib.cancel_right_of_respectsIso _ e.hom).mp
        exact (terminalIsTerminal.hom_ext ((terminal.from V).app i ≫ e.hom) _).symm ▸ hRF A i
      exact M.str.Fib.comp_mem _ _ (hπ (G.obj i)) (M.str.Fib.of_isPullback pb hV)
    · apply M.str.W.of_precomp (j.app i) _ (hj i)
      change M.str.W ((j ≫ a).app i)
      rw [ea]
      exact hwR w hw i
    · apply (cancel_epi (L.map j)).mp
      calc
        L.map j ≫ (L.map b ≫ L.map (R.map w)) = L.map ((j ≫ b) ≫ u) := by
          simp only [L.map_comp, Category.assoc]
          rfl
        _ = L.map (j ≫ a) := by rw [eb, Category.id_comp, ea]
        _ = _ := L.map_comp j a
  let P (g : StructuredArrow (L.obj X) L) : Prop :=
    ∃ (T : E) (s : T ⟶ R.obj X) (t : T ⟶ R.obj g.right), TF' _ _ s ∧
      L.map s ≫ (Localization.isoOfHom L W (η X) (hη X)).inv ≫ g.hom ≫ L.map (η g.right) = L.map t
  suffices H : P (StructuredArrow.mk φ) by
    obtain ⟨T, s, t, hs, h⟩ := H
    exact ⟨R.obj X, R.obj Y, T, η X, η Y, s, t, hη X, hη Y, fun i => (hs i).2, h⟩
  apply Localization.induction_structuredArrow L W P
  · refine ⟨R.obj X, 𝟙 _, 𝟙 _, fun i => TF.id_mem _, ?_⟩
    change L.map (𝟙 (R.obj X)) ≫ (Localization.isoOfHom L W (η X) (hη X)).inv ≫
      𝟙 (L.obj X) ≫ L.map (η X) = L.map (𝟙 (R.obj X))
    simp only [L.map_id, Category.id_comp, Localization.isoOfHom_inv_hom_id]
  · intro A B g ψ h
    obtain ⟨T, s, t, hs, ht⟩ := h
    refine ⟨T, s, t ≫ R.map g, hs, ?_⟩
    change L.map s ≫ _ ≫ ψ ≫ L.map (η A) = L.map t at ht
    change L.map s ≫ _ ≫ (ψ ≫ L.map g) ≫ L.map (η B) = _
    rw [Category.assoc ψ, nηL, ← Category.assoc ψ, ← Category.assoc (L.map s),
      ← Category.assoc (L.map s ≫ _), Category.assoc (L.map s), ht, L.map_comp]
  · intro A B w hw ψ h
    obtain ⟨T, s, t, hs, ht⟩ := h
    obtain ⟨U, a, b, ha, hb⟩ := rev w hw
    let k := pullback.fst t a
    let l := pullback.snd t a
    have hpb := IsPullback.of_hasPullback t a
    have hk (i : ℤ) : TF (k.app i) := TF.of_isPullback (hpb.flip.map ((evaluation ℤ C).obj i)) (ha i)
    have hkl : k ≫ t = l ≫ a := pullback.condition
    refine ⟨pullback t a, k ≫ s, l ≫ b, fun i => TF.comp_mem _ _ (hk i) (hs i), ?_⟩
    have hwr : IsIso (L.map (R.map w)) := W.Q_inverts _ (hwR w hw)
    have invNat : (Localization.isoOfHom L W w hw).inv ≫ L.map (η A) ≫ L.map (R.map w) =
        L.map (η B) := by
      rw [← nηL, ← Category.assoc, Localization.isoOfHom_inv_hom_id, Category.id_comp]
    apply (cancel_mono (L.map (R.map w))).mp
    change (L.map (k ≫ s) ≫ _ ≫ (ψ ≫ (Localization.isoOfHom L W w hw).inv) ≫ L.map (η A)) ≫ _ =
      L.map (l ≫ b) ≫ _
    rw [L.map_comp, L.map_comp]
    simp only [Category.assoc]
    rw [invNat, hb, ← L.map_comp, ← hkl, L.map_comp]
    exact congrArg (L.map k ≫ ·) (show L.map s ≫ _ ≫ ψ ≫ L.map (η B) = L.map t from ht)

/-- Lemma 3.4. The functor `h : Ho(M^ℤ) → Ho(M)^ℤ` is essentially surjective, conservative,
and full. -/
theorem lemma3_4 (M : ScoccolaPhd.ModelCategory C) :
    (hFunctor (P := ℤ) M.str.W).EssSurj ∧ (hFunctor (P := ℤ) M.str.W).ReflectsIsomorphisms ∧
      (hFunctor (P := ℤ) M.str.W).Full := by
  let F := hFunctor (P := ℤ) M.str.W
  let L := (projW M.str.W ℤ).Q
  refine ⟨⟨fun T => ?_⟩, ?_, ⟨fun {A B} f => ?_⟩⟩
  · obtain ⟨D, e⟩ := chain_essSurj M T
    exact ⟨L.obj D, e⟩
  · refine ⟨fun {A B} f hf => ?_⟩
    obtain ⟨A, rfl⟩ := (Localization.Construction.objEquiv (projW M.str.W ℤ)).surjective A
    obtain ⟨B, rfl⟩ := (Localization.Construction.objEquiv (projW M.str.W ℤ)).surjective B
    change L.obj A ⟶ L.obj B at f
    obtain ⟨U, V, T, a, b, s, t, ha, hb, hs, e⟩ := chain_localized_fraction M f
    have hbL : IsIso (L.map b) := (projW M.str.W ℤ).Q_inverts b hb
    have hsL : IsIso (L.map s) := (projW M.str.W ℤ).Q_inverts s hs
    let k := Localization.isoOfHom L (projW M.str.W ℤ) a ha
    have hfF : IsIso (F.map f) := hf
    change L.map s ≫ k.inv ≫ f ≫ L.map b = L.map t at e
    have ht' : IsIso (F.map (L.map t)) := by
      rw [← e]
      simp only [F.map_comp]
      infer_instance
    have ht : projW M.str.W ℤ t := by
      have h : IsIso (Functor.whiskerRight t M.str.W.Q) := (hFunctor_map_Q _ t) ▸ ht'
      intro i
      exact model_weak_of_localized_iso M (t.app i)
        (inferInstanceAs (IsIso ((Functor.whiskerRight t M.str.W.Q).app i)))
    have hcomp : IsIso (L.map s ≫ k.inv ≫ f ≫ L.map b) :=
      e.symm ▸ (projW M.str.W ℤ).Q_inverts t ht
    have ht₁ : IsIso (k.inv ≫ f ≫ L.map b) := IsIso.of_isIso_comp_left (L.map s) _
    have ht₂ : IsIso (f ≫ L.map b) := IsIso.of_isIso_comp_left k.inv _
    exact IsIso.of_isIso_comp_right f (L.map b)
  · obtain ⟨A, rfl⟩ := (Localization.Construction.objEquiv (projW M.str.W ℤ)).surjective A
    obtain ⟨B, rfl⟩ := (Localization.Construction.objEquiv (projW M.str.W ℤ)).surjective B
    obtain ⟨X, Y, p, q, g, hp, hq, hg⟩ := chain_rectify_replacement M A B f
    let ep := Localization.isoOfHom L (projW M.str.W ℤ) p hp
    let eq := Localization.isoOfHom L (projW M.str.W ℤ) q hq
    refine ⟨ep.inv ≫ L.map g ≫ eq.inv, ?_⟩
    change F.map (ep.inv ≫ L.map g ≫ eq.inv) = f
    apply (cancel_mono (F.map eq.hom)).mp
    apply (cancel_epi (F.map ep.hom)).mp
    calc
      F.map ep.hom ≫ (F.map (ep.inv ≫ L.map g ≫ eq.inv) ≫ F.map eq.hom) = F.map (L.map g) := by
        rw [← F.map_comp, ← F.map_comp]
        congr 1
        simp
      _ = F.map ep.hom ≫ (f ≫ F.map eq.hom) := by
        change F.map (L.map g) = F.map (L.map p) ≫ f ≫ F.map (L.map q)
        exact (hFunctor_map_Q _ g).trans (hg.trans (congrArg₂ (fun x y => x ≫ f ≫ y)
          (hFunctor_map_Q _ p).symm (hFunctor_map_Q _ q).symm))

/-- Lemma 3.4, second sentence. If `A, B ∈ M^ℤ` become isomorphic in `Ho(M)^ℤ`, then they are
weakly equivalent. -/
theorem lemma3_4_weaklyEquivalent (M : ScoccolaPhd.ModelCategory C) (A B : ℤ ⥤ C)
    (h : Nonempty (A ⋙ M.str.W.Q ≅ B ⋙ M.str.W.Q)) : WeaklyEquivalent M.str.W A B := by
  obtain ⟨e⟩ := h
  obtain ⟨X, Y, p, q, f, hp, hq, hf⟩ := chain_rectify_replacement M A B e.hom
  have hw : projW M.str.W ℤ f := by
    intro i
    have hpi : IsIso (M.str.W.Q.map (p.app i)) := M.str.W.Q_inverts _ (hp i)
    have hqi : IsIso (M.str.W.Q.map (q.app i)) := M.str.W.Q_inverts _ (hq i)
    have heq : M.str.W.Q.map (f.app i) = M.str.W.Q.map (p.app i) ≫ e.hom.app i ≫
        M.str.W.Q.map (q.app i) := congrArg (fun α => α.app i) hf
    have : IsIso (M.str.W.Q.map (f.app i)) := by rw [heq]; infer_instance
    exact model_weak_of_localized_iso M (f.app i) this
  exact .trans _ _ _ (.symm _ _ (.rel _ _ ⟨p, hp⟩))
    (.trans _ _ _ (.rel _ _ ⟨f, hw⟩) (.symm _ _ (.rel _ _ ⟨q, hq⟩)))

private theorem mono_parity (a : ℤ) : Monotone (fun i : ℤ => 2 * i + a) := by
  intro i j h
  dsimp
  omega

private abbrev parityF (a : ℤ) : ℤ ⥤ ℤ := Monotone.functor (mono_parity a)

private theorem alternating_chain {D : Type*} [Category* D] {A B : ℤ ⥤ D}
    (I : Interleaving A B (1 : ℤ) 1) :
    ∃ K : ℤ ⥤ D, Nonempty (parityF 0 ⋙ A ≅ parityF 0 ⋙ K) ∧
      Nonempty (parityF 1 ⋙ B ≅ parityF 1 ⋙ K) := by
  let X (i : ℤ) := if i % 2 = 0 then A.obj i else B.obj i
  let a (i : ℤ) (h : i % 2 = 0) : A.obj i ≅ X i := eqToIso (ite_eq_left h).symm
  let b (i : ℤ) (h : i % 2 ≠ 0) : B.obj i ≅ X i := eqToIso (ite_eq_right h).symm
  let f (i : ℤ) : A.obj i ⟶ B.obj (i + 1) := I.f.app i
  let g (i : ℤ) : B.obj i ⟶ A.obj (i + 1) := I.g.app i
  let e (i : ℤ) : X i ⟶ X (i + 1) := if h : i % 2 = 0 then
    (a i h).inv ≫ f i ≫ (b (i + 1) (by omega)).hom
    else (b i h).inv ≫ g i ≫ (a (i + 1) (by omega)).hom
  obtain ⟨map, mid, mcomp, msucc⟩ := int_chain X e
  let K : ℤ ⥤ D := ⟨X, fun h => map _ _ (leOfHom h), mid,
    fun p q => mcomp _ _ _ (leOfHom p) (leOfHom q)⟩
  have even (i j : ℤ) (he : j = i + 1 + 1) (h : i % 2 = 0) (hj : j % 2 = 0)
      (hij : i ≤ j) : A.map (homOfLE hij) ≫ (a j hj).hom =
        (a i h).hom ≫ map i j hij := by
    subst j
    rw [mcomp i (i + 1) (i + 1 + 1) (by omega) (by omega), msucc i, msucc (i + 1)]
    simp only [e, dite_eq_left h, dite_eq_right (show (i + 1) % 2 ≠ 0 by omega),
      Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc (f i)]
    exact congrArg (· ≫ (a (i + 1 + 1) (by omega)).hom) (interleaving_gf I i).symm
  have odd (i j : ℤ) (he : j = i + 1 + 1) (h : i % 2 ≠ 0) (hj : j % 2 ≠ 0)
      (hij : i ≤ j) : B.map (homOfLE hij) ≫ (b j hj).hom =
        (b i h).hom ≫ map i j hij := by
    subst j
    rw [mcomp i (i + 1) (i + 1 + 1) (by omega) (by omega), msucc i, msucc (i + 1)]
    simp only [e, dite_eq_right h, dite_eq_left (show (i + 1) % 2 = 0 by omega),
      Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc (g i)]
    exact congrArg (· ≫ (b (i + 1 + 1) (by omega)).hom) (interleaving_fg I i).symm
  let ea (i : ℤ) : (parityF 0 ⋙ A).obj i ≅ (parityF 0 ⋙ K).obj i :=
    a (2 * i + 0) (by omega)
  let eb (i : ℤ) : (parityF 1 ⋙ B).obj i ≅ (parityF 1 ⋙ K).obj i :=
    b (2 * i + 1) (by omega)
  refine ⟨K, ⟨NatIso.ofComponents ea (fun {_ _} v =>
    int_chain_naturality (F := parityF 0 ⋙ A) (G := parityF 0 ⋙ K)
      (fun i => (ea i).hom) (fun i => ?_) v)⟩,
    ⟨NatIso.ofComponents eb (fun {_ _} v =>
    int_chain_naturality (F := parityF 1 ⋙ B) (G := parityF 1 ⋙ K)
      (fun i => (eb i).hom) (fun i => ?_) v)⟩⟩
  · exact even (2 * i + 0) (2 * (i + 1) + 0) (by omega) (by omega) (by omega) (by omega)
  · exact odd (2 * i + 1) (2 * (i + 1) + 1) (by omega) (by omega) (by omega) (by omega)

/-- **Change.** The alternating-chain construction gives `3m - 1`, instead of the stated `2m`.
The two bounds agree when `m = 1`. -/
theorem proposition3_5_weaker (M : ScoccolaPhd.ModelCategory C) (A B : ℤ ⥤ C)
    {m : ℕ} (hm : 1 ≤ m)
    (h : HomotopyCommutativeInterleaved M.str.W A B (m : ℤ) (m : ℤ)) :
    HomotopyInterleaved M.str.W A B (3 * (m : ℤ) - 1) (3 * (m : ℤ) - 1) := by
  let d : ℤ := m
  have hd : 0 < d := by dsimp [d]; omega
  let s (i : ℤ) := i * d
  have hs : Monotone s := fun _ _ h => mul_le_mul_of_nonneg_right h hd.le
  let S := Monotone.functor hs
  have hS (i : ℤ) : s i + d ≤ s (i + 1) := by dsimp [s]; rw [add_mul, one_mul]
  have hsc : Interleaved ((S ⋙ A) ⋙ M.str.W.Q) ((S ⋙ B) ⋙ M.str.W.Q) 1 1 :=
    scheduledInterleaved hs hs h hS hS (by decide) (by decide)
  obtain ⟨I⟩ := hsc
  obtain ⟨K, ⟨ea⟩, ⟨eb⟩⟩ := alternating_chain I
  obtain ⟨L, ⟨e⟩⟩ := chain_essSurj M K
  have wa : WeaklyEquivalent M.str.W (parityF 0 ⋙ S ⋙ A) (parityF 0 ⋙ L) :=
    lemma3_4_weaklyEquivalent M _ _ ⟨ea.trans (Functor.isoWhiskerLeft _ e.symm)⟩
  have wb : WeaklyEquivalent M.str.W (parityF 1 ⋙ S ⋙ B) (parityF 1 ⋙ L) :=
    lemma3_4_weaklyEquivalent M _ _ ⟨eb.trans (Functor.isoWhiskerLeft _ e.symm)⟩
  let q (a r : ℤ) := (r / d - a) / 2
  have hq (a : ℤ) : Monotone (q a) := fun _ _ h =>
    Int.ediv_le_ediv (by decide) (sub_le_sub_right (Int.ediv_le_ediv hd h) a)
  let p (a r : ℤ) := 2 * q a r + a
  have hp (a : ℤ) : Monotone (p a) := (mono_parity a).comp (hq a)
  let v (a r : ℤ) := s (p a r)
  have hv (a : ℤ) : Monotone (v a) := hs.comp (hp a)
  have hw (a r : ℤ) : v a r ≤ r ∧ r - (2 * d - 1) ≤ v a r := by
    have hq₁ : p a r ≤ r / d := by dsimp [p, q]; omega
    have hq₂ : r / d ≤ p a r + 1 := by dsimp [p, q]; omega
    have hrem₁ := Int.emod_nonneg r hd.ne'
    have hrem₂ := Int.emod_lt_of_pos r hd
    have hdiv := Int.ediv_mul_add_emod r d
    have h₁ := hs hq₁
    have h₂ := hs hq₂
    change p a r * d ≤ r / d * d at h₁
    change r / d * d ≤ (p a r + 1) * d at h₂
    rw [add_mul, one_mul] at h₂
    dsimp [v, s]
    omega
  have hswap (a r : ℤ) : p (a + 1) (r + d) = p a r + 1 := by
    have hr : (r + d) / d = r / d + 1 := by
      simpa only [one_mul] using Int.add_mul_ediv_right r 1 hd.ne'
    unfold p q
    rw [hr, show r / d + 1 - (a + 1) = r / d - a by omega]
    omega
  have h₁ (r : ℤ) : p 0 r + 0 ≤ p 1 (r + d) := by
    have h : p 1 (r + d) = p 0 r + 1 := hswap 0 r
    omega
  have h₂ (r : ℤ) : p 1 r + 0 ≤ p 0 (r + d) := by
    have h : p 2 (r + d) = p 1 r + 1 := hswap 1 r
    have he (t : ℤ) : p 2 t = p 0 t := by dsimp [p, q]; omega
    rw [he] at h
    omega
  have refl (X : ℤ ⥤ C) : Interleaved X X 0 0 := by
    refine ⟨⟨le_rfl, le_rfl, shiftUnit le_rfl X, shiftUnit le_rfl X, ?_, ?_⟩⟩ <;>
      (apply NatTrans.ext; funext i; exact poset_map_comp X _ _)
  have hid : Monotone.functor (monotone_id : Monotone (id : ℤ → ℤ)) = 𝟭 ℤ := by
    apply CategoryTheory.Functor.ext (fun _ => rfl)
  have endpt (a : ℤ) (X : ℤ ⥤ C) : Interleaved X (Monotone.functor (hv a) ⋙ X) (2 * d - 1) 0 := by
    have hi (r : ℤ) : id r + 0 ≤ v a (r + (2 * d - 1)) := by
      have h := (hw a (r + (2 * d - 1))).2
      simpa only [id_eq, add_zero, add_sub_cancel_right] using h
    have hj (r : ℤ) : v a r + 0 ≤ id (r + 0) := by simpa only [id_eq, add_zero] using (hw a r).1
    have J := scheduledInterleaved monotone_id (hv a) (refl X) hi hj (by omega) le_rfl
    rwa [hid, Functor.id_comp] at J
  have mid : HomotopyInterleaved M.str.W (Monotone.functor (hv 0) ⋙ A)
      (Monotone.functor (hv 1) ⋙ B) d d :=
    ⟨Monotone.functor (hp 0) ⋙ L, Monotone.functor (hp 1) ⋙ L,
      reindex_weaklyEquivalent _ (Monotone.functor (hq 0)) wa,
      reindex_weaklyEquivalent _ (Monotone.functor (hq 1)) wb,
      scheduledInterleaved (hp 0) (hp 1) (refl L) h₁ h₂ hd.le hd.le⟩
  have hh {X Y : ℤ ⥤ C} {i j : ℤ} (I : Interleaved X Y i j) :
      HomotopyInterleaved M.str.W X Y i j := ⟨X, Y, .refl _, .refl _, I⟩
  obtain ⟨J⟩ := endpt 1 B
  have hr : Interleaved (Monotone.functor (hv 1) ⋙ B) B 0 (2 * d - 1) :=
    ⟨⟨J.hδ, J.hε, J.g, J.f, J.fg, J.gf⟩⟩
  have H := homotopyInterleaved_trans M (homotopyInterleaved_trans M (hh (endpt 0 A)) mid) (hh hr)
  change HomotopyInterleaved M.str.W A B (3 * d - 1) (3 * d - 1)
  convert H using 1 <;> omega

/-- Proposition 3.5. Let `A, B ∈ M^ℤ` and `m ≥ 1`. If `hA` and `hB` are `m`-interleaved in
`Ho(M)^ℤ`, then `A` and `B` are `2m`-homotopy interleaved in `M^ℤ`. The proof uses Lemma 3.4
and Proposition 2.3.

**Gap (proof gap).** For `m ≥ 2` the proof uses `e_m(n) = e(n // m) · m`. Then `A` and `e_m^* A`
are not `(m, 0)`-interleaved: `e_m(m + 1) = 0` and `m + 1 > 0 + m`. The step diagram
`A(n) = (0 < n)` in `Set^ℤ` shows this. A repair keeps the even blocks of `ℤ` and sends each
odd block `[km, km + m)` to `km - 1`. Then `n - e'(n) ≤ m`.
This repair does not justify the splice either: for `m = 2`, `A(n) = (1 ≤ n)` and
`B(n) = (3 ≤ n)` are `2`-interleaved, but the splice needs a map `A(1) → B(2) = ∅`.
`proposition3_5_weaker` proves the bound `3m - 1` by the alternating chain construction.
It proves the stated `2m` bound when `m = 1`. The case `m ≥ 2` remains open. -/
theorem proposition3_5 (M : ScoccolaPhd.ModelCategory C) (A B : ℤ ⥤ C) {m : ℕ} (hm : 1 ≤ m)
    (h : HomotopyCommutativeInterleaved M.str.W A B (m : ℤ) (m : ℤ)) :
    HomotopyInterleaved M.str.W A B (2 * m : ℤ) (2 * m : ℤ) := by
  rcases eq_or_lt_of_le hm with rfl | hm'
  · simpa using proposition3_5_weaker M A B hm h
  · sorry

/-- Theorem A. Let `M` be a cofibrantly generated model category, `X, Y ∈ M^ℝ`, and `δ > 0`. If
`X` and `Y` are `δ`-homotopy commutative interleaved, then they are `cδ`-homotopy interleaved
for every `c > 2`. -/
theorem theoremA (M : ScoccolaPhd.ModelCategory C)
    (hM : ScoccolaPhd.IsCofibrantlyGenerated M.str) (X Y : ℝ ⥤ C) {δ : ℝ} (hδ : 0 < δ)
    (h : HomotopyCommutativeInterleaved M.str.W X Y δ δ) (c : ℝ) (hc : 2 < c) :
    HomotopyInterleaved M.str.W X Y (c * δ) (c * δ) := by
  have hc' : 0 < c - 2 := sub_pos.mpr hc
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / (c - 2))
  let m := n + 1
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hb : (2 * (m : ℝ) + 2) ≤ c * m := by
    have hnm : (n : ℝ) ≤ m := Nat.cast_le.mpr (Nat.le_succ n)
    have hn' := (div_lt_iff₀ hc').mp (hn.trans_le hnm)
    linarith
  let a : ℝ := δ / m
  have ha : 0 < a := div_pos hδ hm'
  have hmul : a * m = δ := div_mul_cancel₀ δ hm'.ne'
  let U := scaleF ha ⋙ X
  let V := scaleF ha ⋙ Y
  have hUV : Interleaved (U ⋙ M.str.W.Q) (V ⋙ M.str.W.Q) (m : ℝ) (m : ℝ) :=
    (scale_interleaved hδ hm (X ⋙ M.str.W.Q) (Y ⋙ M.str.W.Q)).mp h
  have hi (r : ℤ) : (r : ℝ) + (m : ℝ) ≤ ((r + (m : ℤ) : ℤ) : ℝ) := by
    push_cast
    rfl
  have hZ : HomotopyCommutativeInterleaved M.str.W (intIncl ⋙ U) (intIncl ⋙ V) (m : ℤ) (m : ℤ) :=
    scheduledInterleaved Int.cast_mono Int.cast_mono hUV hi hi (by positivity) (by positivity)
  have hR := lemma3_2 M hM U V (m := 2 * m) (by omega)
    (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using proposition3_5 M _ _ hm hZ)
  have hmono : Monotone (fun r : ℝ => a⁻¹ * r) :=
    fun _ _ h => mul_le_mul_of_nonneg_left h (inv_nonneg.mpr ha.le)
  have hbig : 0 ≤ c * δ := mul_nonneg (by linarith) hδ.le
  have hshift (r : ℝ) : a⁻¹ * r + ((2 * m : ℕ) : ℝ) + 2 ≤ a⁻¹ * (r + c * δ) := by
    have hx : a⁻¹ * (c * δ) = c * m := by
      rw [← hmul, mul_left_comm c a, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
    push_cast
    rw [mul_add, hx]
    linarith
  have hshift' (r : ℝ) : a⁻¹ * r + (((2 * m : ℕ) : ℝ) + 2) ≤ a⁻¹ * (r + c * δ) := by
    rw [← add_assoc]
    exact hshift r
  have h' := scheduledHomotopyInterleaved M.str.W hmono hmono hR hshift' hshift' hbig hbig
  have eq : scaleF (inv_pos.mpr ha) ⋙ scaleF ha = 𝟭 ℝ := by
    apply CategoryTheory.Functor.ext (fun r => show a * (a⁻¹ * r) = r by
      rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul])
  change HomotopyInterleaved M.str.W (scaleF (inv_pos.mpr ha) ⋙ scaleF ha ⋙ X)
    (scaleF (inv_pos.mpr ha) ⋙ scaleF ha ⋙ Y) (c * δ) (c * δ) at h'
  rw [← Functor.assoc, eq, Functor.id_comp, ← Functor.assoc, eq, Functor.id_comp] at h'
  exact h'

/-- Section 3.2, first sentence: Theorem A gives `d_HI ≤ 2 d_HC` on `M^ℝ`. -/
theorem dHI_le_two_mul_dHC (M : ScoccolaPhd.ModelCategory C)
    (hM : ScoccolaPhd.IsCofibrantlyGenerated M.str) (X Y : ℝ ⥤ C) :
    dHI M.str.W X Y ≤ 2 * dHC M.str.W X Y := by
  unfold dHC
  rw [ENNReal.mul_iInf_of_ne (by norm_num : (2 : ENNReal) ≠ 0) (by norm_num : (2 : ENNReal) ≠ ⊤)]
  refine le_iInf fun δ => ?_
  rw [ENNReal.mul_iInf_of_ne (by norm_num : (2 : ENNReal) ≠ 0) (by norm_num : (2 : ENNReal) ≠ ⊤)]
  refine le_iInf fun h => le_of_not_gt fun hlt => ?_
  obtain ⟨q, hq, hq'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
  have hδ : 0 ≤ δ := h.some.hε
  have heq : (2 : ENNReal) * ENNReal.ofReal δ = ENNReal.ofReal (2 * δ) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [heq, ← ENNReal.ofReal_coe_nnreal] at hq
  have hqreal : 2 * δ < (q : ℝ) := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mp hq
  let a : ℝ := (δ + (q : ℝ) / 2) / 2
  have ha : 0 < a := by dsimp [a]; linarith
  have hδa : δ ≤ a := by dsimp [a]; linarith
  have ha' : 2 * a < (q : ℝ) := by dsimp [a]; linarith
  have hc : 2 < (q : ℝ) / a := (lt_div_iff₀ ha).2 ha'
  have hsched (r : ℝ) : id r + δ ≤ id (r + a) := add_le_add_right hδa r
  have hmono : (Monotone.functor (monotone_id : Monotone (id : ℝ → ℝ))) = 𝟭 ℝ := by
    apply CategoryTheory.Functor.ext (fun _ => rfl)
  have h' := scheduledInterleaved monotone_id monotone_id h hsched hsched ha.le ha.le
  rw [hmono, Functor.id_comp, Functor.id_comp] at h'
  have hi := theoremA M hM X Y ha h' ((q : ℝ) / a) hc
  rw [div_mul_cancel₀ _ ha.ne'] at hi
  have hb : dHI M.str.W X Y ≤ ENNReal.ofReal (q : ℝ) :=
    (iInf_le _ (q : ℝ)).trans (iInf_le _ hi)
  exact (not_lt_of_ge hb) (by rwa [ENNReal.ofReal_coe_nnreal])

end P2010_05378
