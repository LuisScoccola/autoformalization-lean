import P2010_05378.Basic

/-!
# Rectification of interleavings: Sections 3.2 and 3.3

Statements of Lanari and Scoccola, arXiv 2010.05378, Sections 3.2 and 3.3, for `S = Top`.

Definition 3.6, Proposition 3.7, Lemma 3.8, Corollary 3.9 and Proposition 3.10 are not stated.
They need Toda brackets and the pointed homotopy category, which Mathlib does not have.
Proposition 3.12 is stated, and its proof uses them.
Remark 3.13 states open questions and has no statement.
-/

open CategoryTheory Limits

noncomputable section

namespace P2010_05378

universe u

private theorem gridInterleaved {P Q : Type} [AddCommGroup P] [PartialOrder P]
    [IsOrderedAddMonoid P] [AddCommGroup Q] [PartialOrder Q] [IsOrderedAddMonoid Q]
    {C : Type u} [Category.{0} C] {X Y : Q ⥤ C} {r : P} {d : Q} (F : P ⥤ Q)
    (s : Q → P) (ms : Monotone s) (hr : 0 ≤ r) (hd : 0 ≤ d)
    (lo : ∀ n, n ≤ F.obj (s n)) (hi : ∀ n, F.obj (s n + r) ≤ n + d)
    (t : Q → P) (ht₁ : ∀ n, s n + r ≤ t n) (ht₂ : ∀ n, s (n + d) ≤ t n)
    (ht₃ : ∀ n, F.obj (t n + r) ≤ n + d + d)
    (h : Interleaved (F ⋙ X) (F ⋙ Y) r r) : Interleaved X Y d d := by
  obtain ⟨I⟩ := h
  let point {A B : Q ⥤ C} (f : F ⋙ A ⟶ shift r (F ⋙ B)) (a : P) :
      A.obj (F.obj a) ⟶ B.obj (F.obj (a + r)) := f.app a
  have natural {A B : Q ⥤ C} (f : F ⋙ A ⟶ shift r (F ⋙ B)) {a b : P} (hab : a ≤ b) :
      A.map (F.map (homOfLE hab)) ≫ point f b =
        point f a ≫ B.map (F.map (homOfLE (add_le_add_left hab r))) :=
    f.naturality (homOfLE hab)
  let lift {A B : Q ⥤ C} (f : F ⋙ A ⟶ shift r (F ⋙ B)) : A ⟶ shift d B := by
    refine { app := fun n => A.map (homOfLE (lo n)) ≫ point f (s n) ≫ B.map (homOfLE (hi n)),
             naturality := ?_ }
    intro a b k
    let m := F.map (homOfLE (ms (leOfHom k)))
    let m' := F.map (homOfLE (add_le_add_left (ms (leOfHom k)) r))
    change A.map k ≫ (A.map (homOfLE (lo b)) ≫ point f (s b) ≫ B.map (homOfLE (hi b))) =
      (A.map (homOfLE (lo a)) ≫ point f (s a) ≫ B.map (homOfLE (hi a))) ≫
        B.map (homOfLE (add_le_add_left (leOfHom k) d))
    calc
      _ = A.map (homOfLE (lo a)) ≫ (A.map m ≫ point f (s b)) ≫ B.map (homOfLE (hi b)) := by
        simp only [Category.assoc, ← Functor.map_comp_assoc]
        rfl
      _ = A.map (homOfLE (lo a)) ≫ (point f (s a) ≫ B.map m') ≫ B.map (homOfLE (hi b)) :=
        congrArg (fun x => A.map (homOfLE (lo a)) ≫ x ≫ B.map (homOfLE (hi b)))
          (natural f (ms (leOfHom k)))
      _ = _ := by
        simp only [Category.assoc, ← Functor.map_comp]
        rfl
  have trip {A B : Q ⥤ C} (f : F ⋙ A ⟶ shift r (F ⋙ B)) (g : F ⋙ B ⟶ shift r (F ⋙ A))
      (hfg : f ≫ (shiftFunctor r).map g = shiftUnit₂ hr hr (F ⋙ A)) (n : Q) :
      (lift f).app n ≫ (lift g).app (n + d) = A.map (homOfLE (le_add_add hd hd)) := by
    let a := s n
    let b := s (n + d)
    let w := t n
    let p := F.map (homOfLE (ht₁ n))
    let q := F.map (homOfLE (ht₂ n))
    let p' := F.map (homOfLE (add_le_add_left (ht₁ n) r))
    let q' := F.map (homOfLE (add_le_add_left (ht₂ n) r))
    let j := homOfLE (ht₃ n)
    let k := F.map (homOfLE (le_add_add (r := a) hr hr))
    have h₁ : B.map p ≫ point g w = point g (a + r) ≫ A.map p' := natural g (ht₁ n)
    have h₂ : B.map q ≫ point g w = point g b ≫ A.map q' := natural g (ht₂ n)
    have h₃ : point f a ≫ point g (a + r) = A.map k := NatTrans.congr_app hfg a
    change (A.map (homOfLE (lo n)) ≫ point f a ≫ B.map (homOfLE (hi n))) ≫
      (B.map (homOfLE (lo (n + d))) ≫ point g b ≫
        A.map (homOfLE (hi (n + d)))) = _
    calc
      _ = A.map (homOfLE (lo n)) ≫ point f a ≫ B.map (homOfLE (hi n)) ≫
          B.map (homOfLE (lo (n + d))) ≫ ((point g b ≫ A.map q') ≫ A.map j) := by
        simp only [Category.assoc, ← Functor.map_comp]
        rfl
      _ = A.map (homOfLE (lo n)) ≫ point f a ≫ B.map (homOfLE (hi n)) ≫
          B.map (homOfLE (lo (n + d))) ≫ ((B.map q ≫ point g w) ≫ A.map j) := by rw [h₂]
      _ = A.map (homOfLE (lo n)) ≫ point f a ≫ ((B.map p ≫ point g w) ≫ A.map j) := by
        simp only [Category.assoc, ← Functor.map_comp_assoc]
        rfl
      _ = A.map (homOfLE (lo n)) ≫ (point f a ≫ point g (a + r)) ≫ A.map p' ≫ A.map j := by
        rw [h₁]
        simp only [Category.assoc]
      _ = _ := by
        rw [h₃]
        simp only [← Functor.map_comp]
        rfl
  refine ⟨⟨hd, hd, lift I.f, lift I.g, ?_, ?_⟩⟩
  · ext n
    exact trip I.f I.g I.gf n
  · ext n
    exact trip I.g I.f I.fg n

/-- Lemma 3.11. Let `X, Y ∈ C^ℤ`. If `i_* X, i_* Y ∈ C^ℝ` are `r`-interleaved for some
`0 ≤ r < 3/2`, then `X` and `Y` are `1`-interleaved. -/
theorem lemma3_11 {C : Type u} [Category.{0} C] (X Y : ℤ ⥤ C) {r : ℝ} (hr₀ : 0 ≤ r)
    (hr : r < 3 / 2) (h : Interleaved (floorF ⋙ X) (floorF ⋙ Y) r r) :
    Interleaved X Y (1 : ℤ) (1 : ℤ) := by
  refine gridInterleaved floorF (fun n : ℤ => (n : ℝ)) Int.cast_mono hr₀ (by decide)
    ?_ ?_ (fun n => max ((n : ℝ) + r) (↑(n + 1 : ℤ) : ℝ))
    (fun _ => le_max_left _ _) (fun _ => le_max_right _ _) ?_ h
  · intro n
    change n ≤ ⌊(n : ℝ)⌋
    simp
  · intro n
    change ⌊(n : ℝ) + r⌋ ≤ n + 1
    apply Int.floor_le_iff.mpr
    push_cast
    linarith
  · intro n
    change ⌊max ((n : ℝ) + r) (↑(n + 1 : ℤ) : ℝ) + r⌋ ≤ n + 1 + 1
    apply Int.floor_le_iff.mpr
    rw [← max_add_add_right, max_lt_iff]
    push_cast
    constructor <;> linarith

/-- Proposition 3.12. Let `M = Top`. If `d_HI ≤ c d_HC`, then `c ≥ 3/2`. The proof uses the
Toda bracket of `S⁴ → S⁴ → S³ → S³` (degree 2, suspended Hopf map, degree 2).

**Gap (proof gap).** Open after the retry ladder. The proof needs Toda brackets and the
nontriviality of this bracket, and Mathlib has neither. -/
theorem proposition3_12 (c : ℝ)
    (h : ∀ X Y : ℝ ⥤ TopCat.{0}, dHI topW X Y ≤ ENNReal.ofReal c * dHC topW X Y) :
    3 / 2 ≤ c := by
  sorry

/-- The poset `sq = {0, 1}²`, as a type synonym so that functors out of it use the poset
category. -/
def Sq : Type := Fin 2 × Fin 2

instance : PartialOrder Sq := inferInstanceAs (PartialOrder (Fin 2 × Fin 2))

open scoped FundamentalGroupoid in
private theorem weakPathEnd {X Y : TopCat.{0}} {f : X ⟶ Y} (hf : topW f) (x : πₓ X) :
    Function.Bijective ((πₘ f).map (X := x) (Y := x)) := by
  let eX : HomotopyGroup (Fin 1) X x.as ≃ (x ⟶ x) :=
    HomotopyGroup.pi1EquivFundamentalGroup.trans End.homEquiv
  let eY : HomotopyGroup (Fin 1) Y (f x.as) ≃ ((πₘ f).obj x ⟶ (πₘ f).obj x) :=
    HomotopyGroup.pi1EquivFundamentalGroup.trans End.homEquiv
  have he : (πₘ f).map (X := x) (Y := x) ∘ eX = eY ∘ piMap 0 f rfl := by
    funext a
    induction a using Quotient.inductionOn
    rfl
  apply (Function.Bijective.of_comp_iff _ eX.bijective).mp
  rw [he]
  exact eY.bijective.comp (hf.2 0 x.as)

open scoped FundamentalGroupoid in
private theorem weakPathHom {X Y : TopCat.{0}} {f : X ⟶ Y} (hf : topW f) (x y : πₓ X) :
    Function.Bijective ((πₘ f).map (X := x) (Y := y)) := by
  let F := πₘ f
  have path (p : F.obj x ⟶ F.obj y) : Nonempty (x ⟶ y) := by
    induction p using Quotient.inductionOn with
    | _ p =>
      have he : zerothMap f (ZerothHomotopy.mk x.as) = zerothMap f (ZerothHomotopy.mk y.as) :=
        Quotient.sound ⟨p⟩
      obtain ⟨q⟩ := Quotient.exact (hf.1.1 he)
      exact ⟨Path.Homotopic.Quotient.mk q⟩
  change Function.Bijective (F.map (X := x) (Y := y))
  constructor
  · intro p q hpq
    have h : F.map (p ≫ inv q) = F.map (q ≫ inv q) := by simp [hpq]
    exact (cancel_mono (inv q)).mp ((weakPathEnd hf x).1 h)
  · intro p
    obtain ⟨q⟩ := path p
    obtain ⟨k, hk⟩ := (weakPathEnd hf x).2 (p ≫ F.map (inv q))
    refine ⟨k ≫ q, ?_⟩
    change F.map k = _ at hk
    rw [F.map_comp, hk, Category.assoc, ← F.map_comp]
    simp

open scoped unitInterval Topology Topology.Homotopy in
private theorem intervalPiSubsingleton (n : ℕ) (x : I) :
    Subsingleton (HomotopyGroup (Fin (n + 1)) I x) := by
  constructor
  intro p q
  induction p using Quotient.inductionOn with
  | _ p =>
    induction q using Quotient.inductionOn with
    | _ q =>
      let t (v : I × (Fin (n + 1) → I)) : ℝ :=
        (1 - (v.1 : ℝ)) * (p v.2 : ℝ) + (v.1 : ℝ) * (q v.2 : ℝ)
      have ht (v : I × (Fin (n + 1) → I)) : t v ∈ Set.Icc (0 : ℝ) 1 := by
        dsimp [t]
        have h₁ := mul_le_mul_of_nonneg_left (p v.2).2.2 (sub_nonneg.mpr v.1.2.2)
        have h₂ := mul_le_mul_of_nonneg_left (q v.2).2.2 v.1.2.1
        constructor
        · exact add_nonneg (mul_nonneg (sub_nonneg.mpr v.1.2.2) (p v.2).2.1)
            (mul_nonneg v.1.2.1 (q v.2).2.1)
        · linarith
      apply Quotient.sound
      refine ⟨{ toFun := fun v => ⟨t v, ht v⟩, continuous_toFun := ?_,
                map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }⟩
      · apply Continuous.subtype_mk
        dsimp [t]
        fun_prop
      · intro v
        apply Subtype.ext
        change t (0, v) = (p v : ℝ)
        simp [t]
      · intro v
        apply Subtype.ext
        change t (1, v) = (q v : ℝ)
        simp [t]
      · intro a v hv
        apply Subtype.ext
        change t (a, v) = (p v : ℝ)
        simp only [t, GenLoop.boundary _ _ hv]
        ring

open scoped unitInterval in
private theorem weakPointInclusion :
    topW (TopCat.ofHom (ContinuousMap.const (PUnit : Type) (0 : I))) := by
  constructor
  · have hI : Subsingleton (ZerothHomotopy I) := by
      constructor
      intro p q
      induction p, q using Quotient.inductionOn₂ with
      | _ p q =>
        apply Quotient.sound
        refine ⟨{ toFun := fun a => ⟨(1 - (a : ℝ)) * (p : ℝ) + (a : ℝ) * (q : ℝ), ?_⟩,
                  continuous_toFun := ?_, source' := ?_, target' := ?_ }⟩
        · have h₁ := mul_le_mul_of_nonneg_left p.2.2 (sub_nonneg.mpr a.2.2)
          have h₂ := mul_le_mul_of_nonneg_left q.2.2 a.2.1
          exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr a.2.2) p.2.1)
            (mul_nonneg a.2.1 q.2.1), by linarith⟩
        · apply Continuous.subtype_mk
          fun_prop
        · apply Subtype.ext
          simp
        · apply Subtype.ext
          simp
    exact @Function.bijective_of_subsingleton' (ZerothHomotopy (PUnit : Type)) (ZerothHomotopy I)
      inferInstance inferInstance hI _
  · intro n x
    change Function.Bijective (β := HomotopyGroup (Fin (n + 1)) I 0) _
    have hX : Subsingleton (HomotopyGroup (Fin (n + 1)) (PUnit : Type) x) :=
      ⟨fun p q => Quotient.inductionOn₂ p q fun _ _ => congrArg _ (Subsingleton.elim _ _)⟩
    exact @Function.bijective_of_subsingleton' _ _ inferInstance hX (intervalPiSubsingleton n 0) _

open scoped unitInterval in
private theorem intervalMapsLocalEq {Y : TopCat.{0}} (f g : TopCat.of I ⟶ Y)
    (h : f 0 = g 0) : topW.Q.map f = topW.Q.map g := by
  let e := TopCat.ofHom (ContinuousMap.const (PUnit : Type) (0 : I))
  have he : IsIso (topW.Q.map e) := topW.Q_inverts _ weakPointInclusion
  have hh : e ≫ f = e ≫ g := by ext x; exact h
  apply (cancel_epi (topW.Q.map e)).mp
  simpa only [Functor.map_comp] using congrArg (fun k => topW.Q.map k) hh

private theorem windingLoopNontrivial :
    (Path.Homotopic.Quotient.mk (AddCircle.zsmulLoop 1 0 1) :
      FundamentalGroupoid.mk (0 : AddCircle (1 : ℝ)) ⟶ FundamentalGroupoid.mk (0 : AddCircle (1 : ℝ))) ≠
      𝟙 (FundamentalGroupoid.mk (0 : AddCircle (1 : ℝ))) := by
  intro h
  have j := congrArg (fun a => AddCircle.windingNumber (FundamentalGroup.fromArrow a)) h
  have h1 := AddCircle.windingNumber_zsmulLoop (p := (1 : ℝ)) 0 1
  have h0 := AddCircle.windingNumber_zsmulLoop (p := (1 : ℝ)) 0 0
  have hz : AddCircle.zsmulLoop 1 0 0 = Path.refl _ := by
    ext x
    exact (AddCircle.zsmulLoop_apply (1 : ℝ) 0 0 x).trans (by simp)
  rw [hz] at h0
  have : (1 : ℤ) = 0 := h1.symm.trans (j.trans h0)
  omega

private theorem connectedReflectionIff {A A' K K' : Type} [Category.{0} A] [Category.{0} A']
    [Category.{0} K] [Category.{0} K'] (F : A ⥤ K) (G : A' ⥤ K') (a : A ⥤ A') (k : K ⥤ K')
    [a.IsEquivalence] [k.Full] (i : ∀ x, k.obj (F.obj x) ≅ G.obj (a.obj x)) :
    (∀ x y, Nonempty (F.obj x ⟶ F.obj y) → Nonempty (x ⟶ y)) ↔
      (∀ x y, Nonempty (G.obj x ⟶ G.obj y) → Nonempty (x ⟶ y)) := by
  constructor
  · intro h x y hp
    let x₀ := a.objPreimage x
    let y₀ := a.objPreimage y
    let eₓ : a.obj x₀ ≅ x := a.objObjPreimageIso x
    let eᵧ : a.obj y₀ ≅ y := a.objObjPreimageIso y
    obtain ⟨p⟩ := hp
    have q := k.preimage ((i x₀).hom ≫ G.map eₓ.hom ≫ p ≫ G.map eᵧ.inv ≫ (i y₀).inv)
    obtain ⟨r⟩ := h x₀ y₀ ⟨q⟩
    exact ⟨eₓ.inv ≫ a.map r ≫ eᵧ.hom⟩
  · intro h x y hp
    obtain ⟨p⟩ := hp
    obtain ⟨q⟩ := h (a.obj x) (a.obj y) ⟨(i x).inv ≫ k.map p ≫ (i y).hom⟩
    exact ⟨a.preimage q⟩

private theorem squareConnectionInvariant (a b c d : Sq)
    (ab : a ⟶ b) (ac : a ⟶ c) (bd : b ⟶ d) (cd : c ⟶ d)
    {X Y : Sq ⥤ Grpd.{0, 0}} (f : X ⟶ Y)
    (hf : ∀ r, Functor.IsEquivalence (f.app r)) :
    let eq (S : Sq ⥤ Grpd.{0, 0}) : S.map ab ⋙ S.map bd = S.map ac ⋙ S.map cd :=
      (S.map_comp ab bd).symm.trans ((S.congr_map (Subsingleton.elim _ _)).trans (S.map_comp ac cd))
    let ob (S : Sq ⥤ Grpd.{0, 0}) (x : S.obj a) : Comma (S.map bd) (S.map cd) :=
      ⟨(S.map ab).obj x, (S.map ac).obj x, eqToHom (Functor.congr_obj (eq S) x)⟩
    (∀ x y, Nonempty (ob X x ⟶ ob X y) → Nonempty (x ⟶ y)) ↔
      (∀ x y, Nonempty (ob Y x ⟶ ob Y y) → Nonempty (x ⟶ y)) := by
  dsimp only
  let eq (S : Sq ⥤ Grpd.{0, 0}) : S.map ab ⋙ S.map bd = S.map ac ⋙ S.map cd :=
    (S.map_comp ab bd).symm.trans ((S.congr_map (Subsingleton.elim _ _)).trans (S.map_comp ac cd))
  let F (S : Sq ⥤ Grpd.{0, 0}) : S.obj a ⥤ Comma (S.map bd) (S.map cd) :=
    { obj := fun x => ⟨(S.map ab).obj x, (S.map ac).obj x, eqToHom (Functor.congr_obj (eq S) x)⟩
      map := fun {x y} p =>
        { left := (S.map ab).map p
          right := (S.map ac).map p
          w := by
            simpa only [Functor.comp_map, eqToHom_app] using
              (eqToHom (eq S) : S.map ab ⋙ S.map bd ⟶ S.map ac ⋙ S.map cd).naturality p }
      map_id := fun _ => by ext <;> simp
      map_comp := fun _ _ => by ext <;> simp }
  let α : f.app b ⋙ Y.map bd ⟶ X.map bd ⋙ f.app d := eqToHom (f.naturality bd).symm
  let β : X.map cd ⋙ f.app d ⟶ f.app c ⋙ Y.map cd := eqToHom (f.naturality cd)
  let k := Comma.map α β
  have hA : Functor.IsEquivalence (f.app a) := hf a
  have hB : Functor.IsEquivalence (f.app b) := hf b
  have hC : Functor.IsEquivalence (f.app c) := hf c
  have hD : Functor.IsEquivalence (f.app d) := hf d
  have hα : IsIso α := by dsimp [α]; infer_instance
  have hβ : IsIso β := by dsimp [β]; infer_instance
  have hk : k.Full := by dsimp [k]; infer_instance
  have i (x : X.obj a) : k.obj ((F X).obj x) ≅ (F Y).obj ((f.app a).obj x) := by
    refine Comma.isoMk (eqToIso (Functor.congr_obj (f.naturality ab) x))
      (eqToIso (Functor.congr_obj (f.naturality ac) x)) ?_
    dsimp [F, k]
    simp only [α, β, eqToHom_app, eqToHom_map, eqToHom_trans]
  exact connectedReflectionIff (F X) (F Y) (f.app a) k i

open scoped FundamentalGroupoid unitInterval in
set_option maxHeartbeats 3000000 in
private theorem circleSquares :
    ∃ A B : Sq ⥤ TopCat.{0}, Nonempty (A ⋙ topW.Q ≅ B ⋙ topW.Q) ∧
      ¬ WeaklyEquivalent (fun (_ _ : Grpd.{0, 0}) f => Functor.IsEquivalence f)
        (A ⋙ π) (B ⋙ π) := by
  let mkSq {a b c d : TopCat.{0}}
      (ab : a ⟶ b) (ac : a ⟶ c) (bd : b ⟶ d) (cd : c ⟶ d) (h : ab ≫ bd = ac ≫ cd) :
      Sq ⥤ TopCat.{0} := by
    let ob : Sq → TopCat.{0} := fun p =>
      if p.1 = 0 then (if p.2 = 0 then a else b) else (if p.2 = 0 then c else d)
    let ar : ∀ x y : Sq, x ≤ y → (ob x ⟶ ob y) := by
      rintro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ e
      change (x₁ ≤ y₁ ∧ x₂ ≤ y₂) at e
      induction x₁ using Fin.cases <;> induction x₂ using Fin.cases <;>
        induction y₁ using Fin.cases <;> induction y₂ using Fin.cases <;>
        first
        | exact False.elim (Fin.succ_ne_zero _ (Fin.le_zero_iff.mp e.1))
        | exact False.elim (Fin.succ_ne_zero _ (Fin.le_zero_iff.mp e.2))
        | exact 𝟙 _
        | exact ab
        | exact ac
        | exact bd
        | exact cd
        | exact ab ≫ bd
    refine { obj := ob, map := fun f => ar _ _ (leOfHom f), map_id := ?_, map_comp := ?_ }
    · rintro ⟨x₁, x₂⟩
      fin_cases x₁ <;> fin_cases x₂ <;> rfl
    · rintro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ ⟨z₁, z₂⟩ f g
      have e := leOfHom f
      have e' := leOfHom g
      change (x₁ ≤ y₁ ∧ x₂ ≤ y₂) at e
      change (y₁ ≤ z₁ ∧ y₂ ≤ z₂) at e'
      change ar (x₁, x₂) (z₁, z₂) _ = ar (x₁, x₂) (y₁, y₂) _ ≫ ar (y₁, y₂) (z₁, z₂) _
      fin_cases x₁ <;> fin_cases x₂ <;> fin_cases y₁ <;> fin_cases y₂ <;>
        fin_cases z₁ <;> fin_cases z₂ <;>
        first
        | exact False.elim ((by decide : ¬ ((1 : Fin 2) ≤ 0)) e.1)
        | exact False.elim ((by decide : ¬ ((1 : Fin 2) ≤ 0)) e.2)
        | exact False.elim ((by decide : ¬ ((1 : Fin 2) ≤ 0)) e'.1)
        | exact False.elim ((by decide : ¬ ((1 : Fin 2) ≤ 0)) e'.2)
        | rfl
        | exact h
  let T := TopCat.of (AddCircle (1 : ℝ))
  let loop := AddCircle.zsmulLoop (1 : ℝ) 0 1
  let z : T := (0 : ℝ)
  let e : TopCat.of Bool ⟶ TopCat.of I := TopCat.ofHom
    ⟨fun b => if b then 1 else 0, continuous_of_discreteTopology⟩
  let l : TopCat.of I ⟶ T := TopCat.ofHom loop.toContinuousMap
  let k : TopCat.of I ⟶ T := TopCat.ofHom (ContinuousMap.const I z)
  have h₀ : l 0 = z := loop.source
  have h₁ : l 1 = z := loop.target
  have h : e ≫ l = e ≫ k := by
    ext x
    cases x
    · exact h₀
    · exact h₁
  let A := mkSq e e l k h
  let B := mkSq e e k k rfl
  refine ⟨A, B, ⟨NatIso.ofComponents (fun x => Iso.refl _) ?_⟩, ?_⟩
  · rintro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ w
    have hw := leOfHom w
    change x₁ ≤ y₁ ∧ x₂ ≤ y₂ at hw
    simp only [Iso.refl_hom]
    induction x₁ using Fin.cases <;> induction x₂ using Fin.cases <;>
      induction y₁ using Fin.cases <;> induction y₂ using Fin.cases <;>
      first
      | exact False.elim (Fin.succ_ne_zero _ (Fin.le_zero_iff.mp hw.1))
      | exact False.elim (Fin.succ_ne_zero _ (Fin.le_zero_iff.mp hw.2))
      | rfl
      | exact intervalMapsLocalEq l k h₀
      | exact topW.Q.congr_map h
  · intro hz
    let a : Sq := (0, 0)
    let b : Sq := (0, 1)
    let c : Sq := (1, 0)
    let d : Sq := (1, 1)
    let ab : a ⟶ b := homOfLE ⟨by decide, by decide⟩
    let ac : a ⟶ c := homOfLE ⟨by decide, by decide⟩
    let bd : b ⟶ d := homOfLE ⟨by decide, by decide⟩
    let cd : c ⟶ d := homOfLE ⟨by decide, by decide⟩
    let eq (S : Sq ⥤ Grpd.{0, 0}) : S.map ab ⋙ S.map bd = S.map ac ⋙ S.map cd :=
      (S.map_comp ab bd).symm.trans ((S.congr_map (Subsingleton.elim _ _)).trans (S.map_comp ac cd))
    let ob (S : Sq ⥤ Grpd.{0, 0}) (x : S.obj a) : Comma (S.map bd) (S.map cd) :=
      ⟨(S.map ab).obj x, (S.map ac).obj x, eqToHom (Functor.congr_obj (eq S) x)⟩
    let P (S : Sq ⥤ Grpd.{0, 0}) : Prop :=
      ∀ x y, Nonempty (ob S x ⟶ ob S y) → Nonempty (x ⟶ y)
    have invAux {S S' : Sq ⥤ Grpd.{0, 0}}
        (hh : WeaklyEquivalent (fun (_ _ : Grpd.{0, 0}) f => Functor.IsEquivalence f) S S') :
        P S ↔ P S' := by
      induction hh with
      | rel _ _ hs =>
          obtain ⟨f, hf⟩ := hs
          exact squareConnectionInvariant a b c d ab ac bd cd f hf
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    let x : (A ⋙ π).obj a := ⟨false⟩
    let y : (A ⋙ π).obj a := ⟨true⟩
    let p : FundamentalGroupoid.mk (0 : I) ⟶ FundamentalGroupoid.mk (1 : I) :=
      FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk Path.id)
    have hI : ContractibleSpace I :=
      (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).contractibleSpace ⟨0, by norm_num⟩
    have mismatch (w : ob (A ⋙ π) x ⟶ ob (A ⋙ π) y) : False := by
      have hleft : w.left = p := Subsingleton.elim (α := Path.Homotopic.Quotient (0 : I) 1) _ _
      have hright : w.right = p := Subsingleton.elim (α := Path.Homotopic.Quotient (0 : I) 1) _ _
      have hw : (πₘ l).map w.left ≫ eqToHom (congrArg FundamentalGroupoid.mk h₁) =
          eqToHom (congrArg FundamentalGroupoid.mk h₀) ≫ (πₘ k).map w.right := w.w
      rw [hleft, hright] at hw
      have hk : (πₘ k).map p = 𝟙 (FundamentalGroupoid.mk z) := by
        change Path.Homotopic.Quotient.mk (Path.id.map (ContinuousMap.const I z).continuous) =
          Path.Homotopic.Quotient.mk (Path.refl z)
        rfl
      have hl : Path.Homotopic.Quotient.cast ((πₘ l).map p) h₀.symm h₁.symm =
          Path.Homotopic.Quotient.mk loop := by
        change Path.Homotopic.Quotient.cast
          (Path.Homotopic.Quotient.mk (Path.id.map loop.continuous)) h₀.symm h₁.symm = _
        rw [← Path.Homotopic.Quotient.mk_cast]
        congr 1
      let t₀ : FundamentalGroupoid.mk z ⟶ FundamentalGroupoid.mk (l 0) :=
        eqToHom (congrArg FundamentalGroupoid.mk h₀.symm)
      let s₀ : FundamentalGroupoid.mk (l 0) ⟶ FundamentalGroupoid.mk z :=
        eqToHom (congrArg FundamentalGroupoid.mk h₀)
      let s₁ : FundamentalGroupoid.mk (l 1) ⟶ FundamentalGroupoid.mk z :=
        eqToHom (congrArg FundamentalGroupoid.mk h₁)
      have hent : t₀ ≫ (s₀ ≫ (πₘ k).map p) = 𝟙 (FundamentalGroupoid.mk z) := by
        have hs : t₀ ≫ s₀ = 𝟙 (FundamentalGroupoid.mk z) := by
          dsimp only [t₀, s₀]
          rw [eqToHom_trans, eqToHom_refl]
        exact (Category.assoc t₀ s₀ ((πₘ k).map p)).symm.trans
          ((congrArg (fun j => j ≫ (πₘ k).map p) hs).trans ((Category.id_comp _).trans hk))
      have hconj : t₀ ≫ ((πₘ l).map p ≫ s₁) =
          Path.Homotopic.Quotient.cast ((πₘ l).map p) h₀.symm h₁.symm :=
        FundamentalGroupoid.conj_eqToHom (p := (πₘ l).map p) h₀.symm h₁.symm
      have hchange : t₀ ≫ ((πₘ l).map p ≫ s₁) = t₀ ≫ (s₀ ≫ (πₘ k).map p) :=
        congrArg (fun j : FundamentalGroupoid.mk (l 0) ⟶ FundamentalGroupoid.mk z => t₀ ≫ j) hw
      exact windingLoopNontrivial (hl.symm.trans (hconj.symm.trans (hchange.trans hent)))
    have hA : P (A ⋙ π) := by
      rintro ⟨i⟩ ⟨j⟩ ⟨w⟩
      change Bool at i j
      cases i <;> cases j
      · exact ⟨𝟙 _⟩
      · exact (mismatch w).elim
      · exact (mismatch (Comma.isoMk (asIso w.left) (asIso w.right) w.w).inv).elim
      · exact ⟨𝟙 _⟩
    have hB := (invAux hz).mp hA
    have bpath : ob (B ⋙ π) x ⟶ ob (B ⋙ π) y := by
      refine ⟨p, p, ?_⟩
      change (πₘ k).map p ≫ 𝟙 _ = 𝟙 _ ≫ (πₘ k).map p
      simp
    obtain ⟨v⟩ := hB x y ⟨bpath⟩
    change Path.Homotopic.Quotient false true at v
    induction v using Quotient.inductionOn with
    | _ v =>
      have s := (isPreconnected_range v.continuous).subsingleton
      have hh : false = true := s ⟨0, v.source⟩ ⟨1, v.target⟩
      contradiction

open scoped FundamentalGroupoid in
private theorem weakFundamentalEquiv {X Y : TopCat.{0}} {f : X ⟶ Y} (hf : topW f) :
    Functor.IsEquivalence (πₘ f) := by
  refine ⟨⟨fun h => (weakPathHom hf _ _).1 h⟩, ⟨fun h => (weakPathHom hf _ _).2 h⟩, ⟨?_⟩⟩
  intro y
  obtain ⟨x, hx⟩ := hf.1.2 (ZerothHomotopy.mk y.as)
  induction x using Quotient.inductionOn with
  | _ x =>
    have h : ZerothHomotopy.mk (f x) = ZerothHomotopy.mk y.as := hx
    obtain ⟨p⟩ := Quotient.exact h
    exact ⟨⟨x⟩, ⟨(Groupoid.isoEquivHom _ _).symm (FundamentalGroupoid.fromPath (.mk p))⟩⟩

open scoped FundamentalGroupoid in
private theorem weakGroupoidZigzag {D : Type} [Category D] {X Y : D ⥤ TopCat.{0}}
    (h : WeaklyEquivalent topW X Y) :
    WeaklyEquivalent (fun (_ _ : Grpd.{0, 0}) f => Functor.IsEquivalence f) (X ⋙ π) (Y ⋙ π) := by
  induction h with
  | rel _ _ h =>
      obtain ⟨f, hf⟩ := h
      exact .rel _ _ ⟨Functor.whiskerRight f π, fun x => weakFundamentalEquiv (hf x)⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- Lemma 3.15. There exist `A, B : sq → Top` with `hA ≅ hB` in `Ho(Top)^sq` and `A ≄ B`. -/
theorem lemma3_15 :
    ∃ A B : Sq ⥤ TopCat.{0}, Nonempty (A ⋙ topW.Q ≅ B ⋙ topW.Q) ∧
      ¬ WeaklyEquivalent topW A B := by
  obtain ⟨A, B, h, hw⟩ := circleSquares
  exact ⟨A, B, h, fun hz => hw (weakGroupoidZigzag hz)⟩

private theorem isoInterleaved {P : Type} [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
    {C : Type u} [Category C] {X Y : P ⥤ C} (e : X ≅ Y) {δ : P} (h : 0 ≤ δ) :
    Interleaved X Y δ δ := by
  have trip {A B : P ⥤ C} (j : A ≅ B) (r : P) :
      (j.hom.app r ≫ B.map (homOfLE (le_add_of_nonneg_right h))) ≫
        j.inv.app (r + δ) ≫ A.map (homOfLE (le_add_of_nonneg_right h)) =
          A.map (homOfLE (le_add_add h h)) := by
    simp only [Category.assoc, j.inv.naturality_assoc]
    rw [← Category.assoc, ← NatTrans.comp_app, j.hom_inv_id]
    simp only [NatTrans.id_app, Category.id_comp, ← Functor.map_comp]
    rfl
  exact ⟨⟨h, h, e.hom ≫ shiftUnit h Y, e.inv ≫ shiftUnit h X,
    NatTrans.ext (funext (trip e)), NatTrans.ext (funext (trip e.symm))⟩⟩

private theorem groupoidRestrict {P Q : Type} [Category P] [Category Q] (H : Q ⥤ P)
    {X Y : P ⥤ Grpd.{0, 0}}
    (h : WeaklyEquivalent (fun (_ _ : Grpd.{0, 0}) f => Functor.IsEquivalence f) X Y) :
    WeaklyEquivalent (fun (_ _ : Grpd.{0, 0}) f => Functor.IsEquivalence f) (H ⋙ X) (H ⋙ Y) := by
  induction h with
  | rel A B h =>
      obtain ⟨f, hf⟩ := h
      exact .rel _ _ ⟨Functor.whiskerLeft H f, fun q => hf (H.obj q)⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

private theorem groupoidMapEquivalenceIff {P : Type} [Category P] {X Y : P ⥤ Grpd.{0, 0}}
    (h : WeaklyEquivalent (fun (_ _ : Grpd.{0, 0}) f => Functor.IsEquivalence f) X Y)
    {a b : P} (k : a ⟶ b) : Functor.IsEquivalence (X.map k) ↔ Functor.IsEquivalence (Y.map k) := by
  induction h with
  | rel A B h =>
      obtain ⟨f, hf⟩ := h
      have ha : Functor.IsEquivalence (f.app a) := hf a
      have hb : Functor.IsEquivalence (f.app b) := hf b
      have hn : A.map k ⋙ f.app b = f.app a ⋙ B.map k := f.naturality k
      constructor
      · intro hA
        have hc : Functor.IsEquivalence (A.map k ⋙ f.app b) := inferInstance
        have hd : Functor.IsEquivalence (f.app a ⋙ B.map k) := hn ▸ hc
        exact Functor.isEquivalence_of_comp_left (f.app a) (B.map k)
      · intro hB
        have hc : Functor.IsEquivalence (f.app a ⋙ B.map k) := inferInstance
        have hd : Functor.IsEquivalence (A.map k ⋙ f.app b) := hn.symm ▸ hc
        exact Functor.isEquivalence_of_comp_right (A.map k) (f.app b)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem groupoidEquivalenceEqToHom {X Y : Grpd.{0, 0}} (e : X = Y) :
    Functor.IsEquivalence (eqToHom e) := by
  subst Y
  rw [eqToHom_refl, Grpd.id_eq_id]
  infer_instance

open scoped FundamentalGroupoid in
private theorem sampleGroupoidZigzag {P Q : Type} [AddCommGroup P] [PartialOrder P]
    [IsOrderedAddMonoid P] [PartialOrder Q] (H : P ⥤ Q) (S : Q ⥤ P)
    (A B : Q ⥤ TopCat.{0}) {ε : P}
    (h₀ : ∀ i, H.obj (S.obj i) = i)
    (h₁ : ∀ i, H.obj (S.obj i + ε) = i)
    (h₂ : ∀ i, H.obj (S.obj i + ε + ε) = i)
    (h₃ : ∀ i, H.obj (S.obj i + ε + ε + ε) = i)
    (h₄ : ∀ i, H.obj (S.obj i + ε + ε + ε + ε) = i)
    (h : HomotopyInterleaved topW (H ⋙ A) (H ⋙ B) ε ε) :
    WeaklyEquivalent (fun (_ _ : Grpd.{0, 0}) f => Functor.IsEquivalence f) (A ⋙ π) (B ⋙ π) := by
  obtain ⟨X, Y, hX, hY, ⟨J⟩⟩ := h
  let s₁ := S ⋙ translate ε
  let s₂ := s₁ ⋙ translate ε
  have eq₁ : s₁ ⋙ H = 𝟭 Q := CategoryTheory.Functor.ext h₁ (fun _ _ _ => Subsingleton.elim _ _)
  have eq₂ : s₂ ⋙ H = 𝟭 Q := CategoryTheory.Functor.ext h₂ (fun _ _ _ => Subsingleton.elim _ _)
  let f := Functor.whiskerRight (Functor.whiskerLeft s₁ J.f) π
  have hf (i : Q) : Functor.IsEquivalence (f.app i) := by
    let t := S.obj i
    let a := t + ε
    let b := a + ε
    let c := b + ε
    let u := (π).map (J.g.app t)
    let v := (π).map (J.f.app a)
    let w := (π).map (J.g.app b)
    let z := (π).map (J.f.app c)
    have maps {U : Q ⥤ TopCat.{0}} {V : P ⥤ TopCat.{0}}
        (hz : WeaklyEquivalent topW (H ⋙ U) V) {r s : P} (hrs : r ≤ s)
        (he : H.obj r = H.obj s) : Functor.IsEquivalence ((π).map (V.map (homOfLE hrs))) := by
      apply (groupoidMapEquivalenceIff (weakGroupoidZigzag hz) (homOfLE hrs)).mp
      change Functor.IsEquivalence ((π).map (U.map (H.map (homOfLE hrs))))
      have hh : H.map (homOfLE hrs) = eqToHom he := Subsingleton.elim _ _
      rw [hh, eqToHom_map, eqToHom_map]
      exact groupoidEquivalenceEqToHom _
    have compEquiv {T U V : TopCat.{0}} (f : T ⟶ U) (g : U ⟶ V)
        (hfg : Functor.IsEquivalence ((π).map (f ≫ g))) :
        Functor.IsEquivalence ((π).map f ⋙ (π).map g) := by
      have he := ((π).map_comp f g).trans (Grpd.comp_eq_comp ((π).map f) ((π).map g))
      exact he ▸ hfg
    have huv : Functor.IsEquivalence (u ⋙ v) := by
      have e : J.g.app t ≫ J.f.app (t + ε) = Y.map (homOfLE (le_add_add J.hδ J.hε)) :=
        NatTrans.congr_app J.fg t
      apply compEquiv (J.g.app t) (J.f.app (t + ε))
      exact e.symm ▸ maps hY (le_add_add J.hδ J.hε) ((h₀ i).trans (h₂ i).symm)
    have hvw : Functor.IsEquivalence (v ⋙ w) := by
      have e : J.f.app a ≫ J.g.app (a + ε) = X.map (homOfLE (le_add_add J.hε J.hδ)) :=
        NatTrans.congr_app J.gf a
      apply compEquiv (J.f.app a) (J.g.app (a + ε))
      exact e.symm ▸ maps hX (le_add_add J.hε J.hδ) ((h₁ i).trans (h₃ i).symm)
    have hwz : Functor.IsEquivalence (w ⋙ z) := by
      have e : J.g.app b ≫ J.f.app (b + ε) = Y.map (homOfLE (le_add_add J.hδ J.hε)) :=
        NatTrans.congr_app J.fg b
      apply compEquiv (J.g.app b) (J.f.app (b + ε))
      exact e.symm ▸ maps hY (le_add_add J.hδ J.hε) ((h₂ i).trans (h₄ i).symm)
    have hw : Functor.Faithful w := Functor.Faithful.of_comp w z
    have hv : Functor.IsEquivalence v := by
      refine ⟨Functor.Faithful.of_comp v w,
        @Functor.Full.of_comp_faithful _ _ _ _ _ _ v w hvw.full hw, ⟨?_⟩⟩
      intro y
      obtain ⟨x, hx⟩ := Functor.EssSurj.mem_essImage (u ⋙ v) y
      exact ⟨u.obj x, hx⟩
    exact hv
  have hA := groupoidRestrict s₁ (weakGroupoidZigzag hX)
  have hB := groupoidRestrict s₂ (weakGroupoidZigzag hY)
  change WeaklyEquivalent _ ((s₁ ⋙ H) ⋙ A ⋙ π) (s₁ ⋙ X ⋙ π) at hA
  change WeaklyEquivalent _ ((s₂ ⋙ H) ⋙ B ⋙ π) (s₂ ⋙ Y ⋙ π) at hB
  rw [eq₁, Functor.id_comp] at hA
  rw [eq₂, Functor.id_comp] at hB
  exact .trans _ _ _ hA (.trans _ _ _ (.rel _ _ ⟨f, hf⟩) (.symm _ _ hB))

/-- Proposition 3.14. If `m = 2`, there is no constant `c > 0` such that for all `δ > 0` in
`ℝ²`, `δ`-homotopy commutative interleaved `X, Y ∈ Top^{ℝ²}` are `cδ`-homotopy interleaved. -/
theorem proposition3_14 :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ δ : Rm 2, (∀ i, 0 < δ i) → ∀ X Y : Rm 2 ⥤ TopCat.{0},
      HomotopyCommutativeInterleaved topW X Y δ δ →
        HomotopyInterleaved topW X Y (c • δ) (c • δ) := by
  rintro ⟨c, hc, h⟩
  obtain ⟨A, B, ⟨e⟩, hn⟩ := circleSquares
  let bit (r : ℝ) : Fin 2 := if r < 1 then 0 else 1
  have mb : Monotone bit := by
    intro x y hxy
    dsimp [bit]
    by_cases hy : y < 1
    · rw [ite_eq_left hy, ite_eq_left (hxy.trans_lt hy)]
    · rw [ite_eq_right hy]
      split_ifs <;> decide
  let H : Rm 2 ⥤ Sq := Monotone.functor
    (f := fun x : Rm 2 => (bit (x 0), bit (x 1)))
    (fun _ _ le => ⟨mb (le 0), mb (le 1)⟩)
  let S : Sq ⥤ Rm 2 := Monotone.functor
    (f := fun p : Sq => (fun i : Fin 2 => if i = 0 then (p.1.val : ℝ) else p.2.val))
    (by
      intro x y hxy i
      change x.1 ≤ y.1 ∧ x.2 ≤ y.2 at hxy
      change (if i = 0 then (x.1.val : ℝ) else x.2.val) ≤
        (if i = 0 then (y.1.val : ℝ) else y.2.val)
      split_ifs
      · exact_mod_cast (show x.1.val ≤ y.1.val from hxy.1)
      · exact_mod_cast (show x.2.val ≤ y.2.val from hxy.2))
  let δ : Rm 2 := fun _ => 1 / (8 * c)
  let ε : Rm 2 := fun _ => 1 / 8
  have hd (i : Fin 2) : 0 < δ i := div_pos one_pos (mul_pos (by norm_num) hc)
  have he : c • δ = ε := by
    funext i
    change c * (1 / (8 * c)) = 1 / 8
    field_simp [hc.ne']
  have hi := h δ hd (H ⋙ A) (H ⋙ B)
    (isoInterleaved (Functor.isoWhiskerLeft H e) (fun i => (hd i).le))
  rw [he] at hi
  let const (r : ℝ) : Rm 2 := fun _ => r
  have flat (p : Sq) (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1) :
      H.obj (S.obj p + const r) = p := by
    have b (i : Fin 2) : bit ((i.val : ℝ) + r) = i := by
      fin_cases i
      · change bit ((0 : ℝ) + r) = 0
        simp [bit, hr']
      · change bit ((1 : ℝ) + r) = 1
        have hr₁ : ¬ (1 + r < 1) := by linarith
        simp [bit, hr₁]
    change (bit ((p.1.val : ℝ) + r), bit ((if (1 : Fin 2) = 0 then (p.1.val : ℝ)
      else (p.2.val : ℝ)) + r)) = p
    simp only [show (1 : Fin 2) ≠ 0 by decide, ite_false, b]
    rfl
  apply hn
  refine sampleGroupoidZigzag H S A B (ε := ε) ?_ ?_ ?_ ?_ ?_ hi
  · have hzero : const 0 = (0 : Rm 2) := rfl
    simpa only [hzero, add_zero] using fun p => flat p 0 (by norm_num) (by norm_num)
  · intro p
    exact flat p (1 / 8) (by norm_num) (by norm_num)
  · intro p
    have hp : H.obj (S.obj p + (ε + ε)) = p := flat p (1 / 8 + 1 / 8) (by norm_num) (by norm_num)
    simpa only [add_assoc] using hp
  · intro p
    have hp : H.obj (S.obj p + (ε + ε + ε)) = p :=
      flat p (1 / 8 + 1 / 8 + 1 / 8) (by norm_num) (by norm_num)
    simpa only [add_assoc] using hp
  · intro p
    have hp : H.obj (S.obj p + (ε + ε + ε + ε)) = p :=
      flat p (1 / 8 + 1 / 8 + 1 / 8 + 1 / 8) (by norm_num) (by norm_num)
    simpa only [add_assoc] using hp

end P2010_05378
