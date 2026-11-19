import P2112_11901.Basic

open CategoryTheory CategoryTheory.Limits P2410_22242
open scoped NNReal ENNReal

noncomputable section

namespace P2112_11901

variable {n : ℕ} {k : Type} [Field k]

@[reassoc]
private theorem step_comp (M : PM n k) {r s t : Grade n} (hrs : r ≤ s) (hst : s ≤ t) :
    step M hrs ≫ step M hst = step M (hrs.trans hst) := by
  rw [step, step, ← M.map_comp, homOfLE_comp]
  rfl

private theorem step_comp_eq (M : PM n k) {r s s' t : Grade n}
    (hrs : r ≤ s) (hst : s ≤ t) (hrs' : r ≤ s') (hst' : s' ≤ t) :
    step M hrs ≫ step M hst = step M hrs' ≫ step M hst' :=
  (step_comp M hrs hst).trans (step_comp M hrs' hst').symm

private theorem postcompose {C : Type*} [Category* C] {W X Y Z : C} {f : W ⟶ X}
    {g : X ⟶ Y} {u : W ⟶ Y} (h : f ≫ g = u) (p : Y ⟶ Z) :
    f ≫ g ≫ p = u ≫ p :=
  (Category.assoc f g p).symm.trans (congrArg (fun v => v ≫ p) h)

private theorem shift_step (M : PM n k) (a : Grade n) {r s : Grade n} (hrs : r ≤ s) :
    step (shift a M) hrs = step M (add_le_add_left hrs a) := rfl

@[reassoc]
private theorem shifted_naturality {M N : PM n k} {a r s : Grade n}
    (f : M ⟶ shift a N) (hrs : r ≤ s) :
    step M hrs ≫ f.app s = f.app r ≫ step N (add_le_add_left hrs a) :=
  f.naturality (homOfLE hrs)

private theorem iso_round_trip {M N M' : PM n k} {a b : Grade n} (h : AsymInterleaving M N a b)
    (e : M ≅ M') (r : Grade n) :
    e.inv.app r ≫ (h.forward.app r ≫ h.backward.app (r + a)) ≫ e.hom.app (r + a + b) =
      step M' (show r ≤ r + a + b from
        (le_add_of_nonneg_right h.nonnegLeft).trans (le_add_of_nonneg_right h.nonnegRight)) := by
  have hr : r ≤ r + a + b :=
    (le_add_of_nonneg_right h.nonnegLeft).trans (le_add_of_nonneg_right h.nonnegRight)
  have he : step M' hr ≫ e.inv.app (r + a + b) = e.inv.app r ≫ step M hr :=
    e.inv.naturality (homOfLE hr)
  calc
    _ = (e.inv.app r ≫ step M hr) ≫ e.hom.app (r + a + b) :=
      (congrArg (fun f => e.inv.app r ≫ f ≫ e.hom.app (r + a + b))
        (h.forward_backward r)).trans (Category.assoc _ _ _).symm
    _ = _ := by rw [← he, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

/-- Section 2, p. 7. Interleavings transfer across isomorphisms. Results used: naturality. -/
theorem interleaved_of_iso {M N M' N' : PM n k} (e : M ≅ M') (e' : N ≅ N')
    {ε : ℝ≥0} (h : Interleaved M N ε) : Interleaved M' N' ε := by
  obtain ⟨h⟩ := h
  refine ⟨⟨h.nonnegLeft, h.nonnegRight, e.inv ≫ h.forward ≫ shiftMap _ e'.hom,
    e'.inv ≫ h.backward ≫ shiftMap _ e.hom, ?_, ?_⟩⟩
  · intro r
    change (e.inv.app r ≫ h.forward.app r ≫ e'.hom.app (r + diagonal n ε)) ≫
      (e'.inv.app (r + diagonal n ε) ≫ h.backward.app (r + diagonal n ε) ≫
        e.hom.app (r + diagonal n ε + diagonal n ε)) = _
    have hr := iso_round_trip h e r
    dsimp only [shift, Functor.comp_obj, translate, Monotone.functor_obj, OrderHom.coe_mk] at hr ⊢
    simpa only [Category.assoc, Iso.hom_inv_id_app_assoc] using hr
  · intro r
    change (e'.inv.app r ≫ h.backward.app r ≫ e.hom.app (r + diagonal n ε)) ≫
      (e.inv.app (r + diagonal n ε) ≫ h.forward.app (r + diagonal n ε) ≫
        e'.hom.app (r + diagonal n ε + diagonal n ε)) = _
    let h' : AsymInterleaving N M (diagonal n ε) (diagonal n ε) :=
      ⟨h.nonnegRight, h.nonnegLeft, h.backward, h.forward, h.backward_forward, h.forward_backward⟩
    have hr := iso_round_trip h' e' r
    dsimp only [shift, Functor.comp_obj, translate, Monotone.functor_obj, OrderHom.coe_mk] at hr ⊢
    simpa only [Category.assoc, Iso.hom_inv_id_app_assoc] using hr

private theorem extend_round_trip {M N : PM n k} {a b a' b' : Grade n}
    (h : AsymInterleaving M N a b) (ha : a ≤ a') (hb : b ≤ b') (r : Grade n) :
    (h.forward.app r ≫ step N (add_le_add_right ha r)) ≫
      (h.backward.app (r + a') ≫ step M (add_le_add_right hb (r + a'))) =
      step M (show r ≤ r + a' + b' from
        (le_add_of_nonneg_right (h.nonnegLeft.trans ha)).trans
          (le_add_of_nonneg_right (h.nonnegRight.trans hb))) := by
  have hn := shifted_naturality_assoc h.backward (add_le_add_right ha r)
    (step M (add_le_add_right hb (r + a')))
  have hr := h.forward_backward r
  dsimp only [shift, Functor.comp_obj, translate, Monotone.functor_obj, OrderHom.coe_mk] at hn hr ⊢
  simp only [Category.assoc, hn, step_comp]
  rw [← Category.assoc, hr, step_comp]

/-- Section 2, p. 7. Enlarging a scalar shift preserves interleavings. Results used: naturality. -/
theorem interleaved_mono {M N : PM n k} {ε δ : ℝ≥0} (h : Interleaved M N ε) (hle : ε ≤ δ) :
    Interleaved M N δ := by
  obtain ⟨h⟩ := h
  have hd : diagonal n ε ≤ diagonal n δ := fun _ => NNReal.coe_le_coe.mpr hle
  let extend (X : PM n k) : shift (diagonal n ε) X ⟶ shift (diagonal n δ) X :=
    { app := fun r => step X (add_le_add_right hd r)
      naturality := fun r s f =>
        step_comp_eq X (add_le_add_left (leOfHom f) _) (add_le_add_right hd s)
          (add_le_add_right hd r) (add_le_add_left (leOfHom f) _) }
  refine ⟨⟨h.nonnegLeft.trans hd, h.nonnegRight.trans hd, h.forward ≫ extend N,
    h.backward ≫ extend M, ?_, ?_⟩⟩
  · exact extend_round_trip h hd hd
  · let h' : AsymInterleaving N M (diagonal n ε) (diagonal n ε) :=
      ⟨h.nonnegRight, h.nonnegLeft, h.backward, h.forward, h.backward_forward, h.forward_backward⟩
    exact extend_round_trip h' hd hd

private theorem compose_round_trip {M N X : PM n k} {a b c d u v : Grade n}
    (h : AsymInterleaving M N a b) (g : AsymInterleaving N X c d)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hf : ∀ r, r + a + c ≤ r + u)
    (hg : ∀ r, r + d + b ≤ r + v) (r : Grade n) :
    (h.forward.app r ≫ g.forward.app (r + a) ≫ step X (hf r)) ≫
      (g.backward.app (r + u) ≫ h.backward.app (r + u + d) ≫ step M (hg (r + u))) =
      step M (show r ≤ r + u + v from
        (le_add_of_nonneg_right hu).trans (le_add_of_nonneg_right hv)) := by
  have hN := shifted_naturality_assoc g.backward (hf r)
    (h.backward.app (r + u + d) ≫ step M (hg (r + u)))
  have hcd : r + a ≤ r + a + c + d :=
    (le_add_of_nonneg_right g.nonnegLeft).trans (le_add_of_nonneg_right g.nonnegRight)
  have hle := hcd.trans (add_le_add_left (hf r) d)
  have hX := postcompose (g.forward_backward (r + a))
    (step N (add_le_add_left (hf r) d) ≫ h.backward.app (r + u + d) ≫ step M (hg (r + u)))
  have hr := postcompose (h.forward_backward r)
    (step M ((add_le_add_left hle b).trans (hg (r + u))))
  have hM := shifted_naturality_assoc h.backward hle (step M (hg (r + u)))
  dsimp only [shift, Functor.comp_obj, translate, Monotone.functor_obj, OrderHom.coe_mk] at hN hX hr hM ⊢
  simp only [Category.assoc, hN, hX, step_comp_assoc, hM, hr, step_comp]

/-- Corollary 3.2, p. 9. Asymmetric interleavings compose. Results used: naturality. -/
theorem asymInterleaving_trans {M N X : PM n k} {a b c d : Grade n}
    (h : AsymInterleaving M N a b) (g : AsymInterleaving N X c d) :
    Nonempty (AsymInterleaving M X (a + c) (b + d)) := by
  let combine {A B C : PM n k} {s t u : Grade n} (f : A ⟶ shift s B) (g : B ⟶ shift t C)
      (hle : ∀ r, r + s + t ≤ r + u) : A ⟶ shift u C :=
    { app := fun r => f.app r ≫ g.app (r + s) ≫ step C (hle r)
      naturality := fun r q m => by
        change step A (leOfHom m) ≫ (f.app q ≫ g.app (q + s) ≫ step C (hle q)) =
          (f.app r ≫ g.app (r + s) ≫ step C (hle r)) ≫ step (shift u C) (leOfHom m)
        have hf := shifted_naturality_assoc f (leOfHom m) (g.app (q + s) ≫ step C (hle q))
        have hg := shifted_naturality_assoc g (add_le_add_left (leOfHom m) s) (step C (hle q))
        simp only [shift_step]
        dsimp only [shift, Functor.comp_obj, translate, Monotone.functor_obj, OrderHom.coe_mk] at hf hg ⊢
        simp only [Category.assoc, hf, hg, step_comp] }
  have hf (r : Grade n) : r + a + c ≤ r + (a + c) := (add_assoc r a c).le
  have hg (r : Grade n) : r + d + b ≤ r + (b + d) := by rw [add_assoc, add_comm d b]
  have hu : 0 ≤ a + c := add_nonneg h.nonnegLeft g.nonnegLeft
  have hv : 0 ≤ b + d := add_nonneg h.nonnegRight g.nonnegRight
  refine ⟨⟨hu, hv, combine h.forward g.forward hf, combine g.backward h.backward hg, ?_, ?_⟩⟩
  · exact compose_round_trip h g hu hv hf hg
  · let g' : AsymInterleaving X N d c :=
      ⟨g.nonnegRight, g.nonnegLeft, g.backward, g.forward, g.backward_forward, g.forward_backward⟩
    let h' : AsymInterleaving N M b a :=
      ⟨h.nonnegRight, h.nonnegLeft, h.backward, h.forward, h.backward_forward, h.forward_backward⟩
    exact compose_round_trip g' h' hv hu hg hf

private theorem biproduct_round_trip {I : Type} [Fintype I] {M N : I → PM n k}
    {a b : Grade n} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : ∀ i, AsymInterleaving (M i) (N i) a b)
    (f : ⨁ M ⟶ shift a (⨁ N)) (g : ⨁ N ⟶ shift b (⨁ M))
    (hf : ∀ i, biproduct.ι M i ≫ f = (h i).forward ≫ shiftMap a (biproduct.ι N i))
    (hg : ∀ i, biproduct.ι N i ≫ g = (h i).backward ≫ shiftMap b (biproduct.ι M i))
    (r : Grade n) : f.app r ≫ g.app (r + a) = step (⨁ M) (show r ≤ r + a + b from
      (le_add_of_nonneg_right ha).trans (le_add_of_nonneg_right hb)) := by
  have hcomp : f ≫ shiftMap a g = shiftUnit (⨁ M) ha ≫ shiftMap a (shiftUnit (⨁ M) hb) := by
    apply biproduct.hom_ext'
    intro i
    ext1
    funext s
    have hfi : (biproduct.ι M i).app s ≫ f.app s =
        (h i).forward.app s ≫ (biproduct.ι N i).app (s + a) :=
      congrArg (fun t : M i ⟶ shift a (⨁ N) => t.app s) (hf i)
    have hgi : (biproduct.ι N i).app (s + a) ≫ g.app (s + a) =
        (h i).backward.app (s + a) ≫ (biproduct.ι M i).app (s + a + b) :=
      congrArg (fun t : N i ⟶ shift b (⨁ M) => t.app (s + a)) (hg i)
    have hs : s ≤ s + a + b :=
      (le_add_of_nonneg_right ha).trans (le_add_of_nonneg_right hb)
    change (biproduct.ι M i).app s ≫ f.app s ≫ g.app (s + a) =
      (biproduct.ι M i).app s ≫ step (⨁ M) (le_add_of_nonneg_right ha) ≫
        step (⨁ M) (le_add_of_nonneg_right hb)
    have hi := postcompose ((h i).forward_backward s) ((biproduct.ι M i).app (s + a + b))
    dsimp only [shift, Functor.comp_obj, translate, Monotone.functor_obj, OrderHom.coe_mk] at hfi hgi hi ⊢
    rw [← Category.assoc, hfi, Category.assoc, hgi, hi, step_comp]
    exact (biproduct.ι M i).naturality (homOfLE hs)
  exact (congrArg (fun t : ⨁ M ⟶ shift a (shift b (⨁ M)) => t.app r) hcomp).trans
    (step_comp (⨁ M) (le_add_of_nonneg_right ha) (le_add_of_nonneg_right hb))

/-- Corollary 3.2, p. 9. Asymmetric interleavings of finitely many summands induce one on
biproducts. Results used: biproduct identities and naturality. -/
theorem asymInterleaving_biproduct {I : Type} [Fintype I] (M N : I → PM n k) (a b : Grade n)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : ∀ i, Nonempty (AsymInterleaving (M i) (N i) a b)) :
    Nonempty (AsymInterleaving (⨁ M) (⨁ N) a b) := by
  let h' (i : I) := Classical.choice (h i)
  let f : ⨁ M ⟶ shift a (⨁ N) :=
    biproduct.desc fun i => (h' i).forward ≫ shiftMap a (biproduct.ι N i)
  let g : ⨁ N ⟶ shift b (⨁ M) :=
    biproduct.desc fun i => (h' i).backward ≫ shiftMap b (biproduct.ι M i)
  have hf (i : I) : biproduct.ι M i ≫ f = (h' i).forward ≫ shiftMap a (biproduct.ι N i) :=
    biproduct.ι_desc _ _
  have hg (i : I) : biproduct.ι N i ≫ g = (h' i).backward ≫ shiftMap b (biproduct.ι M i) :=
    biproduct.ι_desc _ _
  refine ⟨⟨ha, hb, f, g, biproduct_round_trip ha hb h' f g hf hg, ?_⟩⟩
  let h'' (i : I) : AsymInterleaving (N i) (M i) b a :=
    ⟨hb, ha, (h' i).backward, (h' i).forward, (h' i).backward_forward, (h' i).forward_backward⟩
  exact biproduct_round_trip hb ha h'' g f hg hf

/-- Corollary 3.2, p. 9. Shifting a module by a vector between zero and `b` is a
`(0,b)`-interleaving. Results used: functoriality of the structure maps. -/
theorem asymInterleaving_shift (M : PM n k) {a b : Grade n} (ha : 0 ≤ a) (hab : a ≤ b) :
    Nonempty (AsymInterleaving M (shift a M) 0 b) := by
  have hforward (r : Grade n) : r ≤ r + 0 + a := by
    rw [add_zero]
    exact le_add_of_nonneg_right ha
  let f : M ⟶ shift 0 (shift a M) :=
    { app := fun r => step M (hforward r)
      naturality := fun r s h =>
        step_comp_eq M (leOfHom h) (hforward s) (hforward r)
          (add_le_add_left (add_le_add_left (leOfHom h) 0) a) }
  let g : shift a M ⟶ shift b M :=
    { app := fun r => step M (add_le_add_right hab r)
      naturality := fun r s h =>
        step_comp_eq M (add_le_add_left (leOfHom h) a) (add_le_add_right hab s)
          (add_le_add_right hab r) (add_le_add_left (leOfHom h) b) }
  refine ⟨⟨le_rfl, ha.trans hab, f, g, ?_, ?_⟩⟩
  · intro r
    exact step_comp M (hforward r) (add_le_add_right hab (r + 0))
  · intro r
    rw [shift_step]
    exact step_comp M (add_le_add_right hab r) (hforward (r + b))

/-- Section 2, p. 7. The interleaving distance satisfies the triangle inequality.
Results used: `asymInterleaving_trans` and infimum arithmetic. -/
theorem interleavingDist_triangle (M N X : PM n k) :
    interleavingDist M X ≤ interleavingDist M N + interleavingDist N X := by
  unfold interleavingDist
  apply ENNReal.le_iInf₂_add_iInf₂
  rintro ε ⟨h⟩ δ ⟨g⟩
  have hd : diagonal n ε + diagonal n δ = diagonal n (ε + δ) := rfl
  have hi : Interleaved M X (ε + δ) := by
    unfold Interleaved Interleaving
    rw [← hd]
    exact asymInterleaving_trans h g
  rw [← ENNReal.coe_add]
  exact iInf_le_of_le (ε + δ) (iInf_le _ hi)

end P2112_11901
