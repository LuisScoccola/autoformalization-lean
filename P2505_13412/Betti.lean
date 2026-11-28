import P2505_13412.EndCurves

open CategoryTheory CategoryTheory.Limits P2410_22242 P2208_00300 P2506_01828
open scoped Classical BigOperators ZeroObject ENat

noncomputable section

namespace P2505_13412

variable {k : Type} [Field k]

def southwest (p : Grade2) : Grade2 := p - xyGrade
def southeast (p : Grade2) : Grade2 := p - yGrade
def northwest (p : Grade2) : Grade2 := p - xGrade

abbrev southwestFiber (M : Rep2 k) (p : Grade2) := M.obj (southwest p)
abbrev southeastFiber (M : Rep2 k) (p : Grade2) := M.obj (southeast p)
abbrev northwestFiber (M : Rep2 k) (p : Grade2) := M.obj (northwest p)

theorem southwest_le_southeast (p : Grade2) : southwest p ≤ southeast p := by
  change p.1 - 1 ≤ p.1 - 0 ∧ p.2 - 1 ≤ p.2 - 1
  omega

theorem southwest_le_northwest (p : Grade2) : southwest p ≤ northwest p := by
  change p.1 - 1 ≤ p.1 - 1 ∧ p.2 - 1 ≤ p.2 - 0
  omega

def koszulD2 (M : Rep2 k) (p : Grade2) :
    southwestFiber M p →ₗ[k] (northwestFiber M p × southeastFiber M p) :=
  (M.map (homOfLE (southwest_le_northwest p))).hom.prod
    (-(M.map (homOfLE (southwest_le_southeast p))).hom)

def koszulD1 (M : Rep2 k) (p : Grade2) :
    (northwestFiber M p × southeastFiber M p) →ₗ[k] M.obj p :=
  (xMap M).app p |>.hom.coprod ((yMap M).app p).hom

/-- Lemma 5.2, pp. 23–24. The commuting square supplies the Koszul relation. -/
theorem koszulD1_comp_D2 (M : Rep2 k) (p : Grade2) :
    (koszulD1 M p).comp (koszulD2 M p) = 0 := by
  ext v
  change (M.map (homOfLE (sub_le_self p xGrade_nonneg))).hom
      ((M.map (homOfLE (southwest_le_northwest p))).hom v) +
    (M.map (homOfLE (sub_le_self p yGrade_nonneg))).hom
      (-(M.map (homOfLE (southwest_le_southeast p))).hom v) = 0
  erw [map_neg, ← sub_eq_add_neg]
  apply sub_eq_zero.mpr
  have h : M.map (homOfLE (southwest_le_northwest p)) ≫ (xMap M).app p =
      M.map (homOfLE (southwest_le_southeast p)) ≫ (yMap M).app p := by
    change M.map (homOfLE (southwest_le_northwest p)) ≫
        M.map (homOfLE (sub_le_self p xGrade_nonneg)) =
      M.map (homOfLE (southwest_le_southeast p)) ≫ M.map (homOfLE (sub_le_self p yGrade_nonneg))
    erw [← M.map_comp, ← M.map_comp]
    exact congrArg M.map (Subsingleton.elim _ _)
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) v

def koszulH1 (M : Rep2 k) (p : Grade2) :
    Submodule k (LinearMap.ker (koszulD1 M p)) :=
  (koszulD2 M p).range.comap (koszulD1 M p).ker.subtype

/-- Lemma 5.2, pp. 23–24. Grade-wise Betti numbers come from the local Koszul homology. -/
def koszulBetti (M : Rep2 k) (i : ℕ) (p : Grade2) : ℕ :=
  match i with
  | 0 => Module.finrank k (M.obj p ⧸ (koszulD1 M p).range)
  | 1 => Module.finrank k ((koszulD1 M p).ker ⧸ koszulH1 M p)
  | 2 => Module.finrank k (koszulD2 M p).ker
  | _ + 3 => 0

private theorem square_submodule_finrank {V : Type} [AddCommGroup V] [Module k V]
    {A B : Submodule k V} (h : A = B) : Module.finrank k A = Module.finrank k B :=
  congrArg (fun S : Submodule k V => Module.finrank k S) h

private theorem square_app_kernel_range {A B : Rep2 k} (f : A ⟶ B) (p : Grade2) :
    ((kernel.ι f).app p).hom.range = (f.app p).hom.ker := by
  let E := (evaluation Grade2 (ModuleCat k)).obj p
  let i : (kernel f).obj p ≅ ModuleCat.of k (f.app p).hom.ker :=
    PreservesKernel.iso E f ≪≫ ModuleCat.kernelIsoKer (f.app p)
  have h : i.inv ≫ (kernel.ι f).app p = ModuleCat.ofHom (f.app p).hom.ker.subtype := by
    change ((PreservesKernel.iso E f ≪≫ _).inv) ≫ E.map (kernel.ι f) = _
    rw [Iso.trans_inv, Category.assoc, PreservesKernel.iso_inv_ι]
    exact ModuleCat.kernelIsoKer_inv_kernel_ι (f.app p)
  have hh := congrArg ModuleCat.Hom.hom h
  change ((kernel.ι f).app p).hom.comp i.inv.hom = (f.app p).hom.ker.subtype at hh
  have hi : i.inv.hom.range = ⊤ := LinearMap.range_eq_top.mpr i.toLinearEquiv.symm.surjective
  rw [← Submodule.range_subtype (f.app p).hom.ker, ← hh,
    LinearMap.range_comp_of_range_eq_top _ hi]

private theorem koszul_d1_natural {A B : Rep2 k} (f : A ⟶ B) (r : Grade2) :
    (f.app r).hom.comp (koszulD1 A r) = (koszulD1 B r).comp
      (((f.app (northwest r)).hom).prodMap ((f.app (southeast r)).hom)) := by
  apply LinearMap.ext
  rintro ⟨u, v⟩
  change (f.app r).hom (_ + _) = _ + _
  exact (map_add _ _ _).trans (congrArg₂ (· + ·) (naturality_apply f _ _) (naturality_apply f _ _))

private theorem koszul_d2_natural {A B : Rep2 k} (f : A ⟶ B) (r : Grade2) :
    (((f.app (northwest r)).hom).prodMap ((f.app (southeast r)).hom)).comp (koszulD2 A r) =
      (koszulD2 B r).comp (f.app (southwest r)).hom := by
  apply LinearMap.ext
  intro u
  apply Prod.ext
  · exact naturality_apply f _ u
  · change (f.app (southeast r)).hom (-_) = -_
    exact (map_neg _ _).trans (congrArg Neg.neg (naturality_apply f _ u))

private theorem koszul_free_rad {I : Type} (g : I → Grade2) (r : Grade2)
    (v : (free k I g).obj r) :
    v ∈ (koszulD1 (free k I g) r).range ↔ ∀ i, g i = r → v.val i = 0 := by
  let P := free k I g
  let X := ((xMap P).app r).hom
  let Y := ((yMap P).app r).hom
  constructor
  · rintro ⟨⟨u, w⟩, rfl⟩ i hi
    change u.val i + w.val i = 0
    have hu := (Finsupp.mem_supported' _ _).mp u.property i (by
      change ¬ g i ≤ northwest r
      rw [hi]
      intro h
      have := h.1
      change r.1 ≤ r.1 - 1 at this
      omega)
    have hw := (Finsupp.mem_supported' _ _).mp w.property i (by
      change ¬ g i ≤ southeast r
      rw [hi]
      intro h
      have := h.2
      change r.2 ≤ r.2 - 1 at this
      omega)
    rw [hu, hw, add_zero]
  · intro hv
    refine mem_of_gens_supp (𝟙 P) r _ v fun i hi hvi => ?_
    have hne : g i ≠ r := fun h => hvi (hv i h)
    have hs : g i ≤ northwest r ∨ g i ≤ southeast r := by
      change (g i).1 ≤ r.1 - 1 ∧ (g i).2 ≤ r.2 - 0 ∨ (g i).1 ≤ r.1 - 0 ∧ (g i).2 ≤ r.2 - 1
      have := hi.1
      have := hi.2
      by_contra! h
      exact hne (Prod.ext (by omega) (by omega))
    rw [show (koszulD1 P r).range = X.range ⊔ Y.range from LinearMap.range_coprod _ _]
    rcases hs with h | h
    · apply le_sup_left (a := X.range) (b := Y.range)
      refine ⟨(P.map (homOfLE h)).hom (gen I g i), ?_⟩
      apply Subtype.ext
      rfl
    · apply le_sup_right (a := X.range) (b := Y.range)
      refine ⟨(P.map (homOfLE h)).hom (gen I g i), ?_⟩
      apply Subtype.ext
      rfl

private theorem koszul_free_zero {I : Type} [Finite I] (g : I → Grade2) (r : Grade2) :
    koszulBetti (free k I g) 0 r = fiberCard g r := by
  let S : Set I := {i | g i = r}
  let F : (free k I g).obj r →ₗ[k] (S →₀ k) :=
    (Finsupp.lsubtypeDomain (R := k) (M := k) S).comp
    (Finsupp.supported k k {i | g i ≤ r}).subtype
  have hs : Function.Surjective F := by
    intro w
    let e := Finsupp.supportedEquivFinsupp (M := k) (R := k) S
    let v := e.symm w
    refine ⟨⟨v.val, fun i hi => le_of_eq (v.property hi)⟩, ?_⟩
    exact e.apply_symm_apply w
  have hk : F.ker = (koszulD1 (free k I g) r).range := by
    ext v
    rw [LinearMap.mem_ker, koszul_free_rad]
    constructor
    · intro hv i hi
      exact congrArg (fun f : S →₀ k => f ⟨i, hi⟩) hv
    · intro hv
      ext i
      exact hv i.val i.property
  have h := (F.quotKerEquivOfSurjective hs).finrank_eq
  rw [hk] at h
  change Module.finrank k ((free k I g).obj r ⧸ (koszulD1 (free k I g) r).range) = _
  let : Fintype S := Fintype.ofFinite S
  exact h.trans ((Module.finrank_finsupp_self k).trans Nat.card_eq_fintype_card.symm)

private theorem koszul_cover_zero {M : Rep2 k} {I : Type} {g : I → Grade2}
    (f : free k I g ⟶ M) (hf : IsCover f) (r : Grade2) : koszulBetti M 0 r = fiberCard g r := by
  let : Finite I := hf.1
  let P := free k I g
  let A := (koszulD1 P r).range
  let B := (koszulD1 M r).range
  have hs (s : Grade2) : Function.Surjective (f.app s).hom := LinearMap.range_eq_top.mp (hf.2.1 s)
  have hD (u : P.obj (northwest r)) (v : P.obj (southeast r)) :
      (f.app r).hom (koszulD1 P r (u, v)) =
        koszulD1 M r ((f.app (northwest r)).hom u, (f.app (southeast r)).hom v) :=
    LinearMap.congr_fun (koszul_d1_natural f r) (u, v)
  have hc : A ≤ B.comap (f.app r).hom := by
    rintro _ ⟨⟨u, v⟩, rfl⟩
    exact ⟨_, (hD u v).symm⟩
  have hk : B.comap (f.app r).hom ≤ A := by
    rintro z ⟨⟨u, v⟩, huv⟩
    obtain ⟨a, ha⟩ := hs (northwest r) u
    obtain ⟨b, hb⟩ := hs (southeast r) v
    let w := koszulD1 P r (a, b)
    have hw : (f.app r).hom w = (f.app r).hom z := by rw [hD, ha, hb]; exact huv
    have hzw : z - w ∈ A := by
      apply (koszul_free_rad g r _).mpr
      intro i hi
      exact ker_le_rad hf i r hi (z - w) (by rw [map_sub, hw, sub_self])
    simpa only [sub_add_cancel] using A.add_mem hzw (show w ∈ A from ⟨(a, b), rfl⟩)
  let q := B.mkQ.comp (f.app r).hom
  have hq : q.ker = A := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
    exact le_antisymm hk hc
  have he := (q.quotKerEquivOfSurjective (B.mkQ_surjective.comp (hs r))).finrank_eq
  rw [hq] at he
  exact he.symm.trans (koszul_free_zero g r)

private theorem koszul_free_exact {I : Type} (g : I → Grade2) (r : Grade2) :
    (koszulD2 (free k I g) r).range = (koszulD1 (free k I g) r).ker := by
  let P := free k I g
  apply le_antisymm (LinearMap.range_le_ker_iff.mpr (koszulD1_comp_D2 P r))
  rintro ⟨u, v⟩ h
  have huv : u.val = -v.val := by
    have hw : koszulD1 P r (u, v) = 0 := h
    have h' := congrArg (fun w : P.obj r => w.val) hw
    change u.val + v.val = 0 at h'
    exact eq_neg_of_add_eq_zero_left h'
  have hs : u.val ∈ Finsupp.supported k k {j | g j ≤ southwest r} := by
    intro j hj
    have hu : g j ≤ northwest r := u.property hj
    have hv : g j ≤ southeast r := v.property (Finsupp.mem_support_iff.mpr (fun h0 =>
      (Finsupp.mem_support_iff.mp hj) (by rw [huv]; change -(v.val j) = 0; rw [h0, neg_zero])))
    exact ⟨hu.1, hv.2⟩
  refine ⟨⟨u.val, hs⟩, Prod.ext (Subtype.ext rfl) (Subtype.ext ?_)⟩
  change -u.val = v.val
  simpa only [neg_neg] using congrArg Neg.neg huv

private theorem koszul_d2_inj_of_mono_free {M : Rep2 k} {I : Type} {g : I → Grade2}
    (f : M ⟶ free k I g) [Mono f] (r : Grade2) : Function.Injective (koszulD2 M r) := by
  intro a b h
  let p := (f.app (southwest r)).hom
  have hp : Function.Injective p := (ModuleCat.mono_iff_injective _).mp inferInstance
  apply hp
  apply Subtype.ext
  have h' := congrArg Prod.fst (congrArg (fun w =>
    ((f.app (northwest r)).hom.prodMap (f.app (southeast r)).hom) w) h)
  have hn := LinearMap.congr_fun (koszul_d2_natural f r)
  have hh : (koszulD2 (free k I g) r (p a)).1 = (koszulD2 (free k I g) r (p b)).1 :=
    (congrArg Prod.fst (hn a)).symm.trans (h'.trans (congrArg Prod.fst (hn b)))
  exact congrArg (fun w : northwestFiber (free k I g) r => w.val) hh

private theorem koszul_two_of_mono_free {M : Rep2 k} {I : Type} {g : I → Grade2}
    (f : M ⟶ free k I g) [Mono f] (r : Grade2) : koszulBetti M 2 r = 0 := by
  change Module.finrank k (koszulD2 M r).ker = 0
  rw [LinearMap.ker_eq_bot.mpr (koszul_d2_inj_of_mono_free f r)]
  exact Module.finrank_zero_of_subsingleton

private theorem koszul_one_dim (M : Rep2 k) (hM : PFD M) (r : Grade2) :
    koszulBetti M 1 r + Module.finrank k (koszulD2 M r).range =
      Module.finrank k (koszulD1 M r).ker := by
  let : Module.Finite k (northwestFiber M r) := hM (northwest r)
  let : Module.Finite k (southeastFiber M r) := hM (southeast r)
  let D := (koszulD1 M r).ker
  have hle : (koszulD2 M r).range ≤ D := LinearMap.range_le_ker_iff.mpr (koszulD1_comp_D2 M r)
  have hm : (koszulH1 M r).map D.subtype = (koszulD2 M r).range :=
    Submodule.map_comap_eq_of_le (by rw [Submodule.range_subtype]; exact hle)
  have h := (Submodule.equivMapOfInjective D.subtype Subtype.val_injective (koszulH1 M r)).finrank_eq.trans
    (square_submodule_finrank hm)
  rw [← h]
  exact (koszulH1 M r).finrank_quotient_add_finrank

private theorem koszul_euler (M : Rep2 k) (hM : PFD M) (r : Grade2) :
    koszulBetti M 0 r + Module.finrank k (northwestFiber M r × southeastFiber M r) + koszulBetti M 2 r =
      koszulBetti M 1 r + Module.finrank k (southwestFiber M r) + Module.finrank k (M.obj r) := by
  let : Module.Finite k (M.obj r) := hM r
  let : Module.Finite k (northwestFiber M r) := hM (northwest r)
  let : Module.Finite k (southeastFiber M r) := hM (southeast r)
  let : Module.Finite k (southwestFiber M r) := hM (southwest r)
  have h0 : koszulBetti M 0 r + Module.finrank k (koszulD1 M r).range = Module.finrank k (M.obj r) :=
    (koszulD1 M r).range.finrank_quotient_add_finrank
  have h1 := koszul_one_dim M hM r
  have hr1 := (koszulD1 M r).finrank_range_add_finrank_ker
  have hr2 : Module.finrank k (koszulD2 M r).range + koszulBetti M 2 r = Module.finrank k (southwestFiber M r) :=
    (koszulD2 M r).finrank_range_add_finrank_ker
  omega

private theorem koszul_shift_cover {M : Rep2 k} {I : Type} {g : I → Grade2}
    (f : free k I g ⟶ M) (hf : IsCover f) (r : Grade2) :
    koszulBetti M 1 r = koszulBetti (kernel f) 0 r ∧
      koszulBetti M 2 r = koszulBetti (kernel f) 1 r := by
  let : Finite I := hf.1
  let P := free k I g
  let K := kernel f
  let ι := kernel.ι f
  have hP (s : Grade2) : Module.Finite k (P.obj s) :=
    inferInstanceAs (Module.Finite k (Finsupp.supported k k {i | g i ≤ s}))
  have hfs (s : Grade2) : Function.Surjective (f.app s).hom := LinearMap.range_eq_top.mp (hf.2.1 s)
  have hι (s : Grade2) : Function.Injective (ι.app s).hom := (ModuleCat.mono_iff_injective _).mp inferInstance
  have hK (s : Grade2) : Module.Finite k (K.obj s) := Module.Finite.of_injective _ (hι s)
  have hM (s : Grade2) : Module.Finite k (M.obj s) := Module.Finite.of_surjective _ (hfs s)
  have hd (s : Grade2) : Module.finrank k (M.obj s) + Module.finrank k (K.obj s) =
      Module.finrank k (P.obj s) := by
    have he := (f.app s).hom.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (hfs s), finrank_top, ← square_app_kernel_range] at he
    rw [← (LinearEquiv.ofInjective _ (hι s)).finrank_eq] at he
    exact he
  let F := (f.app (northwest r)).hom.prodMap (f.app (southeast r)).hom
  let T := (ι.app (northwest r)).hom.prodMap (ι.app (southeast r)).hom
  have hT : Function.Injective T := fun x y h => Prod.ext
    (hι (northwest r) (congrArg Prod.fst h)) (hι (southeast r) (congrArg Prod.snd h))
  have hTF : T.range = F.ker := by
    dsimp only [T, F]
    rw [LinearMap.range_prodMap, LinearMap.ker_prodMap, square_app_kernel_range, square_app_kernel_range]
  let fZ := F.comp (koszulD1 P r).ker.subtype
  have hfZ : fZ.range = (koszulD2 M r).range := by
    rw [LinearMap.range_comp, Submodule.range_subtype, ← koszul_free_exact, ← LinearMap.range_comp]
    rw [koszul_d2_natural f r, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr (hfs _))]
  let S := (koszulD1 K r).ker
  let iZ : S →ₗ[k] (koszulD1 P r).ker := (T.comp S.subtype).codRestrict _ (fun z => by
    have hn : (ι.app r).hom (koszulD1 K r z.val) = koszulD1 P r (T z.val) :=
      LinearMap.congr_fun (koszul_d1_natural ι r) z.val
    change koszulD1 P r (T z.val) = 0
    rw [← hn, show koszulD1 K r z.val = 0 from z.property, map_zero])
  have hiZ : Function.Injective iZ := fun x y h => Subtype.ext (hT (congrArg Subtype.val h))
  have hiZr : iZ.range = fZ.ker := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      change T x.val ∈ F.ker
      rw [← hTF]
      exact ⟨_, rfl⟩
    · intro hz
      have hz' : z.val ∈ F.ker := hz
      rw [← hTF] at hz'
      obtain ⟨v, hv⟩ := hz'
      have h : v ∈ S := by
        change koszulD1 K r v = 0
        apply hι r
        have hn : (ι.app r).hom (koszulD1 K r v) = koszulD1 P r (T v) :=
          LinearMap.congr_fun (koszul_d1_natural ι r) v
        rw [map_zero, hn, hv]
        exact z.property
      exact ⟨⟨v, h⟩, Subtype.ext hv⟩
  have heP : (koszulD2 P r).range = (koszulD1 P r).ker := koszul_free_exact g r
  have h1P : koszulBetti P 1 r = 0 := by
    have h := koszul_one_dim P hP r
    rw [heP] at h
    omega
  have h2P := koszul_two_of_mono_free (𝟙 P) r
  have h2K := koszul_two_of_mono_free ι r
  have hz2 : Module.finrank k (koszulD2 M r).range + koszulBetti M 2 r =
      Module.finrank k (southwestFiber M r) := (koszulD2 M r).finrank_range_add_finrank_ker
  have hzr := fZ.finrank_range_add_finrank_ker
  rw [hfZ, ← hiZr, ← (LinearEquiv.ofInjective iZ hiZ).finrank_eq, ← heP] at hzr
  have hP2 : Module.finrank k (koszulD2 P r).range = Module.finrank k (southwestFiber P r) := by
    change Module.finrank k (koszulD2 P r).ker = 0 at h2P
    simpa only [h2P, add_zero] using (koszulD2 P r).finrank_range_add_finrank_ker
  have hK2 : Module.finrank k (koszulD2 K r).range = Module.finrank k (southwestFiber K r) := by
    change Module.finrank k (koszulD2 K r).ker = 0 at h2K
    simpa only [h2K, add_zero] using (koszulD2 K r).finrank_range_add_finrank_ker
  have hshift : koszulBetti M 2 r = koszulBetti K 1 r := by
    have h : koszulBetti K 1 r + Module.finrank k (southwestFiber K r) =
        Module.finrank k (koszulD1 K r).ker := by rw [← hK2]; exact koszul_one_dim K hK r
    have hs : Module.finrank k (southwestFiber M r) + Module.finrank k (southwestFiber K r) =
        Module.finrank k (southwestFiber P r) := hd (southwest r)
    have hz : Module.finrank k (koszulD2 M r).range + Module.finrank k (koszulD1 K r).ker =
        Module.finrank k (southwestFiber P r) := hzr.trans hP2
    clear * - h hs hz hz2
    omega
  refine ⟨?_, hshift⟩
  have hEP := koszul_euler P hP r
  have hEK := koszul_euler K hK r
  have hEM := koszul_euler M hM r
  have h0 : koszulBetti M 0 r = koszulBetti P 0 r :=
    (koszul_cover_zero f hf r).trans (koszul_free_zero g r).symm
  have h2P' : koszulBetti P 2 r = 0 := h2P
  have h2K' : koszulBetti K 2 r = 0 := h2K
  simp only [Module.finrank_prod] at hEP hEK hEM
  have hn := hd (northwest r)
  have he := hd (southeast r)
  have hw := hd (southwest r)
  have hr := hd r
  change Module.finrank k (northwestFiber M r) + Module.finrank k (northwestFiber K r) =
    Module.finrank k (northwestFiber P r) at hn
  change Module.finrank k (southeastFiber M r) + Module.finrank k (southeastFiber K r) =
    Module.finrank k (southeastFiber P r) at he
  change Module.finrank k (southwestFiber M r) + Module.finrank k (southwestFiber K r) =
    Module.finrank k (southwestFiber P r) at hw
  change koszulBetti M 1 r = koszulBetti K 0 r
  omega

private theorem koszul_tail {M : Rep2 k} (C : Resolution M) (n : ℕ) (hC : C.IsMinRes (n + 1)) :
    ∃ C' : Resolution (kernel C.ε), C'.IsMinRes n ∧
      ∀ i r, fiberCard (C'.g i) r = fiberCard (C.g (i + 1)) r := by
  have hcomp : C.d 0 ≫ C.ε = 0 := by
    apply NatTrans.ext
    funext r
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (C.ε.app r).hom (((C.d 0).app r).hom x) = 0
    have hm : ((C.d 0).app r).hom x ∈ ((C.d 0).app r).hom.range := ⟨x, rfl⟩
    rw [(hC.2.2 0 (by omega)).2.1 r] at hm
    exact (mem_kerAt_zero C r _).mp hm
  let ι := kernel.ι C.ε
  let ε := kernel.lift C.ε (C.d 0) hcomp
  have hε : ε ≫ ι = C.d 0 := kernel.lift_ι _ _ _
  have hι (r : Grade2) : Function.Injective (ι.app r).hom := (ModuleCat.mono_iff_injective _).mp inferInstance
  have hker (r : Grade2) : (ε.app r).hom.ker = ((C.d 0).app r).hom.ker := by
    ext x
    change (ε.app r).hom x = 0 ↔ ((C.d 0).app r).hom x = 0
    rw [← comp_eq_apply hε r x, ← map_zero (ι.app r).hom]
    exact (hι r).eq_iff.symm
  have hc (r : Grade2) : (ι.app r).hom.range = C.kerAt 0 r := square_app_kernel_range C.ε r
  let C' : Resolution (kernel C.ε) := ⟨fun i => C.I (i + 1), fun i => C.g (i + 1), ε, fun i => C.d (i + 1)⟩
  refine ⟨C', ⟨fun i hi => hC.1 _ (by omega), ?_, ?_⟩, fun _ _ => rfl⟩
  · obtain ⟨hfin, hcov, hmin⟩ := hC.2.2 0 (by omega)
    refine ⟨hfin, ?_, ?_⟩
    · intro r
      apply LinearMap.range_eq_top.mpr
      intro y
      have hy : (ι.app r).hom y ∈ ((C.d 0).app r).hom.range := by
        rw [hcov r, ← hc r]
        exact ⟨y, rfl⟩
      obtain ⟨x, hx⟩ := hy
      exact ⟨x, hι r ((comp_eq_apply hε r x).trans hx)⟩
    · intro J _ h π hπ
      apply hmin J h (π ≫ ι)
      intro r
      change ((ι.app r).hom.comp (π.app r).hom).range = C.kerAt 0 r
      rw [LinearMap.range_comp_of_range_eq_top _ (hπ r), hc]
  · intro i hi
    cases i with
    | zero =>
      have hh : C'.kerAt 0 = C.kerAt 1 := funext hker
      change IsMinCover (C.d 1) (C'.kerAt 0)
      rw [hh]
      exact hC.2.2 1 (by omega)
    | succ i => exact hC.2.2 (i + 2) (by omega)

/-- Section 2.4, p. 11. Local Koszul homology computes the generator multiplicities of a minimal free resolution. -/
theorem koszul_eq_minimal_generators (M : Rep2 k) (C : Resolution M) (n i : ℕ) (hC : C.IsMinRes n) (hi : i ≤ n)
    (p : Grade2) : koszulBetti M i p = fiberCard (C.g i) p := by
  induction i generalizing M n with
  | zero => exact koszul_cover_zero C.ε hC.2.1 p
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨C', hC', hg⟩ := koszul_tail C n hC
      rw [← hg i p, ← ih (kernel C.ε) C' n hC' (by omega)]
      cases i with
      | zero => exact (koszul_shift_cover C.ε hC.2.1 p).1
      | succ i =>
        cases i with
        | zero => exact (koszul_shift_cover C.ε hC.2.1 p).2
        | succ i =>
          cases i with
          | zero => exact (koszul_two_of_mono_free (kernel.ι C.ε) p).symm
          | succ i => rfl

abbrev UnitSquare := Fin 2 × Fin 2

scoped instance : SmallCategory UnitSquare := Preorder.smallCategory UnitSquare

def localSquare (p : Grade2) : UnitSquare →o Grade2 where
  toFun q := (p.1 - 1 + (q.1.val : ℤ), p.2 - 1 + (q.2.val : ℤ))
  monotone' := by
    intro a b h
    change p.1 - 1 + (a.1.val : ℤ) ≤ p.1 - 1 + (b.1.val : ℤ) ∧
      p.2 - 1 + (a.2.val : ℤ) ≤ p.2 - 1 + (b.2.val : ℤ)
    exact ⟨add_le_add_right (Int.ofNat_le.mpr h.1) _, add_le_add_right (Int.ofNat_le.mpr h.2) _⟩

inductive SquareKind
  | a | b | c | d | e | f | g | h | i | j | k
  deriving DecidableEq

def SquareKind.vertices (J : SquareKind) : Finset UnitSquare :=
  match J with
  | .a => {(0, 0)}
  | .b => {(1, 0)}
  | .c => {(0, 1)}
  | .d => {(1, 1)}
  | .e => {(0, 0), (0, 1)}
  | .f => {(0, 0), (1, 0)}
  | .g => {(0, 1), (1, 1)}
  | .h => {(1, 0), (1, 1)}
  | .i => {(0, 0), (1, 0), (0, 1)}
  | .j => {(1, 1), (1, 0), (0, 1)}
  | .k => Finset.univ

/-- Lemma 5.1, p. 23. Each listed support is convex in the square. -/
theorem SquareKind.convex (J : SquareKind) :
    ∀ a b c : UnitSquare, a ∈ J.vertices → c ∈ J.vertices → a ≤ b → b ≤ c → b ∈ J.vertices := by
  cases J <;> decide

def SquareKind.rep (J : SquareKind) (k : Type) [Field k] : PMod UnitSquare k :=
  (⟨(↑J.vertices : Set UnitSquare), fun {_ _ _} => J.convex _ _ _⟩ : ConvexSupport UnitSquare).module k

def squareSum (k : Type) [Field k] (m : SquareKind → ℕ) : PMod UnitSquare k :=
  ∐ fun j : Σ J : SquareKind, Fin (m J) => j.1.rep k

private theorem squareKind_finite : Finite SquareKind := by
  let code : SquareKind → Fin 11 := fun J => match J with
    | .a => 0 | .b => 1 | .c => 2 | .d => 3 | .e => 4 | .f => 5
    | .g => 6 | .h => 7 | .i => 8 | .j => 9 | .k => 10
  apply Finite.of_injective code
  intro J K
  cases J <;> cases K <;> decide

private theorem rank_of_coordinates {I X Y : Type} [Fintype I]
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    {A B : I → Type} [∀ i, AddCommGroup (A i)] [∀ i, Module k (A i)]
    [∀ i, AddCommGroup (B i)] [∀ i, Module k (B i)] [∀ i, Module.Finite k (B i)]
    (u : X ≃ₗ[k] ∀ i, A i) (v : Y ≃ₗ[k] ∀ i, B i)
    (f : X →ₗ[k] Y) (g : ∀ i, A i →ₗ[k] B i)
    (h : ∀ (x : X) (i : I), v (f x) i = g i (u x i)) :
    Module.finrank k f.range = ∑ i, Module.finrank k (g i).range := by
  let E : f.range ≃ₗ[k] (∀ i, (g i).range) :=
    { toFun := fun y i => ⟨v y.val i, by
        obtain ⟨x, hx⟩ := y.property
        exact ⟨u x i, (h x i).symm.trans (congrArg (fun z => v z i) hx)⟩⟩
      invFun := fun z => ⟨v.symm (fun i => (z i).val), by
        choose a ha using fun i => (z i).property
        refine ⟨u.symm a, v.injective ?_⟩
        funext i
        rw [h, u.apply_symm_apply, v.apply_symm_apply]
        exact ha i⟩
      left_inv := fun y => Subtype.ext (v.symm_apply_apply y.val)
      right_inv := fun z => funext fun i => Subtype.ext (congrFun (v.apply_symm_apply _) i)
      map_add' := fun x y => funext fun i => Subtype.ext (congrFun (v.map_add x.val y.val) i)
      map_smul' := fun a y => funext fun i => Subtype.ext (congrFun (v.map_smul a y.val) i) }
  exact E.finrank_eq.trans (Module.finrank_pi_fintype k)

private theorem coproduct_coordinates {P I : Type} [PartialOrder P] [Finite I]
    (F : I → PMod P k) :
    ∃ c : ∀ p, ((∐ F).obj p) ≃ₗ[k] ((i : I) → (F i).obj p),
      ∀ ⦃p q⦄ (r : p ⟶ q) (z : (∐ F).obj p) (i : I),
        c q (((∐ F).map r).hom z) i = ((F i).map r).hom (c p z i) := by
  let A (p : P) (i : I) := (F i).obj p
  let C (p : P) : (∐ F).obj p ≅ ModuleCat.of k ((i : I) → A p i) :=
    sigmaObjIso F p ≪≫ (biproduct.isoCoproduct (A p)).symm ≪≫ ModuleCat.biproductIsoPi (A p)
  let ρ (i : I) : ∐ F ⟶ F i :=
    Sigma.desc fun j => if h : j = i then eqToHom (congrArg F h) else 0
  have hπ (p : P) (i : I) :
      (ModuleCat.biproductIsoPi (A p)).hom ≫ ModuleCat.ofHom (LinearMap.proj i) = biproduct.π (A p) i := by
    erw [← ModuleCat.biproductIsoPi_inv_comp_π (A p) i]
    exact Iso.hom_inv_id_assoc (ModuleCat.biproductIsoPi (A p)) _
  have hc (p : P) (i : I) : (C p).hom ≫ ModuleCat.ofHom (LinearMap.proj i) = (ρ i).app p := by
    apply (cancel_epi (sigmaObjIso F p).inv).mp
    apply Sigma.hom_ext
    intro j
    change Sigma.ι (A p) j ≫ (sigmaObjIso F p).inv ≫
        ((sigmaObjIso F p).hom ≫ (biproduct.isoCoproduct (A p)).inv ≫
          (ModuleCat.biproductIsoPi (A p)).hom) ≫ ModuleCat.ofHom (LinearMap.proj i) =
      Sigma.ι (A p) j ≫ (sigmaObjIso F p).inv ≫ (ρ i).app p
    simp only [Category.assoc, hπ, Iso.inv_hom_id_assoc,
      biproduct.isoCoproduct_inv, Sigma.ι_comp_desc_assoc]
    erw [← Category.assoc (Sigma.ι (A p) j) (sigmaObjIso F p).inv,
      ι_comp_sigmaObjIso_inv, ← NatTrans.comp_app]
    by_cases h : j = i
    · subst j
      rw [biproduct.ι_π_self]
      change 𝟙 (A p i) = (Sigma.ι F i ≫ ρ i).app p
      dsimp only [ρ]
      rw [Sigma.ι_comp_desc]
      simp only [dite_eq_left rfl, eqToHom_refl]
      rfl
    · rw [biproduct.ι_π_ne _ h]
      change 0 = (Sigma.ι F j ≫ ρ i).app p
      dsimp only [ρ]
      rw [Sigma.ι_comp_desc]
      rw [dite_eq_right h]
      rfl
  refine ⟨fun p => (C p).toLinearEquiv, ?_⟩
  intro p q r z i
  have happ (p : P) (w : (∐ F).obj p) : (C p).toLinearEquiv w i = ((ρ i).app p).hom w :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (hc p i)) w
  rw [happ, happ]
  exact naturality_apply (ρ i) r z

private theorem support_fiber_finrank (U : ConvexSupport UnitSquare) (q : UnitSquare) :
    Module.finrank k ((U.module k).obj q) = if q ∈ U.set then 1 else 0 := by
  change Module.finrank k (U.value k q) = _
  by_cases h : q ∈ U.set
  · rw [square_submodule_finrank (show U.value k q = ⊤ from ite_eq_left h),
      finrank_top, Module.finrank_self, ite_eq_left h]
  · rw [square_submodule_finrank (show U.value k q = ⊥ from ite_eq_right h), finrank_bot, ite_eq_right h]

private theorem square_support_finrank (J : SquareKind) (q : UnitSquare) :
    Module.finrank k ((J.rep k).obj q) = if q ∈ J.vertices then 1 else 0 := by
  let U : ConvexSupport UnitSquare := ⟨↑J.vertices, fun {_ _ _} => J.convex _ _ _⟩
  have h := support_fiber_finrank (k := k) U q
  by_cases hq : q ∈ J.vertices
  · rw [ite_eq_left (show q ∈ U.set from hq)] at h
    rw [ite_eq_left hq]
    exact h
  · rw [ite_eq_right (show q ∉ U.set from hq)] at h
    rw [ite_eq_right hq]
    exact h

private theorem support_arrow_range (U : ConvexSupport UnitSquare) {p q : UnitSquare} (r : p ⟶ q) :
    (((U.module k).map r).hom).range = if p ∈ U.set ∧ q ∈ U.set then ⊤ else ⊥ := by
  change ((U.map r).hom).range = _
  by_cases hp : p ∈ U.set <;> by_cases hq : q ∈ U.set
  · rw [ite_eq_left ⟨hp, hq⟩]
    apply LinearMap.range_eq_top.mpr
    intro y
    refine ⟨⟨y.val, by simp [ConvexSupport.value, hp]⟩, ?_⟩
    apply Subtype.ext
    rw [U.map_coe]
    exact ite_eq_left hq
  · rw [ite_eq_right (fun h => hq h.2)]
    apply LinearMap.range_eq_bot.mpr
    ext x
    rw [U.map_coe]
    exact ite_eq_right hq
  · rw [ite_eq_right (fun h => hp h.1)]
    apply LinearMap.range_eq_bot.mpr
    ext x
    rw [U.map_coe, ite_eq_left hq]
    exact U.value_coe_eq_zero hp x
  · rw [ite_eq_right (fun h => hq h.2)]
    apply LinearMap.range_eq_bot.mpr
    ext x
    rw [U.map_coe]
    exact ite_eq_right hq

private theorem support_arrow_rank (U : ConvexSupport UnitSquare) {p q : UnitSquare} (r : p ⟶ q) :
    Module.finrank k ((U.module k).map r).hom.range =
      if p ∈ U.set ∧ q ∈ U.set then 1 else 0 := by
  by_cases h : p ∈ U.set ∧ q ∈ U.set
  · rw [square_submodule_finrank ((support_arrow_range U r).trans (ite_eq_left h)),
      finrank_top, support_fiber_finrank, ite_eq_left h.2, ite_eq_left h]
  · rw [square_submodule_finrank ((support_arrow_range U r).trans (ite_eq_right h)), finrank_bot,
      ite_eq_right h]

private theorem support_in_rank (U : ConvexSupport UnitSquare) {p q t : UnitSquare}
    (r : p ⟶ t) (s : q ⟶ t) :
    Module.finrank k (((U.module k).map r).hom.coprod ((U.module k).map s).hom).range =
      if (p ∈ U.set ∨ q ∈ U.set) ∧ t ∈ U.set then 1 else 0 := by
  let P := (p ∈ U.set ∨ q ∈ U.set) ∧ t ∈ U.set
  have he : (((U.module k).map r).hom.coprod ((U.module k).map s).hom).range = if P then ⊤ else ⊥ := by
    rw [LinearMap.range_coprod, support_arrow_range, support_arrow_range]
    by_cases hp : p ∈ U.set <;> by_cases hq : q ∈ U.set <;>
      by_cases ht : t ∈ U.set <;> simp [P, hp, hq, ht]
  change _ = if P then 1 else 0
  by_cases h : P
  · rw [square_submodule_finrank (he.trans (ite_eq_left h)), finrank_top, support_fiber_finrank,
      ite_eq_left h.2, ite_eq_left h]
  · rw [square_submodule_finrank (he.trans (ite_eq_right h)), finrank_bot, ite_eq_right h]

private theorem support_out_rank (U : ConvexSupport UnitSquare) {p q t : UnitSquare}
    (r : p ⟶ q) (s : p ⟶ t) :
    Module.finrank k (((U.module k).map r).hom.prod (-((U.module k).map s).hom)).range =
      if p ∈ U.set ∧ (q ∈ U.set ∨ t ∈ U.set) then 1 else 0 := by
  let f := ((U.module k).map r).hom
  let g := ((U.module k).map s).hom
  let : Module.Finite k ((U.module k).obj p) := inferInstanceAs (Module.Finite k (U.value k p))
  have hr := support_arrow_rank (k := k) U r
  have hs := support_arrow_rank (k := k) U s
  change Module.finrank k (f.prod (-g)).range = _
  by_cases h : p ∈ U.set ∧ (q ∈ U.set ∨ t ∈ U.set)
  · rw [ite_eq_left h]
    have hp := support_fiber_finrank (k := k) U p
    rw [ite_eq_left h.1] at hp
    have hk : (f.prod (-g)).ker = ⊥ := by
      have hf : f.ker = ⊥ ∨ g.ker = ⊥ := by
        rcases h.2 with hq | ht
        · left
          apply (Submodule.finrank_eq_zero.mp _)
          have hd := LinearMap.finrank_range_add_finrank_ker f
          rw [hp, show Module.finrank k f.range = 1 from hr.trans (ite_eq_left ⟨h.1, hq⟩)] at hd
          omega
        · right
          apply (Submodule.finrank_eq_zero.mp _)
          have hd := LinearMap.finrank_range_add_finrank_ker g
          rw [hp, show Module.finrank k g.range = 1 from hs.trans (ite_eq_left ⟨h.1, ht⟩)] at hd
          omega
      rw [LinearMap.ker_prod, LinearMap.ker_neg]
      rcases hf with hf | hg
      · rw [hf, bot_inf_eq]
      · rw [hg, inf_bot_eq]
    have hd := LinearMap.finrank_range_add_finrank_ker (f.prod (-g))
    rw [hk, finrank_bot, Nat.add_zero, hp] at hd
    exact hd
  · have hf : f = 0 := LinearMap.range_eq_bot.mp ((support_arrow_range U r).trans
      (ite_eq_right fun h' => h ⟨h'.1, Or.inl h'.2⟩))
    have hg : g = 0 := LinearMap.range_eq_bot.mp ((support_arrow_range U s).trans
      (ite_eq_right fun h' => h ⟨h'.1, Or.inr h'.2⟩))
    have hz : f.prod (-g) = 0 := by
      rw [hf, hg]
      ext z <;> simp
    rw [square_submodule_finrank (LinearMap.range_eq_bot.mpr hz), finrank_bot, ite_eq_right h]

private theorem square_multiplicity_sum (_F : Fintype SquareKind) (m f : SquareKind → ℕ) :
    (∑ j : Σ J : SquareKind, Fin (m J), f j.1) =
      m .a * f .a + m .b * f .b + m .c * f .c + m .d * f .d + m .e * f .e + m .f * f .f +
        m .g * f .g + m .h * f .h + m .i * f .i + m .j * f .j + m .k * f .k := by
  have he : (Finset.univ : Finset SquareKind) = {.a, .b, .c, .d, .e, .f, .g, .h, .i, .j, .k} := by
    ext J
    cases J <;> simp
  rw [Fintype.sum_sigma, he]
  simp [Finset.sum_insert, add_assoc]

private theorem support_indicator_eq (P : Prop) [Decidable P] :
    @ite ℕ P (Classical.propDecidable P) 1 0 = if P then 1 else 0 := by
  by_cases h : P <;> simp [h]

private theorem support_sum_ranks {I : Type} [Fintype I] (Q : PMod UnitSquare k)
    (U : I → ConvexSupport UnitSquare) (e : Q ≅ ∐ fun i => (U i).module k) :
    let n (P : Prop) := @ite ℕ P (Classical.propDecidable P) 1 0
    (∀ q, Module.finrank k (Q.obj q) = ∑ i, n (q ∈ (U i).set)) ∧
    (∀ {q r : UnitSquare} (s : q ⟶ r), Module.finrank k (Q.map s).hom.range =
      ∑ i, n (q ∈ (U i).set ∧ r ∈ (U i).set)) ∧
    (∀ {q r t : UnitSquare} (s : q ⟶ t) (w : r ⟶ t),
      Module.finrank k ((Q.map s).hom.coprod (Q.map w).hom).range =
        ∑ i, n ((q ∈ (U i).set ∨ r ∈ (U i).set) ∧ t ∈ (U i).set)) ∧
    (∀ {q r t : UnitSquare} (s : q ⟶ r) (w : q ⟶ t),
      Module.finrank k ((Q.map s).hom.prod (-(Q.map w).hom)).range =
        ∑ i, n (q ∈ (U i).set ∧ (r ∈ (U i).set ∨ t ∈ (U i).set))) := by
  let n (P : Prop) := @ite ℕ P (Classical.propDecidable P) 1 0
  let F (i : I) := (U i).module k
  let A (q : UnitSquare) (i : I) := (F i).obj q
  have (q : UnitSquare) (i : I) : Module.Finite k (A q i) :=
    inferInstanceAs (Module.Finite k ((U i).value k q))
  obtain ⟨E, hE⟩ := coproduct_coordinates F
  let C (q : UnitSquare) : Q.obj q ≃ₗ[k] ((i : I) → A q i) :=
    (e.app q).toLinearEquiv.trans (E q)
  have hC {q r : UnitSquare} (s : q ⟶ r) (z : Q.obj q) (i : I) :
      C r ((Q.map s).hom z) i = ((F i).map s).hom (C q z i) := by
    change E r ((e.hom.app r).hom ((Q.map s).hom z)) i = _
    erw [naturality_apply e.hom s z, hE]
    rfl
  have hf (q : UnitSquare) : Module.finrank k (Q.obj q) =
      ∑ i : I, n (q ∈ (U i).set) := by
    rw [(C q).finrank_eq, Module.finrank_pi_fintype]
    exact Finset.sum_congr rfl fun i _ => (support_fiber_finrank (U i) q).trans (support_indicator_eq _).symm
  have hr {q r : UnitSquare} (s : q ⟶ r) : Module.finrank k ((Q.map s).hom.range) =
      ∑ i : I, n (q ∈ (U i).set ∧ r ∈ (U i).set) := by
    rw [rank_of_coordinates (C q) (C r) (Q.map s).hom (fun i => ((F i).map s).hom) (hC s)]
    exact Finset.sum_congr rfl fun i _ => (support_arrow_rank (U i) s).trans (support_indicator_eq _).symm
  let C₂ (q r : UnitSquare) : (Q.obj q × Q.obj r) ≃ₗ[k] ((i : I) → A q i × A r i) :=
    { toFun := fun z i => (C q z.1 i, C r z.2 i)
      invFun := fun z => ((C q).symm (fun i => (z i).1), (C r).symm (fun i => (z i).2))
      left_inv := fun z => Prod.ext ((C q).symm_apply_apply z.1) ((C r).symm_apply_apply z.2)
      right_inv := fun z => funext fun i => Prod.ext (congrFun ((C q).apply_symm_apply _) i)
        (congrFun ((C r).apply_symm_apply _) i)
      map_add' := fun a b => funext fun i => Prod.ext (congrFun ((C q).map_add a.1 b.1) i)
        (congrFun ((C r).map_add a.2 b.2) i)
      map_smul' := fun c a => funext fun i => Prod.ext (congrFun ((C q).map_smul c a.1) i)
        (congrFun ((C r).map_smul c a.2) i) }
  have hin {q r t : UnitSquare} (s : q ⟶ t) (w : r ⟶ t) :
      Module.finrank k (((Q.map s).hom.coprod (Q.map w).hom).range) =
      ∑ i : I, n ((q ∈ (U i).set ∨ r ∈ (U i).set) ∧ t ∈ (U i).set) := by
    rw [rank_of_coordinates (C₂ q r) (C t) ((Q.map s).hom.coprod (Q.map w).hom)
      (fun i => ((F i).map s).hom.coprod ((F i).map w).hom)]
    · exact Finset.sum_congr rfl fun i _ => (support_in_rank (U i) s w).trans (support_indicator_eq _).symm
    · intro z i
      change C t ((Q.map s).hom z.1 + (Q.map w).hom z.2) i =
        ((F i).map s).hom (C q z.1 i) + ((F i).map w).hom (C r z.2 i)
      rw [map_add]
      change C t ((Q.map s).hom z.1) i + C t ((Q.map w).hom z.2) i = _
      rw [hC, hC]
  have hout {q r t : UnitSquare} (s : q ⟶ r) (w : q ⟶ t) :
      Module.finrank k (((Q.map s).hom.prod (-(Q.map w).hom)).range) =
      ∑ i : I, n (q ∈ (U i).set ∧ (r ∈ (U i).set ∨ t ∈ (U i).set)) := by
    rw [rank_of_coordinates (C q) (C₂ r t) ((Q.map s).hom.prod (-(Q.map w).hom))
      (fun i => ((F i).map s).hom.prod (-((F i).map w).hom))]
    · exact Finset.sum_congr rfl fun i _ => (support_out_rank (U i) s w).trans (support_indicator_eq _).symm
    · intro z i
      change (C r ((Q.map s).hom z) i, C t (-((Q.map w).hom z)) i) =
        (((F i).map s).hom (C q z i), -(((F i).map w).hom (C q z i)))
      rw [map_neg]
      change (C r ((Q.map s).hom z) i, -(C t ((Q.map w).hom z) i)) = _
      rw [hC, hC]
  exact ⟨hf, @hr, @hin, @hout⟩

private theorem square_ranks_of_iso (Q : PMod UnitSquare k) (m : SquareKind → ℕ)
    (e : Q ≅ squareSum k m)
    (u : ((0, 0) : UnitSquare) ⟶ (0, 1)) (v : ((0, 0) : UnitSquare) ⟶ (1, 0))
    (x : ((0, 1) : UnitSquare) ⟶ (1, 1)) (y : ((1, 0) : UnitSquare) ⟶ (1, 1))
    (d : ((0, 0) : UnitSquare) ⟶ (1, 1)) :
    Module.finrank k ((Q.map x).hom.range) = m .g + m .j + m .k ∧
    Module.finrank k ((Q.map y).hom.range) = m .h + m .j + m .k ∧
    Module.finrank k ((Q.map d).hom.range) = m .k ∧
    Module.finrank k (((Q.map x).hom.coprod (Q.map y).hom).range) = m .g + m .h + m .j + m .k ∧
    Module.finrank k (((Q.map u).hom.prod (-(Q.map v).hom)).range) = m .e + m .f + m .i + m .k ∧
    Module.finrank k (Q.obj (0, 0)) = m .a + m .e + m .f + m .i + m .k ∧
    Module.finrank k (Q.obj (0, 1)) = m .c + m .e + m .g + m .i + m .j + m .k ∧
    Module.finrank k (Q.obj (1, 0)) = m .b + m .f + m .h + m .i + m .j + m .k ∧
    Module.finrank k (Q.obj (1, 1)) = m .d + m .g + m .h + m .j + m .k ∧
    Module.finrank k ((Q.map u).hom.range) = m .e + m .i + m .k ∧
    Module.finrank k ((Q.map v).hom.range) = m .f + m .i + m .k := by
  let : Finite SquareKind := squareKind_finite
  let : Fintype SquareKind := Fintype.ofFinite SquareKind
  let U (J : SquareKind) : ConvexSupport UnitSquare := ⟨↑J.vertices, fun {_ _ _} => J.convex _ _ _⟩
  let n (P : Prop) := @ite ℕ P (Classical.propDecidable P) 1 0
  obtain ⟨hf, hr, hin, hout⟩ := support_sum_ranks Q (fun i : Σ J : SquareKind, Fin (m J) => U i.1) e
  let hm := square_multiplicity_sum inferInstance m
  rw [hr, hr, hr, hin, hout, hf, hf, hf, hf, hr, hr]
  erw [hm (fun J => n ((0, 1) ∈ (U J).set ∧ (1, 1) ∈ (U J).set)),
    hm (fun J => n ((1, 0) ∈ (U J).set ∧ (1, 1) ∈ (U J).set)),
    hm (fun J => n ((0, 0) ∈ (U J).set ∧ (1, 1) ∈ (U J).set)),
    hm (fun J => n (((0, 1) ∈ (U J).set ∨ (1, 0) ∈ (U J).set) ∧ (1, 1) ∈ (U J).set)),
    hm (fun J => n ((0, 0) ∈ (U J).set ∧ ((0, 1) ∈ (U J).set ∨ (1, 0) ∈ (U J).set))),
    hm (fun J => n ((0, 0) ∈ (U J).set)), hm (fun J => n ((0, 1) ∈ (U J).set)),
    hm (fun J => n ((1, 0) ∈ (U J).set)), hm (fun J => n ((1, 1) ∈ (U J).set)),
    hm (fun J => n ((0, 0) ∈ (U J).set ∧ (0, 1) ∈ (U J).set)),
    hm (fun J => n ((0, 0) ∈ (U J).set ∧ (1, 0) ∈ (U J).set))]
  simp [n, U, SquareKind.vertices]

private theorem square_multiplicity_unique (M : PMod UnitSquare k) (m n : SquareKind → ℕ)
    (em : M ≅ squareSum k m) (en : M ≅ squareSum k n) : m = n := by
  let u : ((0, 0) : UnitSquare) ⟶ (0, 1) := homOfLE (by decide)
  let v : ((0, 0) : UnitSquare) ⟶ (1, 0) := homOfLE (by decide)
  let x : ((0, 1) : UnitSquare) ⟶ (1, 1) := homOfLE (by decide)
  let y : ((1, 0) : UnitSquare) ⟶ (1, 1) := homOfLE (by decide)
  let z : ((0, 0) : UnitSquare) ⟶ (1, 1) := homOfLE (by decide)
  obtain ⟨mx, my, mz, m₁, m₂, ma, mc, mb, md, mu, mv⟩ := square_ranks_of_iso M m em u v x y z
  obtain ⟨nx, ny, nz, n₁, n₂, na, nc, nb, nd, nu, nv⟩ := square_ranks_of_iso M n en u v x y z
  have hx := mx.symm.trans nx
  have hy := my.symm.trans ny
  have hz := mz.symm.trans nz
  have h₁ := m₁.symm.trans n₁
  have h₂ := m₂.symm.trans n₂
  have ha := ma.symm.trans na
  have hc := mc.symm.trans nc
  have hb := mb.symm.trans nb
  have hd := md.symm.trans nd
  have hu := mu.symm.trans nu
  have hv := mv.symm.trans nv
  funext J
  cases J <;> omega

private theorem square_arrow_cases
    (E : ∀ ⦃p q : UnitSquare⦄, (p ⟶ q) → Prop)
    (hi : ∀ p : UnitSquare, E (homOfLE (le_refl p)))
    (hu : E (homOfLE (show ((0, 0) : UnitSquare) ≤ (0, 1) by decide)))
    (hv : E (homOfLE (show ((0, 0) : UnitSquare) ≤ (1, 0) by decide)))
    (hx : E (homOfLE (show ((0, 1) : UnitSquare) ≤ (1, 1) by decide)))
    (hy : E (homOfLE (show ((1, 0) : UnitSquare) ≤ (1, 1) by decide)))
    (hz : E (homOfLE (show ((0, 0) : UnitSquare) ≤ (1, 1) by decide))) :
    ∀ ⦃p q : UnitSquare⦄ (r : p ⟶ q), E r := by
  rintro ⟨a, b⟩ ⟨c, d⟩ r
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d
  all_goals
    first
    | exact hi _
    | exact hu
    | exact hv
    | exact hx
    | exact hy
    | exact hz
    | exact False.elim (by have h := leOfHom r; revert h; decide)

private theorem square_retract_of_values (M : PMod UnitSquare k) (J : SquareKind)
    (s : ∀ p, M.obj p) (t : ∀ p, M.obj p →ₗ[k] k)
    (hs : ∀ ⦃p q⦄ (r : p ⟶ q), p ∈ J.vertices →
      (M.map r).hom (s p) = if q ∈ J.vertices then s q else 0)
    (ht : ∀ ⦃p q⦄ (r : p ⟶ q), q ∈ J.vertices →
      (t q).comp (M.map r).hom = if p ∈ J.vertices then t p else 0)
    (h : ∀ p, p ∈ J.vertices → t p (s p) = 1) :
    ∃ i : J.rep k ⟶ M, ∃ π : M ⟶ J.rep k, i ≫ π = 𝟙 (J.rep k) := by
  let U : ConvexSupport UnitSquare := ⟨↑J.vertices, fun {_ _ _} => J.convex _ _ _⟩
  let i (p : UnitSquare) : U.value k p →ₗ[k] M.obj p :=
    (LinearMap.toSpanSingleton k (M.obj p) (s p)).comp (U.value k p).subtype
  let π (p : UnitSquare) : M.obj p →ₗ[k] U.value k p :=
    if hp : p ∈ J.vertices then (t p).codRestrict _ (fun c => by
      simp [U, ConvexSupport.value, hp]) else 0
  have hπ (p : UnitSquare) (z : M.obj p) :
      (π p z : k) = if p ∈ J.vertices then t p z else 0 := by
    by_cases hp : p ∈ J.vertices <;> simp [π, hp]
  have hi (p : UnitSquare) (z : U.value k p) : i p z = (z : k) • s p := rfl
  let I : J.rep k ⟶ M :=
    { app := fun p => ModuleCat.ofHom (i p)
      naturality := by
        intro p q r
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro z
        change ↥(U.value k p) at z
        change i q ((U.map r).hom z) = (M.map r).hom (i p z)
        rw [hi q, hi p, U.map_coe, map_smul]
        by_cases hp : p ∈ J.vertices
        · rw [hs r hp]
          by_cases hq : q ∈ J.vertices
          · have hq' : q ∈ U.set := hq
            simp [hq, hq']
          · have hq' : q ∉ U.set := hq
            simp [hq, hq']
        · rw [U.value_coe_eq_zero hp z]
          by_cases hq : q ∈ U.set <;> simp [hq] }
  let R : M ⟶ J.rep k :=
    { app := fun p => ModuleCat.ofHom (π p)
      naturality := by
        intro p q r
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro z
        apply Subtype.ext
        change (π q ((M.map r).hom z) : k) = ((U.map r).hom (π p z) : k)
        rw [hπ, U.map_coe, hπ]
        by_cases hq : q ∈ J.vertices
        · have hq' : q ∈ U.set := hq
          simp only [ite_eq_left hq, ite_eq_left hq']
          have he := LinearMap.congr_fun (ht r hq) z
          by_cases hp : p ∈ J.vertices <;> simpa [hp] using he
        · have hq' : q ∉ U.set := hq
          simp [hq, hq'] }
  refine ⟨I, R, ?_⟩
  apply NatTrans.ext
  funext p
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  change ↥(U.value k p) at z
  change (π p (i p z) : k) = (z : k)
  rw [hπ, hi]
  by_cases hp : p ∈ J.vertices
  · simp [hp, map_smul, h p hp]
  · rw [ite_eq_right hp, U.value_coe_eq_zero hp z]

private theorem square_retract_of_corners (M : PMod UnitSquare k) (J : SquareKind)
    (a : M.obj (0, 0)) (b : M.obj (0, 1)) (c : M.obj (1, 0)) (d : M.obj (1, 1))
    (A : M.obj (0, 0) →ₗ[k] k) (B : M.obj (0, 1) →ₗ[k] k)
    (C : M.obj (1, 0) →ₗ[k] k) (D : M.obj (1, 1) →ₗ[k] k) :
    let u := (M.map (homOfLE (show ((0, 0) : UnitSquare) ≤ (0, 1) by decide))).hom
    let v := (M.map (homOfLE (show ((0, 0) : UnitSquare) ≤ (1, 0) by decide))).hom
    let x := (M.map (homOfLE (show ((0, 1) : UnitSquare) ≤ (1, 1) by decide))).hom
    let y := (M.map (homOfLE (show ((1, 0) : UnitSquare) ≤ (1, 1) by decide))).hom
    let z := (M.map (homOfLE (show ((0, 0) : UnitSquare) ≤ (1, 1) by decide))).hom
    ((0, 0) ∈ J.vertices → u a = if (0, 1) ∈ J.vertices then b else 0) →
    ((0, 0) ∈ J.vertices → v a = if (1, 0) ∈ J.vertices then c else 0) →
    ((0, 1) ∈ J.vertices → x b = if (1, 1) ∈ J.vertices then d else 0) →
    ((1, 0) ∈ J.vertices → y c = if (1, 1) ∈ J.vertices then d else 0) →
    ((0, 0) ∈ J.vertices → z a = if (1, 1) ∈ J.vertices then d else 0) →
    ((0, 1) ∈ J.vertices → B.comp u = if (0, 0) ∈ J.vertices then A else 0) →
    ((1, 0) ∈ J.vertices → C.comp v = if (0, 0) ∈ J.vertices then A else 0) →
    ((1, 1) ∈ J.vertices → D.comp x = if (0, 1) ∈ J.vertices then B else 0) →
    ((1, 1) ∈ J.vertices → D.comp y = if (1, 0) ∈ J.vertices then C else 0) →
    ((1, 1) ∈ J.vertices → D.comp z = if (0, 0) ∈ J.vertices then A else 0) →
    ((0, 0) ∈ J.vertices → A a = 1) → ((0, 1) ∈ J.vertices → B b = 1) →
    ((1, 0) ∈ J.vertices → C c = 1) → ((1, 1) ∈ J.vertices → D d = 1) →
    ∃ i : J.rep k ⟶ M, ∃ π : M ⟶ J.rep k, i ≫ π = 𝟙 (J.rep k) := by
  intro u v x y z hu hv hx hy hz hU hV hX hY hZ ha hb hc hd
  have h1 (j : Fin 1) : (1 : Fin 2) = j.succ := congrArg Fin.succ (Fin.eq_zero j).symm
  let s : ∀ p, M.obj p := fun p =>
    Fin.cases (motive := fun i => M.obj (i, p.2))
      (Fin.cases (motive := fun j => M.obj (0, j)) a (fun j => h1 j ▸ b) p.2)
      (fun i => h1 i ▸ Fin.cases (motive := fun j => M.obj (1, j)) c (fun j => h1 j ▸ d) p.2) p.1
  let t : ∀ p, M.obj p →ₗ[k] k := fun p =>
    Fin.cases (motive := fun i => M.obj (i, p.2) →ₗ[k] k)
      (Fin.cases (motive := fun j => M.obj (0, j) →ₗ[k] k) A (fun j => h1 j ▸ B) p.2)
      (fun i => h1 i ▸ Fin.cases (motive := fun j => M.obj (1, j) →ₗ[k] k) C (fun j => h1 j ▸ D) p.2) p.1
  refine square_retract_of_values M J s t ?_ ?_ ?_
  · refine square_arrow_cases (fun {p q} r => p ∈ J.vertices →
        (M.map r).hom (s p) = if q ∈ J.vertices then s q else 0)
      ?_ hu hv hx hy hz
    intro p hp
    simp [homOfLE_refl, hp]
  · refine square_arrow_cases (fun {p q} r => q ∈ J.vertices →
        (t q).comp (M.map r).hom = if p ∈ J.vertices then t p else 0)
      ?_ hU hV hX hY hZ
    intro p hp
    simp [homOfLE_refl, hp]
  · rintro ⟨p, q⟩
    fin_cases p <;> fin_cases q
    · exact ha
    · exact hb
    · exact hc
    · exact hd

private theorem square_has_retract (M : PMod UnitSquare k) (h : ∃ p, ∃ w : M.obj p, w ≠ 0) :
    ∃ (J : SquareKind) (i : J.rep k ⟶ M) (π : M ⟶ J.rep k), i ≫ π = 𝟙 (J.rep k) := by
  let U : ((0, 0) : UnitSquare) ⟶ (0, 1) := homOfLE (by decide)
  let V : ((0, 0) : UnitSquare) ⟶ (1, 0) := homOfLE (by decide)
  let X : ((0, 1) : UnitSquare) ⟶ (1, 1) := homOfLE (by decide)
  let Y : ((1, 0) : UnitSquare) ⟶ (1, 1) := homOfLE (by decide)
  let Z : ((0, 0) : UnitSquare) ⟶ (1, 1) := homOfLE (by decide)
  let u := (M.map U).hom
  let v := (M.map V).hom
  let x := (M.map X).hom
  let y := (M.map Y).hom
  let z := (M.map Z).hom
  have fu : (M.map (homOfLE (show ((0, 0) : UnitSquare) ≤ (0, 1) by decide))).hom = u := rfl
  have fv : (M.map (homOfLE (show ((0, 0) : UnitSquare) ≤ (1, 0) by decide))).hom = v := rfl
  have fx : (M.map (homOfLE (show ((0, 1) : UnitSquare) ≤ (1, 1) by decide))).hom = x := rfl
  have fy : (M.map (homOfLE (show ((1, 0) : UnitSquare) ≤ (1, 1) by decide))).hom = y := rfl
  have fz : (M.map (homOfLE (show ((0, 0) : UnitSquare) ≤ (1, 1) by decide))).hom = z := rfl
  have hx : x.comp u = z := by
    have e : M.map U ≫ M.map X = M.map Z := by
      erw [← M.map_comp]
      exact congrArg M.map (Subsingleton.elim _ _)
    exact congrArg ModuleCat.Hom.hom e
  have hy : y.comp v = z := by
    have e : M.map V ≫ M.map Y = M.map Z := by
      erw [← M.map_comp]
      exact congrArg M.map (Subsingleton.elim _ _)
    exact congrArg ModuleCat.Hom.hom e
  by_cases hz : ∃ a, z a ≠ 0
  · obtain ⟨a, ha⟩ := hz
    obtain ⟨D, hD⟩ := Module.Projective.exists_dual_eq_one k ha
    have hxa : x (u a) = z a := LinearMap.congr_fun hx a
    have hya : y (v a) = z a := LinearMap.congr_fun hy a
    have hXu : (D.comp x).comp u = D.comp z := by
      exact congrArg D.comp hx
    have hYv : (D.comp y).comp v = D.comp z := by
      exact congrArg D.comp hy
    refine ⟨.k, square_retract_of_corners M .k a (u a) (v a) (z a)
      (D.comp z) (D.comp x) (D.comp y) D ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
      simp [fu, fv, fx, fy, fz, SquareKind.vertices, hxa, hya, hXu, hYv, hD]
  push Not at hz
  have hz' : z = 0 := LinearMap.ext hz
  have hx' (a : M.obj (0, 0)) : x (u a) = 0 := (LinearMap.congr_fun hx a).trans (hz a)
  have hy' (a : M.obj (0, 0)) : y (v a) = 0 := (LinearMap.congr_fun hy a).trans (hz a)
  by_cases he : ∃ a, v a = 0 ∧ u a ≠ 0
  · obtain ⟨a, hav, hau⟩ := he
    obtain ⟨B, hB⟩ := Module.Projective.exists_dual_eq_one k hau
    refine ⟨.e, square_retract_of_corners M .e a (u a) 0 0
      (B.comp u) B 0 0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
      simp [fu, fv, fx, fz, SquareKind.vertices, hav, hx', hz, hB]
  by_cases hf : ∃ a, u a = 0 ∧ v a ≠ 0
  · obtain ⟨a, hau, hav⟩ := hf
    obtain ⟨C, hC⟩ := Module.Projective.exists_dual_eq_one k hav
    refine ⟨.f, square_retract_of_corners M .f a 0 (v a) 0
      (C.comp v) 0 C 0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
      simp [fu, fv, fy, fz, SquareKind.vertices, hau, hy', hz, hC]
  push Not at he hf
  by_cases hu : ∃ a, u a ≠ 0
  · obtain ⟨a, ha⟩ := hu
    obtain ⟨B, hB⟩ := Module.Projective.exists_dual_eq_one k ha
    have hker : v.ker ≤ (B.comp u).ker := by
      intro w hw
      change B (u w) = 0
      rw [he w hw, map_zero]
    let G : v.range →ₗ[k] k := (v.ker.liftQ (B.comp u) hker).comp
      v.quotKerEquivRange.symm.toLinearMap
    obtain ⟨C, hC⟩ := G.exists_extend
    have hCv : C.comp v = B.comp u := by
      apply LinearMap.ext
      intro w
      change C (v w) = B (u w)
      have hw : v w ∈ v.range := ⟨w, rfl⟩
      have h' := LinearMap.congr_fun hC ⟨v w, hw⟩
      change C (v w) = (v.ker.liftQ (B.comp u) hker) (v.quotKerEquivRange.symm ⟨v w, hw⟩) at h'
      rw [v.quotKerEquivRange_symm_apply_image] at h'
      exact h'
    have hCa : C (v a) = 1 := (LinearMap.congr_fun hCv a).trans hB
    refine ⟨.i, square_retract_of_corners M .i a (u a) (v a) 0
      (B.comp u) B C 0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
      simp [fu, fv, fx, fy, fz, SquareKind.vertices, hx', hy', hz, hCv, hB, hCa]
  push Not at hu
  have hv (a : M.obj (0, 0)) : v a = 0 := hf a (hu a)
  have hu' : u = 0 := LinearMap.ext hu
  have hv' : v = 0 := LinearMap.ext hv
  by_cases hg : ∃ b, x b ∉ y.range
  · obtain ⟨b, hb⟩ := hg
    obtain ⟨D, hD, hDb⟩ := LinearMap.exists_extend_of_notMem (0 : y.range →ₗ[k] k) hb 1
    have hDy : D.comp y = 0 := by
      apply LinearMap.ext
      intro c
      exact LinearMap.congr_fun hD ⟨y c, ⟨c, rfl⟩⟩
    refine ⟨.g, square_retract_of_corners M .g 0 b 0 (x b)
      0 (D.comp x) 0 D ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
      simp [fu, fx, fy, fz, SquareKind.vertices, hu', hz', hDy, hDb]
  by_cases hh : ∃ c, y c ∉ x.range
  · obtain ⟨c, hc⟩ := hh
    obtain ⟨D, hD, hDc⟩ := LinearMap.exists_extend_of_notMem (0 : x.range →ₗ[k] k) hc 1
    have hDx : D.comp x = 0 := by
      apply LinearMap.ext
      intro b
      exact LinearMap.congr_fun hD ⟨x b, ⟨b, rfl⟩⟩
    refine ⟨.h, square_retract_of_corners M .h 0 0 c (y c)
      0 0 (D.comp y) D ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
      simp [fv, fx, fy, fz, SquareKind.vertices, hv', hz', hDx, hDc]
  push Not at hg hh
  by_cases hX : ∃ b, x b ≠ 0
  · obtain ⟨b, hb⟩ := hX
    obtain ⟨c, hc⟩ := hg b
    obtain ⟨D, hD⟩ := Module.Projective.exists_dual_eq_one k hb
    have hDc : D (y c) = 1 := by rw [hc, hD]
    refine ⟨.j, square_retract_of_corners M .j 0 b c (x b)
      0 (D.comp x) (D.comp y) D ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
      simp [fu, fv, fx, fy, fz, SquareKind.vertices, hu', hv', hz', hD, hc]
  push Not at hX
  have hY (c : M.obj (1, 0)) : y c = 0 := by
    obtain ⟨b, hb⟩ := hh c
    rw [← hb, hX]
  have hX' : x = 0 := LinearMap.ext hX
  have hY' : y = 0 := LinearMap.ext hY
  obtain ⟨⟨p, q⟩, w, hw⟩ := h
  obtain ⟨F, hF⟩ := Module.Projective.exists_dual_eq_one k hw
  fin_cases p <;> fin_cases q
  · refine ⟨.a, square_retract_of_corners M .a w 0 0 0
      F 0 0 0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
      simp [fu, fv, fz, SquareKind.vertices, hu', hv', hz', hF]
  · refine ⟨.c, square_retract_of_corners M .c 0 w 0 0
      0 F 0 0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
      simp [fu, fx, SquareKind.vertices, hu', hX', hF]
  · refine ⟨.b, square_retract_of_corners M .b 0 0 w 0
      0 0 F 0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
      simp [fv, fy, SquareKind.vertices, hv', hY', hF]
  · refine ⟨.d, square_retract_of_corners M .d 0 0 0 w
      0 0 0 F ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
      simp [fx, fy, fz, SquareKind.vertices, hX', hY', hz', hF]

private theorem square_option_coproduct {I : Type} (F : I → PMod UnitSquare k)
    (A : PMod UnitSquare k) :
    Nonempty ((∐ fun j : Option I => j.elim A F) ≅ (∐ F) ⨿ A) := by
  let G : Option I → PMod UnitSquare k := fun j => j.elim A F
  let u : ∐ G ⟶ (∐ F) ⨿ A := Sigma.desc fun j =>
    match j with
    | none => coprod.inr
    | some i => Sigma.ι F i ≫ coprod.inl
  let v : (∐ F) ⨿ A ⟶ ∐ G :=
    coprod.desc (Sigma.desc fun i => Sigma.ι G (some i)) (Sigma.ι G none)
  have un : Sigma.ι G none ≫ u = coprod.inr := Sigma.ι_comp_desc _ _
  have us (i : I) : Sigma.ι G (some i) ≫ u = Sigma.ι F i ≫ coprod.inl :=
    Sigma.ι_comp_desc _ _
  have vr : coprod.inr ≫ v = Sigma.ι G none := coprod.inr_desc _ _
  have vl : coprod.inl ≫ v = Sigma.desc (fun i => Sigma.ι G (some i)) := coprod.inl_desc _ _
  have vs (i : I) : Sigma.ι F i ≫ coprod.inl ≫ v = Sigma.ι G (some i) :=
    (congrArg (fun f => Sigma.ι F i ≫ f) vl).trans (Sigma.ι_comp_desc _ _)
  refine ⟨⟨u, v, ?_, ?_⟩⟩
  · apply Sigma.hom_ext
    intro j
    change Sigma.ι G j ≫ (u ≫ v) = Sigma.ι G j ≫ 𝟙 _
    rw [← Category.assoc, Category.comp_id]
    cases j with
    | none => exact (congrArg (fun f => f ≫ v) un).trans vr
    | some i => exact (congrArg (fun f => f ≫ v) (us i)).trans ((Category.assoc _ _ _).trans (vs i))
  · apply coprod.hom_ext
    · change coprod.inl ≫ (v ≫ u) = coprod.inl ≫ 𝟙 _
      rw [← Category.assoc, vl, Category.comp_id]
      apply Sigma.hom_ext
      intro i
      exact (Sigma.ι_comp_desc_assoc _ i u).trans (us i)
    · change coprod.inr ≫ (v ≫ u) = coprod.inr ≫ 𝟙 _
      rw [← Category.assoc, vr, Category.comp_id]
      exact un

private theorem square_finite_coproduct (M : PMod UnitSquare k) (hM : PFD M) :
    ∃ (I : Type) (_ : Finite I) (F : I → SquareKind), Nonempty (M ≅ ∐ fun j => (F j).rep k) := by
  let size (Q : PMod UnitSquare k) := ∑ q : UnitSquare, Module.finrank k (Q.obj q)
  suffices ∀ n, ∀ Q : PMod UnitSquare k, PFD Q → size Q = n →
      ∃ (I : Type) (_ : Finite I) (F : I → SquareKind), Nonempty (Q ≅ ∐ fun j => (F j).rep k) from
    this (size M) M hM rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Q hQ hn
    by_cases h : ∃ p, ∃ w : Q.obj p, w ≠ 0
    · obtain ⟨J, i, π, he⟩ := square_has_retract Q h
      let S := ShortComplex.mk (kernel.ι π) π (kernel.condition π)
      have hS : S.Exact := ShortComplex.exact_kernel π
      let e : Q ≅ kernel π ⊞ J.rep k :=
        (ShortComplex.Splitting.ofExactOfSection S hS i he (by dsimp [S]; infer_instance)).isoBinaryBiproduct
      let E (p : UnitSquare) : (kernel π).obj p ≅ ModuleCat.of k ((π.app p).hom.ker) :=
        PreservesKernel.iso ((evaluation UnitSquare (ModuleCat k)).obj p) π ≪≫
          ModuleCat.kernelIsoKer (π.app p)
      have hK : PFD (kernel π) := by
        intro p
        let : Module.Finite k (Q.obj p) := hQ p
        exact Module.Finite.of_injective (E p).toLinearEquiv.toLinearMap (E p).toLinearEquiv.injective
      have hd (p : UnitSquare) : Module.finrank k ((kernel π).obj p) +
          Module.finrank k ((J.rep k).obj p) = Module.finrank k (Q.obj p) := by
        let : Module.Finite k (Q.obj p) := hQ p
        have hπ : Function.Surjective (π.app p).hom := fun w =>
          ⟨(i.app p).hom w, LinearMap.congr_fun (congrArg (fun f : J.rep k ⟶ J.rep k => (f.app p).hom) he) w⟩
        have hr := LinearMap.finrank_range_add_finrank_ker (π.app p).hom
        rw [LinearMap.range_eq_top.mpr hπ, finrank_top, ← (E p).toLinearEquiv.finrank_eq, add_comm] at hr
        exact hr
      have hJ : ∃ p : UnitSquare, p ∈ J.vertices := by
        cases J <;> first | exact ⟨(0, 0), by decide⟩ | exact ⟨(0, 1), by decide⟩ |
          exact ⟨(1, 0), by decide⟩ | exact ⟨(1, 1), by decide⟩
      obtain ⟨p, hp⟩ := hJ
      have hp' : Module.finrank k ((J.rep k).obj p) = 1 := by
        rw [square_support_finrank, ite_eq_left hp]
      have hlt : size (kernel π) < n := by
        rw [← hn]
        apply Finset.sum_lt_sum
        · intro q _
          have := hd q
          omega
        · exact ⟨p, Finset.mem_univ _, by have := hd p; omega⟩
      obtain ⟨I, hI, F, ⟨eF⟩⟩ := ih _ hlt (kernel π) hK rfl
      let : Finite I := hI
      let G : Option I → SquareKind := fun j => j.elim J F
      have hG (j : Option I) : (G j).rep k = j.elim (J.rep k) (fun t => (F t).rep k) := by
        cases j <;> rfl
      obtain ⟨eG⟩ := square_option_coproduct (fun j => (F j).rep k) (J.rep k)
      refine ⟨Option I, inferInstance, G, ⟨e ≪≫ biprod.isoCoprod _ _ ≪≫
        coprod.mapIso eF (Iso.refl _) ≪≫ eG.symm ≪≫ eqToIso ?_⟩⟩
      exact congrArg (fun f : Option I → PMod UnitSquare k => ∐ f) (funext hG).symm
    · push Not at h
      have hQ0 : IsZero Q := by
        apply (IsZero.iff_id_eq_zero Q).mpr
        apply NatTrans.ext
        funext p
        apply ModuleCat.hom_ext
        exact LinearMap.ext (h p)
      let F : PEmpty.{1} → SquareKind := PEmpty.elim
      have hF0 : IsZero (∐ fun j => (F j).rep k) := by
        apply (IsZero.iff_id_eq_zero _).mpr
        apply Sigma.hom_ext
        intro j
        cases j
      exact ⟨PEmpty.{1}, inferInstance, F, ⟨hQ0.iso hF0⟩⟩

private theorem square_sum_exists (M : PMod UnitSquare k) (hM : PFD M) :
    ∃ m : SquareKind → ℕ, Nonempty (M ≅ squareSum k m) := by
  obtain ⟨I, hI, F, ⟨e⟩⟩ := square_finite_coproduct M hM
  let : Finite I := hI
  let : Finite SquareKind := squareKind_finite
  let f (J : SquareKind) : Fintype {i : I // F i = J} := Fintype.ofFinite _
  let m (J : SquareKind) := @Fintype.card {i : I // F i = J} (f J)
  let E : (Σ J : SquareKind, Fin (m J)) ≃ I :=
    (Equiv.sigmaCongrRight (fun J => (@Fintype.equivFin _ (f J)).symm)).trans (Equiv.sigmaFiberEquiv F)
  have hE (j : Σ J : SquareKind, Fin (m J)) : F (E j) = j.1 := by
    rcases j with ⟨J, j⟩
    exact ((@Fintype.equivFin _ (f J)).symm j).property
  let g : (Σ J : SquareKind, Fin (m J)) → PMod UnitSquare k := fun j => j.1.rep k
  let G : I → PMod UnitSquare k := fun j => (F j).rep k
  let e' : ∐ g ≅ ∐ G := Sigma.whiskerEquiv (f := g) (g := G) E
    (fun j => eqToIso (congrArg (fun J => J.rep k) (hE j)))
  exact ⟨m, ⟨e ≪≫ e'.symm⟩⟩

/-- Lemma 5.1, p. 23. Every pointwise finite square is a unique sum of the eleven types. -/
theorem lemma5_1 (M : PMod UnitSquare k) (hM : PFD M) :
    ∃! m : SquareKind → ℕ, Nonempty (M ≅ squareSum k m) := by
  obtain ⟨m, ⟨e⟩⟩ := square_sum_exists M hM
  exact ⟨m, ⟨e⟩, fun n ⟨f⟩ => square_multiplicity_unique M n m f e⟩

private theorem local_square_ranks (M : Rep2 k) (p : Grade2) (m : SquareKind → ℕ)
    (e : (localSquare p).monotone.functor ⋙ M ≅ squareSum k m)
    {a b c t : Grade2} (ha : localSquare p (0, 0) = a) (hb : localSquare p (0, 1) = b)
    (hc : localSquare p (1, 0) = c) (ht : localSquare p (1, 1) = t)
    (u : a ⟶ b) (v : a ⟶ c) (x : b ⟶ t) (y : c ⟶ t) (d : a ⟶ t) :
    Module.finrank k ((M.map x).hom.range) = m .g + m .j + m .k ∧
    Module.finrank k ((M.map y).hom.range) = m .h + m .j + m .k ∧
    Module.finrank k ((M.map d).hom.range) = m .k ∧
    Module.finrank k (((M.map x).hom.coprod (M.map y).hom).range) = m .g + m .h + m .j + m .k ∧
    Module.finrank k (((M.map u).hom.prod (-(M.map v).hom)).range) = m .e + m .f + m .i + m .k ∧
    Module.finrank k (M.obj a) = m .a + m .e + m .f + m .i + m .k ∧
    Module.finrank k (M.obj b) = m .c + m .e + m .g + m .i + m .j + m .k ∧
    Module.finrank k (M.obj c) = m .b + m .f + m .h + m .i + m .j + m .k ∧
    Module.finrank k (M.obj t) = m .d + m .g + m .h + m .j + m .k ∧
    Module.finrank k ((M.map u).hom.range) = m .e + m .i + m .k ∧
    Module.finrank k ((M.map v).hom.range) = m .f + m .i + m .k := by
  subst a b c t
  let U : ((0, 0) : UnitSquare) ⟶ (0, 1) := homOfLE (by decide)
  let V : ((0, 0) : UnitSquare) ⟶ (1, 0) := homOfLE (by decide)
  let X : ((0, 1) : UnitSquare) ⟶ (1, 1) := homOfLE (by decide)
  let Y : ((1, 0) : UnitSquare) ⟶ (1, 1) := homOfLE (by decide)
  let D : ((0, 0) : UnitSquare) ⟶ (1, 1) := homOfLE (by decide)
  let L := (localSquare p).monotone.functor
  rw [show u = L.map U from Subsingleton.elim _ _, show v = L.map V from Subsingleton.elim _ _,
    show x = L.map X from Subsingleton.elim _ _, show y = L.map Y from Subsingleton.elim _ _,
    show d = L.map D from Subsingleton.elim _ _]
  exact square_ranks_of_iso (L ⋙ M) m e U V X Y D

private theorem koszul_square_ranks (M : Rep2 k) (p : Grade2) (m : SquareKind → ℕ)
    (e : (localSquare p).monotone.functor ⋙ M ≅ squareSum k m) :
    Module.finrank k ((xMap M).app p).hom.range = m .g + m .j + m .k ∧
    Module.finrank k ((yMap M).app p).hom.range = m .h + m .j + m .k ∧
    Module.finrank k ((xyMap M).app p).hom.range = m .k ∧
    Module.finrank k (koszulD1 M p).range = m .g + m .h + m .j + m .k ∧
    Module.finrank k (koszulD2 M p).range = m .e + m .f + m .i + m .k ∧
    Module.finrank k (southwestFiber M p) = m .a + m .e + m .f + m .i + m .k ∧
    Module.finrank k (northwestFiber M p) = m .c + m .e + m .g + m .i + m .j + m .k ∧
    Module.finrank k (southeastFiber M p) = m .b + m .f + m .h + m .i + m .j + m .k ∧
    Module.finrank k (M.obj p) = m .d + m .g + m .h + m .j + m .k ∧
    Module.finrank k (M.map (homOfLE (southwest_le_northwest p))).hom.range = m .e + m .i + m .k ∧
    Module.finrank k (M.map (homOfLE (southwest_le_southeast p))).hom.range = m .f + m .i + m .k := by
  have h₀ : localSquare p (0, 0) = southwest p := by
    apply Prod.ext
    · change p.1 - 1 + 0 = p.1 - 1
      omega
    · change p.2 - 1 + 0 = p.2 - 1
      omega
  have h₁ : localSquare p (0, 1) = northwest p := by
    apply Prod.ext
    · change p.1 - 1 + 0 = p.1 - 1
      omega
    · change p.2 - 1 + 1 = p.2 - 0
      omega
  have h₂ : localSquare p (1, 0) = southeast p := by
    apply Prod.ext
    · change p.1 - 1 + 1 = p.1 - 0
      omega
    · change p.2 - 1 + 0 = p.2 - 1
      omega
  have h₃ : localSquare p (1, 1) = p := by
    apply Prod.ext
    · change p.1 - 1 + 1 = p.1
      omega
    · change p.2 - 1 + 1 = p.2
      omega
  exact local_square_ranks M p m e h₀ h₁ h₂ h₃
    (homOfLE (southwest_le_northwest p)) (homOfLE (southwest_le_southeast p))
    (homOfLE (sub_le_self p xGrade_nonneg)) (homOfLE (sub_le_self p yGrade_nonneg))
    (homOfLE (sub_le_self p xyGrade_nonneg))

/-- Lemma 5.2, pp. 23–24. Koszul multiplicities are sums of the indicated local square types. -/
theorem lemma5_2 (M : Rep2 k) (hM : PFD M) (p : Grade2) (m : SquareKind → ℕ)
    (e : (localSquare p).monotone.functor ⋙ M ≅ squareSum k m) :
    koszulBetti M 0 p = m .d ∧ koszulBetti M 1 p = m .i + m .j + m .b + m .c ∧
      koszulBetti M 2 p = m .a := by
  have hfinite (q : Grade2) : Module.Finite k (M.obj q) := hM q
  have hne : Module.Finite k (M.obj p) := hfinite p
  have hnw : Module.Finite k (northwestFiber M p) := hfinite (northwest p)
  have hse : Module.Finite k (southeastFiber M p) := hfinite (southeast p)
  have hsw : Module.Finite k (southwestFiber M p) := hfinite (southwest p)
  obtain ⟨_, _, _, h₁, h₂, ha, hb, hc, ht, _, _⟩ := koszul_square_ranks M p m e
  have q₀ := (koszulD1 M p).range.finrank_quotient_add_finrank
  have q₁ := (koszulH1 M p).finrank_quotient_add_finrank
  have k₁ := (koszulD1 M p).finrank_range_add_finrank_ker
  have k₂ := (koszulD2 M p).finrank_range_add_finrank_ker
  have hh : Module.finrank k (koszulH1 M p) = Module.finrank k (koszulD2 M p).range := by
    let K := (koszulD1 M p).ker
    have hle : (koszulD2 M p).range ≤ K := LinearMap.range_le_ker_iff.mpr (koszulD1_comp_D2 M p)
    have hm : (koszulH1 M p).map K.subtype = (koszulD2 M p).range :=
      Submodule.map_comap_eq_of_le (by rw [Submodule.range_subtype]; exact hle)
    exact (Submodule.equivMapOfInjective K.subtype Subtype.val_injective (koszulH1 M p)).finrank_eq.trans
      (square_submodule_finrank hm)
  rw [h₁, ht] at q₀
  rw [hh, h₂] at q₁
  rw [h₁, Module.finrank_prod, hb, hc] at k₁
  rw [h₂, ha] at k₂
  dsimp only [koszulBetti]
  exact ⟨by omega, by omega, by omega⟩

/-- Lemma 5.2, p. 24.

**Gap (error).** The equalizer counts more than type j.

**Change.** Counts type j by taking the intersection of the incoming images modulo the diagonal image. -/
theorem square_j_multiplicity (M : Rep2 k) (hM : PFD M) (p : Grade2) (m : SquareKind → ℕ)
    (e : (localSquare p).monotone.functor ⋙ M ≅ squareSum k m) :
    m .j = Module.finrank k (((xMap M).app p).hom.range ⊓ ((yMap M).app p).hom.range : Submodule k (M.obj p)) -
      Module.finrank k (((xyMap M).app p).hom.range) := by
  have hne : Module.Finite k (M.obj p) := hM p
  obtain ⟨hx, hy, hd, h₁, _, _, _, _, _, _, _⟩ := koszul_square_ranks M p m e
  let X := ((xMap M).app p).hom
  let Y := ((yMap M).app p).hom
  have hs : Module.finrank k (X.range ⊔ Y.range : Submodule k (M.obj p)) =
      m .g + m .h + m .j + m .k :=
    (square_submodule_finrank (LinearMap.range_coprod X Y).symm).trans h₁
  have h := Submodule.finrank_sup_add_finrank_inf_eq X.range Y.range
  rw [hs] at h
  change m .j = Module.finrank k (X.range ⊓ Y.range : Submodule k (M.obj p)) - _
  change Module.finrank k X.range = _ at hx
  change Module.finrank k Y.range = _ at hy
  rw [hx, hy] at h
  rw [hd]
  omega

/-- Definition 3, pp. 5–6. Map the shifted vertical kernel into the shifted horizontal cokernel. -/
def topLeftMap (M : Rep2 k) : deathY M ⟶ shiftBack yGrade (birthX M) :=
  kernel.ι (yMap M) ≫ Functor.whiskerLeft _ (cokernel.π (xMap M))

/-- Definition 3, pp. 5–6. Exchange the coordinate directions for the bottom-right dot. -/
def bottomRightMap (M : Rep2 k) : deathX M ⟶ shiftBack xGrade (birthY M) :=
  kernel.ι (xMap M) ≫ Functor.whiskerLeft _ (cokernel.π (yMap M))

def topLeft (M : Rep2 k) : Rep2 k := image (topLeftMap M)
def bottomRight (M : Rep2 k) : Rep2 k := image (bottomRightMap M)

def DotRepresentation (M : Rep2 k) : Prop :=
  ∀ ⦃p q⦄ (hpq : p < q), M.map (homOfLE hpq.le) = 0

private theorem dot_image (M : Rep2 k) (a b : Grade2) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hstep : ∀ ⦃p q : Grade2⦄, p < q → p + a ≤ q ∨ p + b ≤ q) :
    DotRepresentation (image (kernel.ι (incoming M b hb) ≫
      Functor.whiskerLeft _ (cokernel.π (incoming M a ha)))) := by
  let A := incoming M a ha
  let B := incoming M b hb
  let C := cokernel A
  let ψ : kernel B ⟶ shiftBack b C := kernel.ι B ≫ Functor.whiskerLeft _ (cokernel.π A)
  change DotRepresentation (image ψ)
  intro p q hpq
  let r : p ⟶ q := homOfLE hpq.le
  let s : p - b ⟶ q - b := homOfLE (sub_le_sub_right hpq.le b)
  have hψ : ψ.app p ≫ (shiftBack b C).map r = 0 := by
    change ((kernel.ι B).app p ≫ (cokernel.π A).app (p - b)) ≫ C.map s = 0
    erw [Category.assoc, ← (cokernel.π A).naturality s]
    rcases hstep hpq with h | h
    · have hs : p - b ≤ q - b - a := le_sub_iff_add_le.mpr (by
        simpa only [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using sub_le_sub_right h b)
      have hm : M.map s = M.map (homOfLE hs) ≫ A.app (q - b) := by
        change M.map s = M.map (homOfLE hs) ≫ M.map (homOfLE (sub_le_self (q - b) ha))
        rw [← M.map_comp]
        exact congrArg M.map (Subsingleton.elim _ _)
      have hz : A.app (q - b) ≫ (cokernel.π A).app (q - b) = 0 :=
        NatTrans.congr_app (cokernel.condition A) _
      erw [hm, Category.assoc, hz, comp_zero]
    · have hs : p ≤ q - b := le_sub_iff_add_le.mpr h
      have hm : M.map s = B.app p ≫ M.map (homOfLE hs) := by
        change M.map s = M.map (homOfLE (sub_le_self p hb)) ≫ M.map (homOfLE hs)
        rw [← M.map_comp]
        exact congrArg M.map (Subsingleton.elim _ _)
      have hz : (kernel.ι B).app p ≫ B.app p = 0 := NatTrans.congr_app (kernel.condition B) _
      erw [hm, ← Category.assoc, ← Category.assoc, hz, zero_comp, zero_comp]
  have hf (t : Grade2) : (factorThruImage ψ).app t ≫ (image.ι ψ).app t = ψ.app t :=
    NatTrans.congr_app (image.fac ψ) t
  change (image ψ).map r = 0
  apply (cancel_mono ((image.ι ψ).app q)).mp
  apply (cancel_epi ((factorThruImage ψ).app p)).mp
  rw [zero_comp, comp_zero, (image.ι ψ).naturality r, ← Category.assoc, hf]
  exact hψ

/-- Definition 3, pp. 5–6. The two images are dot representations. -/
theorem dots_are_dots (M : Rep2 k) : DotRepresentation (topLeft M) ∧
    DotRepresentation (bottomRight M) := by
  have hstep ⦃p q : Grade2⦄ (h : p < q) : p + xGrade ≤ q ∨ p + yGrade ≤ q := by
    have hl := h.le
    have hn := h.ne
    change p.1 ≤ q.1 ∧ p.2 ≤ q.2 at hl
    change (p.1 + 1 ≤ q.1 ∧ p.2 + 0 ≤ q.2) ∨ (p.1 + 0 ≤ q.1 ∧ p.2 + 1 ≤ q.2)
    by_contra! hn'
    apply hn
    ext <;> omega
  exact ⟨dot_image M xGrade yGrade xGrade_nonneg yGrade_nonneg hstep,
    dot_image M yGrade xGrade yGrade_nonneg xGrade_nonneg (by intro p q h; exact (hstep h).symm)⟩

inductive CornerKind
  | convex | innerConvex | concave | innerConcave
  deriving DecidableEq

/-- Definition 5.3, p. 24. Corner tests use only the two neighboring grades in each direction. -/
def SpreadCurve.HasCorner (C : SpreadCurve) (kind : CornerKind) (p : Grade2) : Prop :=
  let S := C.toSpread.set
  p ∈ S ∧ match kind with
  | .convex => p - xGrade ∉ S ∧ p - yGrade ∉ S
  | .innerConvex => p + xGrade ∈ S ∧ p + yGrade ∈ S
  | .concave => p + xGrade ∉ S ∧ p + yGrade ∉ S
  | .innerConcave => p - xGrade ∈ S ∧ p - yGrade ∈ S

def CurveFamily.cornerCount (D : CurveFamily) (kind : CornerKind) (p : Grade2) : ℕ :=
  Nat.card {i : D.Index // (D.curve i).HasCorner kind p}

private theorem square_app_cokernel_ker {A B : Rep2 k} (f : A ⟶ B) (p : Grade2) :
    ((cokernel.π f).app p).hom.ker = (f.app p).hom.range := by
  let E := (evaluation Grade2 (ModuleCat k)).obj p
  let i : (cokernel f).obj p ≅ ModuleCat.of k (B.obj p ⧸ (f.app p).hom.range) :=
    PreservesCokernel.iso E f ≪≫ ModuleCat.cokernelIsoRangeQuotient (f.app p)
  have h : (cokernel.π f).app p ≫ i.hom = ModuleCat.ofHom (f.app p).hom.range.mkQ := by
    change E.map (cokernel.π f) ≫ ((PreservesCokernel.iso E f ≪≫ _).hom) = _
    rw [Iso.trans_hom, ← Category.assoc, PreservesCokernel.π_iso_hom]
    exact ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom (f.app p)
  have hh := congrArg ModuleCat.Hom.hom h
  change i.hom.hom.comp ((cokernel.π f).app p).hom = (f.app p).hom.range.mkQ at hh
  have hi : i.hom.hom.ker = ⊥ := LinearMap.ker_eq_bot.mpr i.toLinearEquiv.injective
  rw [← Submodule.ker_mkQ (f.app p).hom.range, ← hh, LinearMap.ker_comp_of_ker_eq_bot _ hi]

private theorem square_quotient_rank {X Y X' Y' : Type}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y] [Module.Finite k Y]
    [AddCommGroup X'] [Module k X'] [AddCommGroup Y'] [Module k Y']
    (f : X →ₗ[k] Y) (g : X' →ₗ[k] Y') (u : X →ₗ[k] X') (v : Y →ₗ[k] Y')
    (hu : Function.Surjective u) (hv : v.ker ≤ f.range) (h : v.comp f = g.comp u) :
    Module.finrank k g.range + Module.finrank k v.ker = Module.finrank k f.range := by
  let w := v.domRestrict f.range
  have hw : w.range = g.range := by
    rw [LinearMap.range_domRestrict, ← LinearMap.range_comp, h,
      LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hu)]
  have hk : Module.finrank k w.ker = Module.finrank k v.ker := by
    rw [LinearMap.ker_domRestrict]
    exact (Submodule.comapSubtypeEquivOfLe hv).finrank_eq
  have hs := w.finrank_range_add_finrank_ker
  rwa [hw, hk] at hs

private theorem square_kernel_rank {X Y T X' Y' : Type}
    [AddCommGroup X] [Module k X] [Module.Finite k X]
    [AddCommGroup Y] [Module k Y] [AddCommGroup T] [Module k T]
    [AddCommGroup X'] [Module k X'] [AddCommGroup Y'] [Module k Y']
    (f : X →ₗ[k] Y) (d : X →ₗ[k] T) (g : X' →ₗ[k] Y') (u : X' →ₗ[k] X) (v : Y' →ₗ[k] Y)
    (hu : Function.Injective u) (hv : Function.Injective v) (hr : u.range = d.ker)
    (hker : f.ker ≤ d.ker) (h : v.comp g = f.comp u) :
    Module.finrank k g.range + Module.finrank k d.range = Module.finrank k f.range := by
  let E : X' ≃ₗ[k] d.ker := (LinearEquiv.ofInjective u hu).trans (LinearEquiv.ofEq _ _ hr)
  let : Module.Finite k X' := Module.Finite.of_injective u hu
  have hdim : Module.finrank k X' = Module.finrank k d.ker := E.finrank_eq
  have he : g.ker = f.ker.comap u := by
    rw [← LinearMap.ker_comp_of_ker_eq_bot g (LinearMap.ker_eq_bot.mpr hv), h, LinearMap.ker_comp]
  have hk : Module.finrank k g.ker = Module.finrank k f.ker := by
    rw [he]
    exact (Submodule.equivMapOfInjective u hu (f.ker.comap u)).finrank_eq.trans
      (square_submodule_finrank (Submodule.map_comap_eq_of_le (hr ▸ hker)))
  have hf := f.finrank_range_add_finrank_ker
  have hd := d.finrank_range_add_finrank_ker
  have hg := g.finrank_range_add_finrank_ker
  omega

private theorem square_incoming_comp (M : Rep2 k) {a b c : Grade2}
    (u : a ⟶ b) (v : b ⟶ c) (w : a ⟶ c) :
    (M.map v).hom.comp (M.map u).hom = (M.map w).hom := by
  have h : M.map u ≫ M.map v = M.map w := by
    erw [← M.map_comp]
    exact congrArg M.map (Subsingleton.elim _ _)
  exact congrArg ModuleCat.Hom.hom h

private theorem localSquare_shift_iso (M : Rep2 k) (p : Grade2) :
    Nonempty ((localSquare (p + xyGrade)).monotone.functor ⋙ shiftBack xyGrade M ≅
      (localSquare p).monotone.functor ⋙ M) := by
  let F : UnitSquare ⥤ Grade2 := (localSquare (p + xyGrade)).monotone.functor ⋙
    (⟨fun q => q - xyGrade, fun _ _ h => sub_le_sub_right h xyGrade⟩ : Grade2 →o Grade2).monotone.functor
  let G := (localSquare p).monotone.functor
  let e : F ≅ G := NatIso.ofComponents (fun q => eqToIso (by
    change localSquare (p + xyGrade) q - xyGrade = localSquare p q
    apply Prod.ext
    · change p.1 + 1 - 1 + (q.1.val : ℤ) - 1 = p.1 - 1 + (q.1.val : ℤ)
      omega
    · change p.2 + 1 - 1 + (q.2.val : ℤ) - 1 = p.2 - 1 + (q.2.val : ℤ)
      omega)) (fun _ => Subsingleton.elim _ _)
  exact ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e M⟩

set_option maxHeartbeats 3000000 in
private theorem square_birth_multiplicities (M : Rep2 k) (hM : PFD M) (p : Grade2)
    (m b : SquareKind → ℕ)
    (eM : (localSquare p).monotone.functor ⋙ M ≅ squareSum k m)
    (eB : (localSquare p).monotone.functor ⋙ birthXY M ≅ squareSum k b) :
    b .d = m .d ∧ b .j = m .j := by
  let B := birthXY M
  let c : M ⟶ B := cokernel.π (xyMap M)
  let hc (q : Grade2) := (c.app q).hom
  have hcs (q : Grade2) : Function.Surjective (hc q) :=
    (ModuleCat.epi_iff_surjective ((cokernel.π (xyMap M)).app q)).mp inferInstance
  let zr : southwest p ⟶ p := homOfLE (sub_le_self p xyGrade_nonneg)
  let r : southwestFiber M p →ₗ[k] M.obj p := (M.map zr).hom
  have hck : (hc p).ker = r.range := square_app_cokernel_ker (xyMap M) p
  have hB {A A' : Type} [AddCommGroup A] [Module k A] [AddCommGroup A'] [Module k A']
      (f : A →ₗ[k] M.obj p) (g : A' →ₗ[k] B.obj p) (u : A →ₗ[k] A')
      (hs : Function.Surjective u) (h : (hc p).comp f = g.comp u) (hf : r.range ≤ f.range) :
      Module.finrank k g.range + Module.finrank k r.range = Module.finrank k f.range := by
    let : Module.Finite k (M.obj p) := hM p
    have hle : (hc p).ker ≤ f.range := hck ▸ hf
    exact (congrArg (fun n => Module.finrank k g.range + n) (square_submodule_finrank hck)).symm.trans
      (square_quotient_rank f g u (hc p) hs hle h)
  have hBmap {q : Grade2} (v : q ⟶ p) (u : southwest p ⟶ q) :
      Module.finrank k (B.map v).hom.range + Module.finrank k r.range =
        Module.finrank k (M.map v).hom.range := by
    apply hB (M.map v).hom (B.map v).hom (hc q) (hcs q)
    · exact LinearMap.ext (naturality_apply c v)
    · change (M.map zr).hom.range ≤ _
      rw [← square_incoming_comp M u v zr]
      exact LinearMap.range_comp_le_range _ _
  let xp : northwest p ⟶ p := homOfLE (sub_le_self p xGrade_nonneg)
  let yp : southeast p ⟶ p := homOfLE (sub_le_self p yGrade_nonneg)
  let up : southwest p ⟶ northwest p := homOfLE (southwest_le_northwest p)
  let vp : southwest p ⟶ southeast p := homOfLE (southwest_le_southeast p)
  have hx := hBmap xp up
  have hy := hBmap yp vp
  have hz := hBmap zr (homOfLE (le_refl (southwest p)))
  have hb₁ : Module.finrank k (koszulD1 B p).range + Module.finrank k r.range =
      Module.finrank k (koszulD1 M p).range := by
    let u := (hc (northwest p)).prodMap (hc (southeast p))
    apply hB (koszulD1 M p) (koszulD1 B p) u
      ((hcs (northwest p)).prodMap (hcs (southeast p)))
    · apply LinearMap.ext
      intro z
      change hc p (((xMap M).app p).hom z.1 + ((yMap M).app p).hom z.2) =
        ((xMap B).app p).hom (hc (northwest p) z.1) + ((yMap B).app p).hom (hc (southeast p) z.2)
      rw [map_add]
      exact congrArg₂ (· + ·)
        (naturality_apply c (homOfLE (sub_le_self p xGrade_nonneg)) z.1)
        (naturality_apply c (homOfLE (sub_le_self p yGrade_nonneg)) z.2)
    · rintro _ ⟨z, rfl⟩
      refine ⟨⟨(M.map up).hom z, 0⟩, ?_⟩
      change (M.map xp).hom ((M.map up).hom z) + (M.map yp).hom 0 = r z
      rw [map_zero, add_zero]
      exact LinearMap.congr_fun (square_incoming_comp M up xp zr) z
  have hbt : Module.finrank k (B.obj p) + Module.finrank k r.range = Module.finrank k (M.obj p) := by
    let : Module.Finite k (M.obj p) := hM p
    have h := (hc p).finrank_range_add_finrank_ker
    rwa [LinearMap.range_eq_top.mpr (hcs p), finrank_top, hck] at h
  obtain ⟨mx, my, mr, m₁, _, _, _, _, mt, _, _⟩ := koszul_square_ranks M p m eM
  obtain ⟨bx, by', br, b₁, _, _, _, _, bt, _, _⟩ := koszul_square_ranks B p b eB
  change Module.finrank k r.range = _ at mr
  change Module.finrank k ((xMap B).app p).hom.range + _ =
    Module.finrank k ((xMap M).app p).hom.range at hx
  change Module.finrank k ((yMap B).app p).hom.range + _ =
    Module.finrank k ((yMap M).app p).hom.range at hy
  change Module.finrank k ((xyMap B).app p).hom.range + _ = Module.finrank k r.range at hz
  rw [bx, mx, mr] at hx
  rw [by', my, mr] at hy
  rw [br] at hz
  rw [b₁, m₁, mr] at hb₁
  rw [bt, mt, mr] at hbt
  have hbk : b .k = 0 := by
    clear * - hz
    omega
  constructor
  · clear * - hb₁ hbt
    omega
  · clear * - hx hy hb₁ hbk
    omega

set_option maxHeartbeats 3000000 in
private theorem square_death_multiplicities (M : Rep2 k) (hM : PFD M) (p : Grade2)
    (m d : SquareKind → ℕ)
    (eM : (localSquare p).monotone.functor ⋙ M ≅ squareSum k m)
    (eD : (localSquare (p + xyGrade)).monotone.functor ⋙ deathXY M ≅ squareSum k d) :
    d .i = m .i ∧ d .a = m .a := by
  let D := deathXY M
  let Q := shiftBack xyGrade M
  let i : D ⟶ Q := kernel.ι (xyMap M)
  let t := p + xyGrade
  let hi (q : Grade2) := (i.app q).hom
  have hii (q : Grade2) : Function.Injective (hi q) :=
    (ModuleCat.mono_iff_injective ((kernel.ι (xyMap M)).app q)).mp inferInstance
  let zs : southwest t ⟶ t := homOfLE (sub_le_self t xyGrade_nonneg)
  let s : southwestFiber Q t →ₗ[k] Q.obj t := (Q.map zs).hom
  have hir : (hi (southwest t)).range = s.ker :=
    square_app_kernel_range (xyMap M) (southwest t)
  have hD {Y Y' : Type} [AddCommGroup Y] [Module k Y] [AddCommGroup Y'] [Module k Y']
      (f : southwestFiber Q t →ₗ[k] Y) (g : southwestFiber D t →ₗ[k] Y') (v : Y' →ₗ[k] Y)
      (hv : Function.Injective v) (h : v.comp g = f.comp (hi (southwest t))) (hf : f.ker ≤ s.ker) :
      Module.finrank k g.range + Module.finrank k s.range = Module.finrank k f.range := by
    let : Module.Finite k (southwestFiber Q t) := hM (southwest t - xyGrade)
    exact square_kernel_rank f s g (hi (southwest t)) v (hii _) hv hir hf h
  have hDmap {q : Grade2} (u : southwest t ⟶ q) (v : q ⟶ t) :
      Module.finrank k (D.map u).hom.range + Module.finrank k s.range =
        Module.finrank k (Q.map u).hom.range := by
    apply hD (Q.map u).hom (D.map u).hom (hi q) (hii q)
    · exact LinearMap.ext (naturality_apply i u)
    · change _ ≤ (Q.map zs).hom.ker
      rw [← square_incoming_comp Q u v zs]
      exact LinearMap.ker_le_ker_comp _ _
  let ut : southwest t ⟶ northwest t := homOfLE (southwest_le_northwest t)
  let vt : southwest t ⟶ southeast t := homOfLE (southwest_le_southeast t)
  let xt : northwest t ⟶ t := homOfLE (sub_le_self t xGrade_nonneg)
  let yt : southeast t ⟶ t := homOfLE (sub_le_self t yGrade_nonneg)
  have hu := hDmap ut xt
  have hv := hDmap vt yt
  have hw := hDmap zs (homOfLE (le_refl t))
  have hd₂ : Module.finrank k (koszulD2 D t).range + Module.finrank k s.range =
      Module.finrank k (koszulD2 Q t).range := by
    let v := (hi (northwest t)).prodMap (hi (southeast t))
    apply hD (koszulD2 Q t) (koszulD2 D t) v
      ((hii (northwest t)).prodMap (hii (southeast t)))
    · apply LinearMap.ext
      intro z
      change (hi (northwest t) ((D.map ut).hom z), hi (southeast t) (-((D.map vt).hom z))) =
        ((Q.map ut).hom (hi (southwest t) z), -((Q.map vt).hom (hi (southwest t) z)))
      rw [map_neg]
      exact Prod.ext (naturality_apply i ut z) (congrArg Neg.neg (naturality_apply i vt z))
    · change ((Q.map ut).hom.prod (-(Q.map vt).hom)).ker ≤ (Q.map zs).hom.ker
      rw [LinearMap.ker_prod, ← square_incoming_comp Q ut xt zs]
      exact inf_le_left.trans (LinearMap.ker_le_ker_comp _ _)
  have hds : Module.finrank k (southwestFiber D t) + Module.finrank k s.range =
      Module.finrank k (southwestFiber Q t) := by
    let : Module.Finite k (southwestFiber Q t) := hM (southwest t - xyGrade)
    calc
      _ = Module.finrank k s.range + Module.finrank k (southwestFiber D t) := Nat.add_comm _ _
      _ = Module.finrank k s.range + Module.finrank k (hi (southwest t)).range :=
        congrArg (Module.finrank k s.range + ·) (LinearMap.finrank_range_of_inj (hii (southwest t))).symm
      _ = Module.finrank k s.range + Module.finrank k s.ker :=
        congrArg (Module.finrank k s.range + ·) (square_submodule_finrank hir)
      _ = _ := s.finrank_range_add_finrank_ker
  obtain ⟨_, _, ms, _, m₂, ma, _, _, _, mu, mv⟩ := koszul_square_ranks Q t m
    ((localSquare_shift_iso M p).some ≪≫ eM)
  obtain ⟨_, _, dr, _, d₂, da, _, _, _, du, dv⟩ := koszul_square_ranks D t d eD
  change Module.finrank k s.range = _ at ms
  change Module.finrank k ((xyMap D).app t).hom.range + _ = Module.finrank k s.range at hw
  rw [dr] at hw
  rw [du, mu, ms] at hu
  rw [dv, mv, ms] at hv
  rw [d₂, m₂, ms] at hd₂
  rw [da, ma, ms] at hds
  have hdk : d .k = 0 := by
    clear * - hw
    omega
  constructor
  · clear * - hu hv hd₂ hdk
    omega
  · clear * - hd₂ hds
    omega

/-- Lemma 5.5, pp. 24–25. **Gap (typo).** The death square is translated by one diagonal step. -/
theorem lemma5_5 (M : Rep2 k) (hM : PFD M) (p : Grade2) (m b d : SquareKind → ℕ)
    (eM : (localSquare p).monotone.functor ⋙ M ≅ squareSum k m)
    (eB : (localSquare p).monotone.functor ⋙ birthXY M ≅ squareSum k b)
    (eD : (localSquare (p + xyGrade)).monotone.functor ⋙ deathXY M ≅ squareSum k d) :
    b .d = m .d ∧ b .j = m .j ∧ d .i = m .i ∧ d .a = m .a := by
  obtain ⟨hb, hj⟩ := square_birth_multiplicities M hM p m b eM eB
  obtain ⟨hi, hd⟩ := square_death_multiplicities M hM p m d eM eD
  exact ⟨hb, hj, hi, hd⟩

private theorem dot_rank {U V W Z : Type} [AddCommGroup U] [Module k U]
    [AddCommGroup V] [Module k V] [Module.Finite k V] [AddCommGroup W] [Module k W]
    [AddCommGroup Z] [Module k Z] (f : U →ₗ[k] V) (g : V →ₗ[k] W) (q : V →ₗ[k] Z)
    (hq : q.ker = f.range) :
    Module.finrank k (q.domRestrict g.ker).range + Module.finrank k f.range +
      Module.finrank k g.range = Module.finrank k V + Module.finrank k (g.comp f).range := by
  let S := f.range ⊓ g.ker
  have h₁ : Module.finrank k (q.domRestrict g.ker).ker = Module.finrank k S := by
    rw [LinearMap.ker_domRestrict, hq, show f.range.comap g.ker.subtype = S.comap g.ker.subtype by
      ext z; simp [S]]
    exact (Submodule.comapSubtypeEquivOfLe (show S ≤ g.ker from inf_le_right)).finrank_eq
  have h₂ : Module.finrank k (g.domRestrict f.range).ker = Module.finrank k S := by
    rw [LinearMap.ker_domRestrict, show g.ker.comap f.range.subtype = S.comap f.range.subtype by
      ext z; simp [S]]
    exact (Submodule.comapSubtypeEquivOfLe (show S ≤ f.range from inf_le_left)).finrank_eq
  have h₃ : (g.domRestrict f.range).range = (g.comp f).range := by
    rw [LinearMap.range_domRestrict, LinearMap.range_comp]
  have A := (q.domRestrict g.ker).finrank_range_add_finrank_ker
  have B := (g.domRestrict f.range).finrank_range_add_finrank_ker
  have C := g.finrank_range_add_finrank_ker
  rw [h₁] at A
  rw [h₂, h₃] at B
  clear * - A B C
  omega

private theorem dot_fiber_rank (M : Rep2 k) (hM : PFD M) (a b : Grade2) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (p : Grade2) {s : Grade2} (hs : s = p - b - a)
    (f : s ⟶ p - b) (g : p - b ⟶ p) (d : s ⟶ p) :
    let ψ := kernel.ι (incoming M b hb) ≫ Functor.whiskerLeft _ (cokernel.π (incoming M a ha))
    Module.finrank k ((image ψ).obj p) +
      Module.finrank k (M.map f).hom.range + Module.finrank k (M.map g).hom.range =
      Module.finrank k (M.obj (p - b)) + Module.finrank k (M.map d).hom.range := by
  subst s
  let ψ := kernel.ι (incoming M b hb) ≫ Functor.whiskerLeft _ (cokernel.π (incoming M a ha))
  change Module.finrank k ((image ψ).obj p) + _ + _ = _
  let i : (kernel (incoming M b hb)).obj p →ₗ[k] M.obj (p - b) :=
    ((kernel.ι (incoming M b hb)).app p).hom
  let q := ((cokernel.π (incoming M a ha)).app (p - b)).hom
  let F := (M.map f).hom
  let G := (M.map g).hom
  let : Module.Finite k (M.obj (p - b)) := hM (p - b)
  have hf : f = homOfLE (sub_le_self (p - b) ha) := Subsingleton.elim _ _
  have hg : g = homOfLE (sub_le_self p hb) := Subsingleton.elim _ _
  have hi : i.range = G.ker := by
    rw [show G = ((incoming M b hb).app p).hom from congrArg (fun u => (M.map u).hom) hg]
    exact square_app_kernel_range _ _
  have hq : q.ker = F.range := by
    rw [show F = ((incoming M a ha).app (p - b)).hom from
      congrArg (fun u => (M.map u).hom) hf]
    exact square_app_cokernel_ker _ _
  have hr : (ψ.app p).hom.range = (q.domRestrict G.ker).range := by
    change (q.comp i).range = _
    rw [LinearMap.range_comp, LinearMap.range_domRestrict, hi]
  let E := (evaluation Grade2 (ModuleCat k)).obj p
  let e := (PreservesImage.iso E ψ).symm ≪≫ ModuleCat.imageIsoRange (ψ.app p)
  have hdot := e.toLinearEquiv.finrank_eq
  change Module.finrank k ((image ψ).obj p) = Module.finrank k (ψ.app p).hom.range at hdot
  rw [hdot, hr, ← square_incoming_comp M f g d]
  exact dot_rank F G q hq

private theorem dot_iso_of_finrank {M N : Rep2 k} (hM : DotRepresentation M)
    (hN : DotRepresentation N) (fM : PFD M) (fN : PFD N)
    (h : ∀ p, Module.finrank k (M.obj p) = Module.finrank k (N.obj p)) : Nonempty (M ≅ N) := by
  have e (p : Grade2) : Nonempty (M.obj p ≃ₗ[k] N.obj p) := by
    let := fM p
    let := fN p
    exact FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (h p)
  refine ⟨NatIso.ofComponents (fun p => (e p).some.toModuleIso) (fun {p q} f => ?_)⟩
  by_cases hpq : p = q
  · subst q
    rw [show f = @CategoryStruct.id Grade2 (Preorder.smallCategory Grade2).toCategoryStruct p from
      Subsingleton.elim _ _, M.map_id, N.map_id, Category.id_comp, Category.comp_id]
  · have hlt := lt_of_le_of_ne (leOfHom f) hpq
    have hf : f = homOfLE hlt.le := Subsingleton.elim _ _
    rw [hf, hM hlt, hN hlt, zero_comp, comp_zero]

private theorem dot_pfd (M : Rep2 k) (hM : PFD M) (a b : Grade2) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    PFD (image (kernel.ι (incoming M b hb) ≫ Functor.whiskerLeft _ (cokernel.π (incoming M a ha)))) := by
  intro p
  let f := kernel.ι (incoming M b hb) ≫ Functor.whiskerLeft _ (cokernel.π (incoming M a ha))
  let i := (kernel.ι (incoming M b hb)).app p
  let : Module.Finite k ((shiftBack b M).obj p) := hM (p - b)
  let : Module.Finite k ((kernel (incoming M b hb)).obj p) :=
    Module.Finite.of_injective i.hom ((ModuleCat.mono_iff_injective _).mp inferInstance)
  exact Module.Finite.of_surjective ((factorThruImage f).app p).hom
    ((ModuleCat.epi_iff_surjective _).mp inferInstance)

private theorem dot_diagonal_quotient_rank (M : Rep2 k) (hM : PFD M)
    (a b δ : Grade2) (ha : 0 ≤ a) (hb : 0 ≤ b) (hδ : 0 ≤ δ) (h : a + b ≤ δ) (p : Grade2) :
    let dot (N : Rep2 k) := image (kernel.ι (incoming N b hb) ≫
      Functor.whiskerLeft _ (cokernel.π (incoming N a ha)))
    Module.finrank k ((dot M).obj p) =
      Module.finrank k ((dot (cokernel (incoming M δ hδ))).obj p) := by
  let B := cokernel (incoming M δ hδ)
  let dot (N : Rep2 k) := image (kernel.ι (incoming N b hb) ≫
    Functor.whiskerLeft _ (cokernel.π (incoming N a ha)))
  change Module.finrank k ((dot M).obj p) = Module.finrank k ((dot B).obj p)
  let c : M ⟶ B := cokernel.π (incoming M δ hδ)
  have he (r : Grade2) : Function.Surjective (c.app r).hom :=
    (ModuleCat.epi_iff_surjective ((cokernel.π (incoming M δ hδ)).app r)).mp inferInstance
  have hB : PFD B := fun r => by
    let := hM r
    exact Module.Finite.of_surjective (c.app r).hom (he r)
  have hrank {q r : Grade2} (u : q ⟶ r) (hu : r - δ ≤ q) :
      Module.finrank k (B.map u).hom.range + Module.finrank k (c.app r).hom.ker =
        Module.finrank k (M.map u).hom.range := by
    let := hM r
    apply square_quotient_rank (M.map u).hom (B.map u).hom (c.app q).hom (c.app r).hom (he q)
    · rw [show (c.app r).hom.ker = ((incoming M δ hδ).app r).hom.range from
        square_app_cokernel_ker _ _]
      have hd := square_incoming_comp M (homOfLE hu) u (homOfLE (sub_le_self r hδ))
      change (M.map (homOfLE (sub_le_self r hδ))).hom.range ≤ _
      rw [← hd]
      exact LinearMap.range_comp_le_range _ _
    · exact LinearMap.ext (naturality_apply c u)
  let t := p - b
  let s := t - a
  let f : s ⟶ t := homOfLE (sub_le_self t ha)
  let g : t ⟶ p := homOfLE (sub_le_self p hb)
  let d : s ⟶ p := homOfLE ((sub_le_self t ha).trans (sub_le_self p hb))
  have hda : a ≤ δ := (le_add_of_nonneg_right hb).trans h
  have hdb : b ≤ δ := (le_add_of_nonneg_left ha).trans h
  have hs : s = p - (a + b) := by dsimp [s, t]; abel
  have hf := hrank f (sub_le_sub_left hda t)
  have hg := hrank g (sub_le_sub_left hdb p)
  have hd := hrank d (show p - δ ≤ s by rw [hs]; exact sub_le_sub_left h p)
  have ht : Module.finrank k (B.obj t) + Module.finrank k (c.app t).hom.ker =
      Module.finrank k (M.obj t) := by
    let := hM t
    have h' := (c.app t).hom.finrank_range_add_finrank_ker
    rwa [LinearMap.range_eq_top.mpr (he t), finrank_top] at h'
  have hm : Module.finrank k ((dot M).obj p) + Module.finrank k (M.map f).hom.range +
      Module.finrank k (M.map g).hom.range = Module.finrank k (M.obj t) +
        Module.finrank k (M.map d).hom.range := dot_fiber_rank M hM a b ha hb p rfl f g d
  have hb' : Module.finrank k ((dot B).obj p) + Module.finrank k (B.map f).hom.range +
      Module.finrank k (B.map g).hom.range = Module.finrank k (B.obj t) +
        Module.finrank k (B.map d).hom.range := dot_fiber_rank B hB a b ha hb p rfl f g d
  clear * - hf hg hd ht hm hb'
  omega

private theorem square_dot_multiplicities (M : Rep2 k) (hM : PFD M) (p : Grade2)
    (m : SquareKind → ℕ) (e : (localSquare p).monotone.functor ⋙ M ≅ squareSum k m) :
    Module.finrank k ((topLeft M).obj p) = m .b ∧
      Module.finrank k ((bottomRight M).obj p) = m .c := by
  have hs : southwest p = southeast p - xGrade := by
    apply Prod.ext
    · change p.1 - 1 = p.1 - 0 - 1; omega
    · change p.2 - 1 = p.2 - 1 - 0; omega
  have ht : southwest p = northwest p - yGrade := by
    apply Prod.ext
    · change p.1 - 1 = p.1 - 1 - 0; omega
    · change p.2 - 1 = p.2 - 0 - 1; omega
  let u : southwest p ⟶ p - xGrade := homOfLE (southwest_le_northwest p)
  let v : southwest p ⟶ p - yGrade := homOfLE (southwest_le_southeast p)
  let x := homOfLE (sub_le_self p xGrade_nonneg)
  let y := homOfLE (sub_le_self p yGrade_nonneg)
  let d := homOfLE (sub_le_self p xyGrade_nonneg)
  obtain ⟨hx, hy, hd, _, _, _, hn, hs', _, hu, hv⟩ := koszul_square_ranks M p m e
  change Module.finrank k (M.map u).hom.range = _ at hu
  change Module.finrank k (M.map v).hom.range = _ at hv
  have h₁ := dot_fiber_rank M hM xGrade yGrade xGrade_nonneg yGrade_nonneg p hs v y d
  have h₂ := dot_fiber_rank M hM yGrade xGrade yGrade_nonneg xGrade_nonneg p ht u x d
  change Module.finrank k ((topLeft M).obj p) + _ + Module.finrank k ((yMap M).app p).hom.range =
    Module.finrank k (southeastFiber M p) + Module.finrank k ((xyMap M).app p).hom.range at h₁
  change Module.finrank k ((bottomRight M).obj p) + _ + Module.finrank k ((xMap M).app p).hom.range =
    Module.finrank k (northwestFiber M p) + Module.finrank k ((xyMap M).app p).hom.range at h₂
  rw [hy, hd, hs', hv] at h₁
  rw [hx, hd, hn, hu] at h₂
  clear * - h₁ h₂
  exact ⟨by omega, by omega⟩

private theorem local_curve_index_finite (D : CurveFamily) (hD : D.LocallyFinite) (p : Grade2) :
    Finite {i : D.Index // ∃ q : UnitSquare, localSquare p q ∈ (D.curve i).toSpread.set} := by
  let (q : UnitSquare) : Finite {i : D.Index // localSquare p q ∈ (D.curve i).toSpread.set} := hD (localSquare p q)
  let A := {i : D.Index // ∃ q : UnitSquare, localSquare p q ∈ (D.curve i).toSpread.set}
  let f (i : A) : Σ q : UnitSquare, {i : D.Index // localSquare p q ∈ (D.curve i).toSpread.set} :=
    ⟨i.property.choose, ⟨i.val, i.property.choose_spec⟩⟩
  exact Finite.of_injective f (fun a b h => Subtype.ext (congrArg (fun z => z.2.val) h))

private theorem local_curve_iso {M : Rep2 k} (D : CurveDecomposition M) (p : Grade2) :
    let A := {i : D.Index // ∃ q : UnitSquare, localSquare p q ∈ (D.curve i).toSpread.set}
    ∃ S : A → ConvexSupport UnitSquare,
      (∀ i q, q ∈ (S i).set ↔ localSquare p q ∈ (D.curve i.val).toSpread.set) ∧
      Nonempty ((localSquare p).monotone.functor ⋙ M ≅ ∐ fun i => (S i).module k) := by
  let L := (localSquare p).monotone.functor
  let F (i : D.Index) := (D.curve i).module k
  let U (i : D.Index) : ConvexSupport UnitSquare :=
    ⟨{q | localSquare p q ∈ (D.curve i).toSpread.set}, fun {a b c} ha hc hab hbc =>
      (D.curve i).toSpread.toConvexSupport.convex (a := localSquare p a) (b := localSquare p b)
        (c := localSquare p c) ha hc ((localSquare p).monotone hab) ((localSquare p).monotone hbc)⟩
  let G (i : D.Index) := (U i).module k
  let A := {i : D.Index // ∃ q : UnitSquare, localSquare p q ∈ (D.curve i).toSpread.set}
  let H (i : A) := G i.val
  have e (i : D.Index) : Nonempty (L ⋙ F i ≅ G i) := by
    let e₀ (q : UnitSquare) : (L ⋙ F i).obj q ≅ (G i).obj q := Iso.refl _
    refine ⟨NatIso.ofComponents e₀ (fun {a b} u => ?_)⟩
    change (L ⋙ F i).map u ≫ 𝟙 _ = 𝟙 _ ≫ (G i).map u
    rw [Category.comp_id, Category.id_comp]; rfl
  let E : L ⋙ M ≅ ∐ G := Functor.isoWhiskerLeft L D.iso ≪≫
    (colimitCompWhiskeringLeftIsoCompColimit (Discrete.functor F) L).symm ≪≫
    HasColimit.isoOfNatIso (Discrete.natIso fun i => (e i.as).some)
  have hz (i : D.Index) (hi : ¬ ∃ q : UnitSquare, localSquare p q ∈ (D.curve i).toSpread.set) :
      IsZero (G i) := by
    apply (IsZero.iff_id_eq_zero _).mpr
    ext q x
    apply Subtype.ext
    exact (U i).value_coe_eq_zero (fun h => hi ⟨q, h⟩) x
  let f : (∐ G) ⟶ ∐ H := Sigma.desc (fun i =>
    if h : ∃ q : UnitSquare, localSquare p q ∈ (D.curve i).toSpread.set then Sigma.ι H ⟨i, h⟩ else 0)
  let g : (∐ H) ⟶ ∐ G := Sigma.desc (fun i => Sigma.ι G i.val)
  refine ⟨fun i : A => U i.val, fun _ _ => Iff.rfl, ⟨E ≪≫ ⟨f, g, ?_, ?_⟩⟩⟩
  · apply Sigma.hom_ext
    intro i
    dsimp only [f]
    rw [Sigma.ι_comp_desc_assoc, Category.comp_id]
    split
    · dsimp only [g]
      rw [Sigma.ι_comp_desc]
    · rename_i h
      exact (hz i h).eq_of_src _ _
  · apply Sigma.hom_ext
    intro i
    dsimp only [g]
    rw [Sigma.ι_comp_desc_assoc, Category.comp_id]
    dsimp only [f]
    rw [Sigma.ι_comp_desc, dite_eq_left i.property]

private theorem local_corner_sum (D : CurveFamily) (p : Grade2)
    [Fintype {i : D.Index // ∃ q : UnitSquare, localSquare p q ∈ (D.curve i).toSpread.set}]
    (kind : CornerKind) (q : UnitSquare) (r : Grade2) (hr : localSquare p q = r) :
    let A := {i : D.Index // ∃ q : UnitSquare, localSquare p q ∈ (D.curve i).toSpread.set}
    D.cornerCount kind r = ∑ i : A, if (D.curve i.val).HasCorner kind r then 1 else 0 := by
  let A := {i : D.Index // ∃ q : UnitSquare, localSquare p q ∈ (D.curve i).toSpread.set}
  let P (i : D.Index) := (D.curve i).HasCorner kind r
  have h (i : D.Index) (hi : P i) : ∃ q : UnitSquare, localSquare p q ∈ (D.curve i).toSpread.set :=
    ⟨q, hr.symm ▸ hi.1⟩
  let E : {i : D.Index // P i} ≃ {i : A // P i.val} :=
    ⟨fun i => ⟨⟨i.val, h i.val i.property⟩, i.property⟩, fun i => ⟨i.val.val, i.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  change Nat.card {i : D.Index // P i} = ∑ i : A, if P i.val then 1 else 0
  simp only [Nat.card_congr E, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole, Nat.cast_id]

set_option maxHeartbeats 3000000 in
private theorem square_corners {M : Rep2 k} (D : CurveDecomposition M) (hD : D.toCurveFamily.LocallyFinite)
    (p : Grade2) (m : SquareKind → ℕ) (e : (localSquare p).monotone.functor ⋙ M ≅ squareSum k m) :
    D.toCurveFamily.cornerCount .convex p = m .d ∧
    D.toCurveFamily.cornerCount .innerConcave p = m .j ∧
    D.toCurveFamily.cornerCount .concave (southwest p) = m .a ∧
    D.toCurveFamily.cornerCount .innerConvex (southwest p) = m .i := by
  let L := (localSquare p).monotone.functor
  let Q := L ⋙ M
  let A := {i : D.Index // ∃ q : UnitSquare, localSquare p q ∈ (D.curve i).toSpread.set}
  let : Finite A := local_curve_index_finite D.toCurveFamily hD p
  let : Fintype A := Fintype.ofFinite A
  obtain ⟨S, hS, ⟨eS⟩⟩ := local_curve_iso D p
  let u : ((0, 0) : UnitSquare) ⟶ (0, 1) := homOfLE (by decide)
  let v : ((0, 0) : UnitSquare) ⟶ (1, 0) := homOfLE (by decide)
  let x : ((0, 1) : UnitSquare) ⟶ (1, 1) := homOfLE (by decide)
  let y : ((1, 0) : UnitSquare) ⟶ (1, 1) := homOfLE (by decide)
  let d : ((0, 0) : UnitSquare) ⟶ (1, 1) := homOfLE (by decide)
  obtain ⟨hx, hy, hd, hin, hout, hsw, _, _, hne, hu, hv⟩ := square_ranks_of_iso Q m e u v x y d
  obtain ⟨hf, hr, hi, ho⟩ := support_sum_ranks Q S eS
  let B (i : A) := ((0, 0) : UnitSquare) ∈ (S i).set
  let X (i : A) := ((0, 1) : UnitSquare) ∈ (S i).set
  let Y (i : A) := ((1, 0) : UnitSquare) ∈ (S i).set
  let T (i : A) := ((1, 1) : UnitSquare) ∈ (S i).set
  have hb : localSquare p (0, 0) = southwest p := by
    apply Prod.ext <;> change _ - 1 + 0 = _ - 1 <;> omega
  have ht : localSquare p (1, 1) = p := by
    apply Prod.ext <;> change _ - 1 + 1 = _ <;> omega
  have hxt : localSquare p (0, 1) = p - xGrade := by
    apply Prod.ext
    · change p.1 - 1 + 0 = p.1 - 1; omega
    · change p.2 - 1 + 1 = p.2 - 0; omega
  have hyt : localSquare p (1, 0) = p - yGrade := by
    apply Prod.ext
    · change p.1 - 1 + 1 = p.1 - 0; omega
    · change p.2 - 1 + 0 = p.2 - 1; omega
  have hxb : localSquare p (0, 1) = southwest p + yGrade := by
    apply Prod.ext
    · change p.1 - 1 + 0 = p.1 - 1 + 0; rfl
    · change p.2 - 1 + 1 = p.2 - 1 + 1; rfl
  have hyb : localSquare p (1, 0) = southwest p + xGrade := by
    apply Prod.ext
    · change p.1 - 1 + 1 = p.1 - 1 + 1; rfl
    · change p.2 - 1 + 0 = p.2 - 1 + 0; rfl
  have hthin (i : A) : ¬ (B i ∧ T i) := by
    rintro ⟨h₁, h₂⟩
    have h₁ := (hS i (0, 0)).mp h₁
    have h₂ := (hS i (1, 1)).mp h₂
    rw [hb] at h₁
    rw [ht] at h₂
    exact (D.curve i.val).thin (southwest p) h₁ (by simpa [southwest] using h₂)
  let n (P : A → Prop) : ℕ := ∑ i, @ite ℕ (P i) (Classical.propDecidable (P i)) 1 0
  have hk : m .k = 0 := by
    rw [hr d] at hd
    change n (fun i => B i ∧ T i) = m .k at hd
    simpa only [n, ite_eq_right (hthin _), Finset.sum_const_zero] using hd.symm
  have hn :
      n (fun i => T i ∧ ¬ X i ∧ ¬ Y i) + n (fun i => (X i ∨ Y i) ∧ T i) = n T ∧
      n (fun i => T i ∧ X i ∧ Y i) + n (fun i => (X i ∨ Y i) ∧ T i) =
        n (fun i => X i ∧ T i) + n (fun i => Y i ∧ T i) ∧
      n (fun i => B i ∧ ¬ Y i ∧ ¬ X i) + n (fun i => B i ∧ (X i ∨ Y i)) = n B ∧
      n (fun i => B i ∧ Y i ∧ X i) + n (fun i => B i ∧ (X i ∨ Y i)) =
        n (fun i => B i ∧ X i) + n (fun i => B i ∧ Y i) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only [n] <;> simp only [← Finset.sum_add_distrib] <;>
      apply Finset.sum_congr rfl <;> intro i _ <;> by_cases hX : X i <;> by_cases hY : Y i <;>
      by_cases hT : T i <;> by_cases hB : B i <;> simp [hX, hY, hT, hB]
  have ind_congr (P R : Prop) (dP : Decidable P) (dR : Decidable R) (h : P ↔ R) :
      @ite ℕ P dP 1 0 = @ite ℕ R dR 1 0 :=
    @ite_cond_congr ℕ P R dP dR 1 0 (propext h)
  have hc₀ : D.toCurveFamily.cornerCount .convex p = n (fun i => T i ∧ ¬ X i ∧ ¬ Y i) := by
    rw [local_corner_sum _ p _ (1, 1) p ht]
    apply Finset.sum_congr rfl
    intro i _
    apply ind_congr
    change (D.curve i.val).HasCorner .convex p ↔ T i ∧ ¬ X i ∧ ¬ Y i
    simp only [SpreadCurve.HasCorner, T, X, Y, hS, ht, hxt, hyt]
  have hc₁ : D.toCurveFamily.cornerCount .innerConcave p = n (fun i => T i ∧ X i ∧ Y i) := by
    rw [local_corner_sum _ p _ (1, 1) p ht]
    apply Finset.sum_congr rfl
    intro i _
    apply ind_congr
    change (D.curve i.val).HasCorner .innerConcave p ↔ T i ∧ X i ∧ Y i
    simp only [SpreadCurve.HasCorner, T, X, Y, hS, ht, hxt, hyt]
  have hc₂ : D.toCurveFamily.cornerCount .concave (southwest p) = n (fun i => B i ∧ ¬ Y i ∧ ¬ X i) := by
    rw [local_corner_sum _ p _ (0, 0) (southwest p) hb]
    apply Finset.sum_congr rfl
    intro i _
    apply ind_congr
    change (D.curve i.val).HasCorner .concave (southwest p) ↔ B i ∧ ¬ Y i ∧ ¬ X i
    simp only [SpreadCurve.HasCorner, B, X, Y, hS, hb, hxb, hyb]
  have hc₃ : D.toCurveFamily.cornerCount .innerConvex (southwest p) = n (fun i => B i ∧ Y i ∧ X i) := by
    rw [local_corner_sum _ p _ (0, 0) (southwest p) hb]
    apply Finset.sum_congr rfl
    intro i _
    apply ind_congr
    change (D.curve i.val).HasCorner .innerConvex (southwest p) ↔ B i ∧ Y i ∧ X i
    simp only [SpreadCurve.HasCorner, B, X, Y, hS, hb, hxb, hyb]
  rw [hr x] at hx
  rw [hr y] at hy
  rw [hr u] at hu
  rw [hr v] at hv
  rw [hi x y] at hin
  rw [ho u v] at hout
  rw [hf (0, 0)] at hsw
  rw [hf (1, 1)] at hne
  change n (fun i => X i ∧ T i) = _ at hx
  change n (fun i => Y i ∧ T i) = _ at hy
  change n (fun i => B i ∧ X i) = _ at hu
  change n (fun i => B i ∧ Y i) = _ at hv
  change n (fun i => (X i ∨ Y i) ∧ T i) = _ at hin
  change n (fun i => B i ∧ (X i ∨ Y i)) = _ at hout
  change n B = _ at hsw
  change n T = _ at hne
  obtain ⟨h₀, h₁, h₂, h₃⟩ := hn
  rw [hc₀, hc₁, hc₂, hc₃]
  clear * - hk hx hy hu hv hin hout hsw hne h₀ h₁ h₂ h₃
  exact ⟨by omega, by omega, by omega, by omega⟩

structure EndCurveBetti (M : Rep2 k) (hM : PFD M) : Prop where
  zero : ∀ p, koszulBetti M 0 p = (birthCurves M hM).cornerCount .convex p
  one : ∀ p, koszulBetti M 1 p =
    (deathCurves M hM).cornerCount .innerConvex p +
    (birthCurves M hM).cornerCount .innerConcave p +
    Module.finrank k ((topLeft M).obj p) + Module.finrank k ((bottomRight M).obj p)
  two : ∀ p, koszulBetti M 2 p = (deathCurves M hM).cornerCount .concave p
  dotTop : Nonempty (topLeft M ≅ topLeft (birthXY M))
  dotBottom : Nonempty (bottomRight M ≅ bottomRight (birthXY M))

/-- Theorem D, pp. 6 and 25. The curve corners and the two dot representations determine Betti tables. -/
theorem theoremD (M : Rep2 k) (hM : PFD M) : EndCurveBetti M hM := by
  let B := birthXY M
  let D := deathXY M
  have hB : PFD B := (endObjects_ephemeral M hM).1
  have hD : PFD D := (endObjects_ephemeral M hM).2.2.1
  have ranks (p : Grade2) :
      koszulBetti M 0 p = (birthCurves M hM).cornerCount .convex p ∧
      koszulBetti M 1 p = (deathCurves M hM).cornerCount .innerConvex p +
        (birthCurves M hM).cornerCount .innerConcave p + Module.finrank k ((topLeft M).obj p) +
        Module.finrank k ((bottomRight M).obj p) ∧
      koszulBetti M 2 p = (deathCurves M hM).cornerCount .concave p := by
    let t := p + xyGrade
    obtain ⟨m, ⟨eM⟩, _⟩ := lemma5_1 ((localSquare p).monotone.functor ⋙ M) (fun q => hM (localSquare p q))
    obtain ⟨b, ⟨eB⟩, _⟩ := lemma5_1 ((localSquare p).monotone.functor ⋙ B) (fun q => hB (localSquare p q))
    obtain ⟨d, ⟨eD⟩, _⟩ := lemma5_1 ((localSquare t).monotone.functor ⋙ D) (fun q => hD (localSquare t q))
    obtain ⟨hd, hj, hi, ha⟩ := lemma5_5 M hM p m b d eM eB eD
    obtain ⟨h₀, h₁, h₂⟩ := lemma5_2 M hM p m eM
    obtain ⟨hl, hr⟩ := square_dot_multiplicities M hM p m eM
    obtain ⟨hbc, hbj, _, _⟩ := square_corners (corollary3_5 M hM).1.1.choose
      (corollary3_5 M hM).1.1.choose_spec p b eB
    obtain ⟨_, _, hda, hdi⟩ := square_corners (corollary3_5 M hM).2.1.choose
      (corollary3_5 M hM).2.1.choose_spec t d eD
    have ht : southwest t = p := add_sub_cancel_right p xyGrade
    rw [ht] at hda hdi
    change (birthCurves M hM).cornerCount .convex p = _ at hbc
    change (birthCurves M hM).cornerCount .innerConcave p = _ at hbj
    change (deathCurves M hM).cornerCount .concave p = _ at hda
    change (deathCurves M hM).cornerCount .innerConvex p = _ at hdi
    rw [hbc, hbj, hda, hdi, hd, hj, hi, ha, hl, hr]
    exact ⟨h₀, h₁, h₂⟩
  have hxy : xGrade + yGrade = xyGrade := rfl
  have hyx : yGrade + xGrade = xyGrade := (add_comm _ _).trans hxy
  refine ⟨fun p => (ranks p).1, fun p => (ranks p).2.1, fun p => (ranks p).2.2, ?_, ?_⟩
  · exact dot_iso_of_finrank (dots_are_dots M).1 (dots_are_dots B).1
      (dot_pfd M hM xGrade yGrade xGrade_nonneg yGrade_nonneg)
      (dot_pfd B hB xGrade yGrade xGrade_nonneg yGrade_nonneg)
      (dot_diagonal_quotient_rank M hM xGrade yGrade xyGrade xGrade_nonneg yGrade_nonneg
        xyGrade_nonneg hxy.le)
  · exact dot_iso_of_finrank (dots_are_dots M).2 (dots_are_dots B).2
      (dot_pfd M hM yGrade xGrade yGrade_nonneg xGrade_nonneg)
      (dot_pfd B hB yGrade xGrade yGrade_nonneg xGrade_nonneg)
      (dot_diagonal_quotient_rank M hM yGrade xGrade xyGrade yGrade_nonneg xGrade_nonneg
        xyGrade_nonneg hyx.le)

def totalKoszulBetti (M : Rep2 k) (i : ℕ) : ℕ∞ :=
  ENat.card {q : Grade2 × ℕ // q.2 < koszulBetti M i q.1}

/-- Lemma B.7, p. 39. A quotient cannot increase the minimal number of generators. -/
theorem lemmaB_7 {M N : Rep2 k} (hM : FinitelyGenerated M) (f : M ⟶ N) [Epi f] :
    totalKoszulBetti N 0 ≤ totalKoszulBetti M 0 := by
  obtain ⟨g, a, π, hπ⟩ := hM
  let : Epi π := hπ
  have hp (p : Grade2) : koszulBetti N 0 p ≤ koszulBetti M 0 p := by
    change Module.finrank k (N.obj p ⧸ (koszulD1 N p).range) ≤
      Module.finrank k (M.obj p ⧸ (koszulD1 M p).range)
    let : Module.Finite k ((free k (Fin g) a).obj p) :=
      inferInstanceAs (Module.Finite k (Finsupp.supported k k {i | a i ≤ p}))
    let : Module.Finite k (M.obj p) := Module.Finite.of_surjective (π.app p).hom
      ((ModuleCat.epi_iff_surjective (π.app p)).mp inferInstance)
    have hr : (koszulD1 M p).range ≤ (koszulD1 N p).range.comap (f.app p).hom := by
      rintro _ ⟨⟨u, v⟩, rfl⟩
      refine ⟨⟨(f.app (northwest p)).hom u, (f.app (southeast p)).hom v⟩, ?_⟩
      change (N.map (homOfLE (sub_le_self p xGrade_nonneg))).hom
          ((f.app (northwest p)).hom u) +
        (N.map (homOfLE (sub_le_self p yGrade_nonneg))).hom
          ((f.app (southeast p)).hom v) =
        (f.app p).hom ((M.map (homOfLE (sub_le_self p xGrade_nonneg))).hom u +
          (M.map (homOfLE (sub_le_self p yGrade_nonneg))).hom v)
      erw [map_add, naturality_apply, naturality_apply]
      rfl
    let F := (koszulD1 M p).range.mapQ (koszulD1 N p).range (f.app p).hom hr
    apply LinearMap.finrank_le_finrank_of_surjective (f := F)
    intro v
    obtain ⟨w, rfl⟩ := (koszulD1 N p).range.mkQ_surjective v
    obtain ⟨u, hu⟩ := (ModuleCat.epi_iff_surjective (f.app p)).mp inferInstance w
    exact ⟨(koszulD1 M p).range.mkQ u, by
      change (koszulD1 N p).range.mkQ ((f.app p).hom u) = (koszulD1 N p).range.mkQ w
      rw [show (f.app p).hom u = w from hu]⟩
  let F : {q : Grade2 × ℕ // q.2 < koszulBetti N 0 q.1} →
      {q : Grade2 × ℕ // q.2 < koszulBetti M 0 q.1} :=
    fun q => ⟨q.1, q.2.trans_le (hp q.1.1)⟩
  exact ENat.card_le_card_of_injective (f := F) fun _ _ h =>
    Subtype.ext (show _ from congrArg (fun q => q.1) h)

private theorem kernel_coefficient_map {I J : Type} {a : I → Grade2} {b : J → Grade2}
    (f : free k I a ⟶ free k J b) (T : Grade2) (ha : ∀ j, a j ≤ T) :
    ∃ F : (I →₀ k) →ₗ[k] (J →₀ k), ∀ r (v : (free k I a).obj r),
      F v.val = ((f.app r).hom v).val := by
  let U := Finsupp.supported k k {j | a j ≤ T}
  let H : (I →₀ k) →ₗ[k] U := LinearMap.id.codRestrict U (fun _ _ _ => ha _)
  let F := ((Finsupp.supported k k {j | b j ≤ T}).subtype.comp (f.app T).hom).comp H
  refine ⟨F, fun r v => ?_⟩
  let hT : T ≤ r ⊔ T := le_sup_right
  let hr : r ≤ r ⊔ T := le_sup_left
  let w := ((free k I a).map (homOfLE hT)).hom (H v.val)
  have hw : w = ((free k I a).map (homOfLE hr)).hom v := Subtype.ext rfl
  have h₁ := congrArg Subtype.val (naturality_apply f (homOfLE hT) (H v.val))
  have h₂ := congrArg Subtype.val (naturality_apply f (homOfLE hr) v)
  exact h₁.symm.trans ((congrArg (fun x => ((f.app (r ⊔ T)).hom x).val) hw).trans h₂)

private theorem kernel_coefficient_inf {I : Type} (a : I → Grade2) (r s : Grade2) :
    Finsupp.supported k k {j | a j ≤ r ⊓ s} =
      Finsupp.supported k k {j | a j ≤ r} ⊓ Finsupp.supported k k {j | a j ≤ s} := by
  rw [show {i | a i ≤ r ⊓ s} = {i | a i ≤ r} ∩ {i | a i ≤ s} from Set.ext fun i => by
    change a i ≤ r ⊓ s ↔ a i ≤ r ∧ a i ≤ s
    exact le_inf_iff]
  exact Finsupp.supported_inter _ _

private theorem kernel_coefficient_range {I J : Type} {a : I → Grade2} {b : J → Grade2}
    (f : free k I a ⟶ free k J b) (F : (I →₀ k) →ₗ[k] (J →₀ k))
    (hF : ∀ r (v : (free k I a).obj r), F v.val = ((f.app r).hom v).val) (r : Grade2) :
    ((Finsupp.supported k k {j | a j ≤ r}).subtype.comp ((kernel.ι f).app r).hom).range =
      F.ker ⊓ Finsupp.supported k k {j | a j ≤ r} := by
  ext w
  constructor
  · rintro ⟨v, rfl⟩
    let u := ((kernel.ι f).app r).hom v
    have hu : u ∈ ((kernel.ι f).app r).hom.range := ⟨v, rfl⟩
    rw [square_app_kernel_range] at hu
    exact ⟨by change F u.val = 0; rw [hF, LinearMap.mem_ker.mp hu]; rfl, u.property⟩
  · rintro ⟨hw, hs⟩
    let u : (free k I a).obj r := ⟨w, hs⟩
    have hu : u ∈ (f.app r).hom.ker := LinearMap.mem_ker.mpr (Subtype.ext ((hF r u).symm.trans hw))
    rw [← square_app_kernel_range] at hu
    obtain ⟨v, hv⟩ := hu
    exact ⟨v, congrArg Subtype.val hv⟩

private theorem koszul_kernel_dimension {V : Type} [AddCommGroup V] [Module k V]
    [Module.Finite k V] (M : Rep2 k) (K : Grade2 → Submodule k V)
    (e : ∀ r, M.obj r ≃ₗ[k] K r)
    (he : ∀ ⦃r s⦄ (h : r ≤ s) (v : M.obj r),
      (e s ((M.map (homOfLE h)).hom v)).val = (e r v).val)
    (hi : ∀ r s, K (r ⊓ s) = K r ⊓ K s) (r : Grade2) :
    koszulBetti M 0 r + Module.finrank k (K (northwest r)) + Module.finrank k (K (southeast r)) =
      Module.finrank k (K r) + Module.finrank k (K (southwest r)) := by
  let A := K (northwest r)
  let B := K (southeast r)
  let D := koszulD1 M r
  let g := (K r).subtype.comp (e r).toLinearMap
  have hg : Function.Injective g := Subtype.val_injective.comp (e r).injective
  have hD : D.range.map g = A ⊔ B := by
    ext w
    rw [Submodule.mem_sup]
    constructor
    · rintro ⟨_, ⟨⟨u, v⟩, rfl⟩, rfl⟩
      refine ⟨(e _ u).val, (e _ u).property, (e _ v).val, (e _ v).property, ?_⟩
      rw [show D (u, v) = (M.map (homOfLE (sub_le_self r xGrade_nonneg))).hom u +
        (M.map (homOfLE (sub_le_self r yGrade_nonneg))).hom v from rfl, g.map_add]
      exact congrArg₂ (· + ·) (he _ u).symm (he _ v).symm
    · rintro ⟨u, hu, v, hv, rfl⟩
      obtain ⟨a, ha⟩ := (e (northwest r)).surjective ⟨u, hu⟩
      obtain ⟨b, hb⟩ := (e (southeast r)).surjective ⟨v, hv⟩
      refine ⟨D (a, b), ⟨(a, b), rfl⟩, ?_⟩
      rw [show D (a, b) = (M.map (homOfLE (sub_le_self r xGrade_nonneg))).hom a +
        (M.map (homOfLE (sub_le_self r yGrade_nonneg))).hom b from rfl, g.map_add]
      exact congrArg₂ (· + ·) ((he _ a).trans (congrArg Subtype.val ha))
        ((he _ b).trans (congrArg Subtype.val hb))
  have hf : Module.finrank k D.range = Module.finrank k (A ⊔ B : Submodule k V) :=
    (Submodule.equivMapOfInjective g hg D.range).finrank_eq.trans (square_submodule_finrank hD)
  have hsw : northwest r ⊓ southeast r = southwest r := by
    apply Prod.ext
    · change min (r.1 - 1) (r.1 - 0) = r.1 - 1
      rw [min_eq_left (by omega)]
    · change min (r.2 - 0) (r.2 - 1) = r.2 - 1
      rw [min_eq_right (by omega)]
  have hs := Submodule.finrank_sup_add_finrank_inf_eq A B
  have hAB : A ⊓ B = K (southwest r) := (hi _ _).symm.trans (congrArg K hsw)
  rw [hAB] at hs
  let : Module.Finite k (M.obj r) := Module.Finite.of_injective g hg
  have hd := D.range.finrank_quotient_add_finrank
  rw [hf, (e r).finrank_eq] at hd
  change Module.finrank k (M.obj r ⧸ D.range) + Module.finrank k A + Module.finrank k B = _
  omega

private theorem sum_grid_differences (B D : ℕ → ℕ → ℕ)
    (hx : ∀ y, D 0 y = 0) (hy : ∀ x, D x 0 = 0)
    (h : ∀ x y, B x y + D x (y + 1) + D (x + 1) y = D (x + 1) (y + 1) + D x y)
    (X Y : ℕ) : ∑ x ∈ Finset.range X, ∑ y ∈ Finset.range Y, B x y = D X Y := by
  have hrow (x y : ℕ) : (∑ j ∈ Finset.range y, (B x j : ℤ)) = (D (x + 1) y : ℤ) - D x y := by
    induction y with
    | zero => simp [hy]
    | succ y ih =>
      rw [Finset.sum_range_succ, ih]
      have := h x y
      omega
  have hsum (x : ℕ) : (∑ i ∈ Finset.range x, ∑ j ∈ Finset.range Y, (B i j : ℤ)) = D x Y := by
    induction x with
    | zero => simp [hx]
    | succ x ih => rw [Finset.sum_range_succ, ih, hrow]; omega
  exact_mod_cast hsum X

private theorem finitelyGenerated_of_box (M : Rep2 k) (L T : Grade2) (hLT : L ≤ T) (hfin : PFD M)
    (hzero : ∀ r, ¬ L ≤ r → ∀ v : M.obj r, v = 0)
    (hsur : ∀ r, Function.Surjective (M.map (homOfLE (inf_le_left : r ⊓ T ≤ r))).hom) :
    FinitelyGenerated M := by
  let R := (Finset.Icc L T : Finset Grade2)
  let B (r : Grade2) : Module.Basis (Fin (Module.finrank k (M.obj r))) k (M.obj r) :=
    letI := hfin r
    Module.finBasis k (M.obj r)
  let I := Σ (r : R), Fin (Module.finrank k (M.obj (r : Grade2)))
  let d : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let a (j : Fin (Fintype.card I)) := ((d j).1 : Grade2)
  let v (j : Fin (Fintype.card I)) : M.obj (a j) := B _ (d j).2
  let π := freeDesc M a v
  refine ⟨Fintype.card I, a, π, (NatTrans.epi_iff_epi_app π).mpr fun r =>
    (ModuleCat.epi_iff_surjective _).mpr ?_⟩
  intro w
  by_cases hr : L ≤ r
  · let s : R := ⟨r ⊓ T, Finset.mem_Icc.mpr ⟨le_inf hr hLT, inf_le_right⟩⟩
    let u : (s : Grade2) ≤ r := inf_le_left
    obtain ⟨z, rfl⟩ := hsur r w
    let D := (π.app r).hom.range
    have hspan : Submodule.span k (Set.range (B (s : Grade2))) ≤
        D.comap (M.map (homOfLE u)).hom := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      let j := d.symm ⟨s, i⟩
      have hj : d j = ⟨s, i⟩ := d.apply_symm_apply _
      have he (e : I) (h : (e.1 : Grade2) ≤ r) (hh : e = ⟨s, i⟩) :
          (M.map (homOfLE h)).hom (B (e.1 : Grade2) e.2) = (M.map (homOfLE u)).hom (B _ i) := by
        subst e
        rfl
      let h : a j ≤ r := by
        change ((d j).1 : Grade2) ≤ r
        rw [hj]
        exact u
      refine ⟨((free k (Fin (Fintype.card I)) a).map (homOfLE h)).hom (gen _ a j), ?_⟩
      rw [app_map_gen, freeDesc_gen]
      exact he (d j) h hj
    rw [(B (s : Grade2)).span_eq] at hspan
    exact hspan (Submodule.mem_top (R := k))
  · exact ⟨0, (map_zero _).trans (hzero r hr w).symm⟩

private theorem koszul_zero_of_surjective_step (M : Rep2 k) (r : Grade2)
    (h : Function.Surjective ((xMap M).app r).hom ∨ Function.Surjective ((yMap M).app r).hom) :
    koszulBetti M 0 r = 0 := by
  have hD : (koszulD1 M r).range = ⊤ := by
    change (((xMap M).app r).hom.coprod ((yMap M).app r).hom).range = ⊤
    rw [LinearMap.range_coprod]
    rcases h with h | h
    · rw [LinearMap.range_eq_top.mpr h, top_sup_eq]
    · rw [LinearMap.range_eq_top.mpr h, sup_top_eq]
  change Module.finrank k (M.obj r ⧸ (koszulD1 M r).range) = 0
  rw [hD]
  exact Module.finrank_zero_of_subsingleton

private theorem fiber_map_surjective_of_equal_coefficients {V : Type} [AddCommGroup V] [Module k V]
    (M : Rep2 k) (K : Grade2 → Submodule k V) (e : ∀ r, M.obj r ≃ₗ[k] K r)
    (he : ∀ ⦃r s⦄ (h : r ≤ s) (v : M.obj r),
      (e s ((M.map (homOfLE h)).hom v)).val = (e r v).val)
    {r s : Grade2} (h : r ≤ s) (hK : K r = K s) :
    Function.Surjective (M.map (homOfLE h)).hom := by
  intro v
  let w := (e r).symm ⟨(e s v).val, by rw [hK]; exact (e s v).property⟩
  refine ⟨w, (e s).injective (Subtype.ext ((he h w).trans ?_))⟩
  exact congrArg Subtype.val ((e r).apply_symm_apply _)

private theorem enat_card_beta_grid (B : Grade2 → ℕ) (L T : Grade2)
    (hs : ∀ r, 0 < B r → L ≤ r ∧ r ≤ T) :
    ENat.card {q : Grade2 × ℕ // q.2 < B q.1} ≤
      ((∑ i ∈ Finset.range ((T.1 - L.1).toNat + 1),
        ∑ j ∈ Finset.range ((T.2 - L.2).toNat + 1), B (L.1 + i, L.2 + j) : ℕ) : ℕ∞) := by
  let X := (T.1 - L.1).toNat + 1
  let Y := (T.2 - L.2).toNat + 1
  let R (i : Fin X × Fin Y) : Grade2 := (L.1 + i.1.val, L.2 + i.2.val)
  let J := Σ i : Fin X × Fin Y, Fin (B (R i))
  have hf (q : {q : Grade2 × ℕ // q.2 < B q.1}) : ∃ i : Fin X × Fin Y, R i = q.1.1 := by
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hs q.1.1 (Nat.zero_lt_of_lt q.2)
    have hi : (q.1.1.1 - L.1).toNat < X := by dsimp [X]; omega
    have hj : (q.1.1.2 - L.2).toNat < Y := by dsimp [Y]; omega
    refine ⟨(⟨_, hi⟩, ⟨_, hj⟩), Prod.ext ?_ ?_⟩
    · change L.1 + ((q.1.1.1 - L.1).toNat : ℤ) = q.1.1.1
      omega
    · change L.2 + ((q.1.1.2 - L.2).toNat : ℤ) = q.1.1.2
      omega
  let F (q : {q : Grade2 × ℕ // q.2 < B q.1}) : J :=
    ⟨(hf q).choose, ⟨q.1.2, by rw [(hf q).choose_spec]; exact q.property⟩⟩
  have hF : Function.Injective F := by
    intro q r h
    apply Subtype.ext
    refine Prod.ext ?_ (congrArg (fun j : J => j.2.val) h)
    exact (hf q).choose_spec.symm.trans
      ((congrArg (fun j : J => R j.1) h).trans (hf r).choose_spec)
  have h := ENat.card_le_card_of_injective hF
  rw [ENat.card_eq_coe_fintype_card (α := J), Fintype.card_sigma, Fintype.sum_prod_type] at h
  simp only [Fintype.card_fin, R] at h
  apply h.trans_eq
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin Y, B (L.1 + i, L.2 + j)) X]
  exact Finset.sum_congr rfl fun i _ => Fin.sum_univ_eq_sum_range (fun j => B (L.1 + i, L.2 + j)) Y

/-- Lemma B.8, p. 39. The kernel of a map of finite free modules needs at most as many generators as its domain. -/
theorem lemmaB_8 {p q : ℕ} (a : Fin p → Grade2) (b : Fin q → Grade2)
    (f : free k (Fin p) a ⟶ free k (Fin q) b) :
    FinitelyGenerated (kernel f) ∧ totalKoszulBetti (kernel f) 0 ≤ p := by
  obtain ⟨L, hL⟩ := (Set.finite_range a).bddBelow
  obtain ⟨U, hU⟩ := (Set.finite_range a).bddAbove
  let T := U ⊔ L
  have hLT : L ≤ T := le_sup_right
  have hl j : L ≤ a j := hL (Set.mem_range_self j)
  have ht j : a j ≤ T := le_trans (hU (Set.mem_range_self j)) le_sup_left
  obtain ⟨F, hF⟩ := kernel_coefficient_map f T ht
  let S (r : Grade2) := Finsupp.supported k k {j | a j ≤ r}
  let K (r : Grade2) := F.ker ⊓ S r
  let M := kernel f
  let g (r : Grade2) := (S r).subtype.comp ((kernel.ι f).app r).hom
  have hg (r : Grade2) : Function.Injective (g r) :=
    Subtype.val_injective.comp ((ModuleCat.mono_iff_injective _).mp (inferInstanceAs (Mono ((kernel.ι f).app r))))
  have hgr (r : Grade2) : (g r).range = K r := kernel_coefficient_range f F hF r
  let e (r : Grade2) : M.obj r ≃ₗ[k] K r := (LinearEquiv.ofInjective (g r) (hg r)).trans
    (LinearEquiv.ofEq _ _ (hgr r))
  have he ⦃r s : Grade2⦄ (h : r ≤ s) (v : M.obj r) :
      (e s ((M.map (homOfLE h)).hom v)).val = (e r v).val :=
    congrArg Subtype.val (naturality_apply (kernel.ι f) (homOfLE h) v)
  have hI (r s : Grade2) : K (r ⊓ s) = K r ⊓ K s := by
    dsimp [K, S]
    rw [kernel_coefficient_inf]
    ac_rfl
  have hZ (r : Grade2) (hr : ¬ L ≤ r) : K r = ⊥ := by
    apply bot_unique
    intro v hv
    change v = 0
    ext j
    by_contra hj
    exact hr ((hl j).trans (hv.2 (Finsupp.mem_support_iff.mpr hj)))
  have hzero (r : Grade2) (hr : ¬ L ≤ r) (v : M.obj r) : v = 0 := by
    apply (e r).injective
    apply Subtype.ext
    have h : (e r v).val ∈ (⊥ : Submodule k (Fin p →₀ k)) :=
      (hZ r hr).le (e r v).property
    exact (show (e r v).val = 0 from h).trans (congrArg Subtype.val ((e r).map_zero)).symm
  have hK (r s : Grade2) (h : {j | a j ≤ r} = {j | a j ≤ s}) : K r = K s :=
    congrArg (fun z => F.ker ⊓ Finsupp.supported k k z) h
  have hcap (r : Grade2) : K (r ⊓ T) = K r := by
    apply hK
    ext j
    change a j ≤ r ⊓ T ↔ a j ≤ r
    exact ⟨fun h => (le_inf_iff.mp h).1, fun h => le_inf h (ht j)⟩
  have hfin : PFD M := fun r => Module.Finite.of_injective (g r) (hg r)
  refine ⟨finitelyGenerated_of_box M L T hLT hfin hzero fun r =>
    fiber_map_surjective_of_equal_coefficients M K e he inf_le_left (hcap r), ?_⟩
  have hbx (r : Grade2) (hr : T.1 < r.1) : K (northwest r) = K r := by
    apply hK
    ext j
    change ((a j).1 ≤ r.1 - 1 ∧ (a j).2 ≤ r.2 - 0) ↔ ((a j).1 ≤ r.1 ∧ (a j).2 ≤ r.2)
    have hj := (ht j).1
    omega
  have hby (r : Grade2) (hr : T.2 < r.2) : K (southeast r) = K r := by
    apply hK
    ext j
    change ((a j).1 ≤ r.1 - 0 ∧ (a j).2 ≤ r.2 - 1) ↔ ((a j).1 ≤ r.1 ∧ (a j).2 ≤ r.2)
    have hj := (ht j).2
    omega
  have hB (r : Grade2) (hr : 0 < koszulBetti M 0 r) : L ≤ r ∧ r ≤ T := by
    constructor
    · by_contra hh
      let : Subsingleton (M.obj r) := ⟨fun v w => (hzero r hh v).trans (hzero r hh w).symm⟩
      have h := koszul_zero_of_surjective_step M r (Or.inl fun v => ⟨0, Subsingleton.elim _ _⟩)
      omega
    · constructor
      · by_contra! h
        have hh := koszul_zero_of_surjective_step M r (Or.inl
          (fiber_map_surjective_of_equal_coefficients M K e he (sub_le_self r xGrade_nonneg) (hbx r h)))
        omega
      · by_contra! h
        have hh := koszul_zero_of_surjective_step M r (Or.inr
          (fiber_map_surjective_of_equal_coefficients M K e he (sub_le_self r yGrade_nonneg) (hby r h)))
        omega
  let X := (T.1 - L.1).toNat + 1
  let Y := (T.2 - L.2).toNat + 1
  let D (i j : ℕ) := Module.finrank k (K (L.1 - 1 + i, L.2 - 1 + j))
  have hDx (j : ℕ) : D 0 j = 0 := by
    change Module.finrank k (K _) = 0
    rw [hZ _ (fun h => by have := h.1; change L.1 ≤ L.1 - 1 + (0 : ℕ) at this; omega)]
    exact Module.finrank_zero_of_subsingleton
  have hDy (i : ℕ) : D i 0 = 0 := by
    change Module.finrank k (K _) = 0
    rw [hZ _ (fun h => by have := h.2; change L.2 ≤ L.2 - 1 + (0 : ℕ) at this; omega)]
    exact Module.finrank_zero_of_subsingleton
  have hD (i j : ℕ) := koszul_kernel_dimension M K e he hI (L.1 + (i : ℤ), L.2 + (j : ℤ))
  have hsum := sum_grid_differences (fun i j => koszulBetti M 0 (L.1 + i, L.2 + j)) D hDx hDy
    (by
      intro i j
      let r : Grade2 := (L.1 + (i : ℤ), L.2 + (j : ℤ))
      have h₁ : (L.1 - 1 + (i : ℤ), L.2 - 1 + ((j + 1 : ℕ) : ℤ)) = northwest r := by
        apply Prod.ext <;> dsimp [r, northwest, xGrade] <;> omega
      have h₂ : (L.1 - 1 + ((i + 1 : ℕ) : ℤ), L.2 - 1 + (j : ℤ)) = southeast r := by
        apply Prod.ext <;> dsimp [r, southeast, yGrade] <;> omega
      have h₃ : (L.1 - 1 + ((i + 1 : ℕ) : ℤ), L.2 - 1 + ((j + 1 : ℕ) : ℤ)) = r := by
        apply Prod.ext <;> dsimp [r] <;> omega
      have h₄ : (L.1 - 1 + (i : ℤ), L.2 - 1 + (j : ℤ)) = southwest r := by
        apply Prod.ext <;> dsimp [r, southwest, xyGrade] <;> omega
      dsimp only [D]
      rw [h₁, h₂, h₃, h₄]
      exact hD i j) X Y
  have hDT : D X Y = Module.finrank k (K T) := by
    have hx := hLT.1
    have hy := hLT.2
    have h : (L.1 - 1 + (X : ℤ), L.2 - 1 + (Y : ℤ)) = T := by
      apply Prod.ext <;> dsimp [X, Y] <;> omega
    exact congrArg (fun r => Module.finrank k (K r)) h
  have hdim : Module.finrank k (K T) ≤ p := by
    calc
      _ ≤ Module.finrank k (Fin p →₀ k) := (K T).finrank_le
      _ = p := by simp
  change ENat.card {q : Grade2 × ℕ // q.2 < koszulBetti M 0 q.1} ≤ _
  apply (enat_card_beta_grid _ L T hB).trans
  change ((∑ i ∈ Finset.range X, ∑ j ∈ Finset.range Y, koszulBetti M 0 (L.1 + i, L.2 + j) : ℕ) : ℕ∞) ≤ _
  rw [hsum, hDT]
  exact_mod_cast hdim

private theorem convex_corner_of_lowerBound (C : SpreadCurve) (b : Grade2)
    (hb : ∀ q ∈ C.toSpread.set, b ≤ q) : ∃ p, C.HasCorner .convex p := by
  let S := (fun q : Grade2 => q.1 + q.2) '' C.toSpread.set
  have hS : BddBelow S := ⟨b.1 + b.2, by
    rintro _ ⟨q, hq, rfl⟩
    exact add_le_add (hb q hq).1 (hb q hq).2⟩
  obtain ⟨p, hp, he⟩ := Int.csInf_mem (C.toSpread.connected.1.image _) hS
  refine ⟨p, hp, ?_, ?_⟩
  · intro h
    have hl : sInf S ≤ (p - xGrade).1 + (p - xGrade).2 := csInf_le hS ⟨_, h, rfl⟩
    change p.1 + p.2 = sInf S at he
    change sInf S ≤ p.1 - 1 + (p.2 - 0) at hl
    omega
  · intro h
    have hl : sInf S ≤ (p - yGrade).1 + (p - yGrade).2 := csInf_le hS ⟨_, h, rfl⟩
    change p.1 + p.2 = sInf S at he
    change sInf S ≤ p.1 - 0 + (p.2 - 1) at hl
    omega

/-- Corollary E, pp. 6 and 25–26. Each birth curve of a finitely generated module has a convex corner. -/
theorem corollaryE (M : Rep2 k) (hM : PFD M) (hfg : FinitelyGenerated M) :
    extendedCount M hM ≤ totalKoszulBetti M 0 := by
  let D := (corollary3_5 M hM).1.1.choose
  let E := D.toCurveFamily
  have hlf : E.LocallyFinite := (corollary3_5 M hM).1.1.choose_spec
  have hbet (p : Grade2) : koszulBetti M 0 p = E.cornerCount .convex p :=
    (theoremD M hM).zero p
  obtain ⟨g, a, π, hπ⟩ := hfg
  let : Epi π := hπ
  obtain ⟨b, hb⟩ := Finite.bddBelow_range a
  let R (i : E.Index) := (E.curve i).module k
  let ρ (i : E.Index) : E.module k ⟶ R i :=
    Sigma.desc fun j => if hj : j = i then eqToHom (congrArg R hj) else 0
  have corner (i : E.Index) : ∃ p, (E.curve i).HasCorner .convex p := by
    apply convex_corner_of_lowerBound _ b
    intro p hp
    by_contra hn
    have hρ : Sigma.ι R i ≫ ρ i = 𝟙 (R i) := by
      dsimp only [ρ]
      erw [Sigma.ι_comp_desc]
      simp only [dite_eq_left rfl, eqToHom_refl]
      rfl
    let F : free k (Fin g) a ⟶ R i := ((π ≫ cokernel.π (xyMap M)) ≫ D.iso.hom) ≫ ρ i
    let : Epi F := epi_comp' (epi_comp' (epi_comp' hπ inferInstance)
      (epi_of_epi_fac D.iso.inv_hom_id)) (epi_of_epi_fac hρ)
    let U := (E.curve i).toSpread.toConvexSupport
    let x : U.value k p := ⟨1, by simp [ConvexSupport.value, show p ∈ U.set from hp]⟩
    obtain ⟨w, hw⟩ := (ModuleCat.epi_iff_surjective (F.app p)).mp inferInstance
      (show (R i).obj p from x)
    have hw0 : w = 0 := by
      apply Subtype.ext
      apply Finsupp.ext
      intro j
      by_contra hj
      apply hn (le_trans (hb ⟨j, rfl⟩) ?_)
      exact (Finsupp.mem_supported k w.val).mp w.property (Finsupp.mem_support_iff.mpr hj)
    have hx : x = 0 := by
      rw [hw0, map_zero] at hw
      exact hw.symm
    exact one_ne_zero (congrArg Subtype.val hx)
  let I (p : Grade2) := {i : E.Index // (E.curve i).HasCorner .convex p}
  let η (p : Grade2) : I p ≃ Fin (koszulBetti M 0 p) := by
    let : Finite {i : E.Index // p ∈ (E.curve i).toSpread.set} := hlf p
    let : Finite (I p) := Finite.of_injective
      (fun i : I p => (⟨i.1, i.2.1⟩ : {i : E.Index // p ∈ (E.curve i).toSpread.set}))
      (fun _ _ h => Subtype.ext (congrArg (fun j => j.1) h))
    let : Fintype (I p) := Fintype.ofFinite _
    exact Fintype.equivFinOfCardEq (by rw [hbet, CurveFamily.cornerCount, Nat.card_eq_fintype_card])
  let F : (Σ p : Grade2, I p) → {q : Grade2 × ℕ // q.2 < koszulBetti M 0 q.1} :=
    fun t => ⟨(t.1, (η t.1 t.2).val), (η t.1 t.2).isLt⟩
  have hF : Function.Injective F := by
    rintro ⟨p, i⟩ ⟨q, j⟩ h
    have h' := congrArg (fun t => t.1) h
    have hpq : p = q := congrArg Prod.fst h'
    subst q
    have hij : i = j := (η p).injective (Fin.ext (congrArg Prod.snd h'))
    cases hij
    rfl
  let G : E.Index → Σ p : Grade2, I p :=
    fun i => ⟨(corner i).choose, i, (corner i).choose_spec⟩
  have hG : Function.Injective G := fun _ _ h => congrArg (fun t => t.2.1) h
  exact ENat.card_le_card_of_injective (hF.comp hG)

end P2505_13412
