import P2604_07022.Mobius

/-!
# Appendix A.1: hooks and relative Betti tables

Lemma A.17 is stated as the algebra isomorphism only. Its parts (1)–(3) and Proposition A.18 use
tensor products and `Tor` over the incidence algebra, which have no module category set up here, and
are not stated. Lemma A.19 is stated as full faithfulness on hook-decomposable modules; the
identification of the essential image with the projective `End(L)`-modules is not stated.
-/

open CategoryTheory CategoryTheory.Limits P2410_22242 P2208_00300 Opposite
open scoped Classical

noncomputable section

namespace P2604_07022

variable {P : Type} [PartialOrder P] [Fintype P] {k : Type} [Field k]

private theorem hook_birth_one (H : Hook P) :
    (1 : k) ∈ (hookSupport H.birth H.death).value k H.birth := by
  have hh : H.birth ∈ (hookSupport H.birth H.death).set := ⟨le_rfl, H.birth_lt_death.not_ge⟩
  simp [ConvexSupport.value, hh]

private theorem hook_eval_at (H : Hook P) {M : PMod P k}
    (f : hook k H.birth H.death ⟶ M) (a : P) (ha : a ∈ (hookSupport H.birth H.death).set)
    (v : (hookSupport H.birth H.death).value k a) :
    (f.app a).hom v = (v : k) • (M.map (homOfLE ha.1)).hom
      ((f.app H.birth).hom ⟨1, hook_birth_one H⟩) := by
  let U := hookSupport H.birth H.death
  let t : U.value k H.birth := ⟨1, hook_birth_one H⟩
  let p := homOfLE ha.1
  have hv : v = (v : k) • (U.map p).hom t := by
    apply Subtype.ext
    change (v : k) = (v : k) * ((U.map p).hom t : k)
    rw [U.map_coe, ite_eq_left ha, show (t : k) = 1 from rfl, mul_one]
  have hn := congrArg (fun z => z.hom t) (f.naturality p)
  exact (congrArg (f.app a).hom hv).trans (((f.app a).hom.map_smul _ _).trans
    (congrArg ((v : k) • ·) hn))

private theorem hook_eval (H : Hook P) (M : PMod P k) :
    (Function.Injective fun f : hook k H.birth H.death ⟶ M =>
      (f.app H.birth).hom ⟨1, hook_birth_one H⟩) ∧
    (∀ x : M.obj H.birth, (∃ f : hook k H.birth H.death ⟶ M,
        (f.app H.birth).hom ⟨1, hook_birth_one H⟩ = x) ↔
      ∀ (b : P) (hb : H.death = (b : WithTop P)),
        (M.map (homOfLE (WithTop.coe_le_coe.mp (hb ▸ H.birth_lt_death.le)))).hom x = 0) := by
  let U := hookSupport H.birth H.death
  let t : U.value k H.birth := ⟨1, hook_birth_one H⟩
  constructor
  · intro f g hfg
    apply NatTrans.ext
    funext a
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    change U.value k a at v
    by_cases ha : a ∈ U.set
    · rw [hook_eval_at H f a ha, hook_eval_at H g a ha]
      exact congrArg (fun x => (v : k) • (M.map (homOfLE ha.1)).hom x) hfg
    · have hv : v = 0 := Subtype.ext (U.value_coe_eq_zero ha v)
      change (f.app a).hom v = (g.app a).hom v
      exact (congrArg (f.app a).hom hv).trans ((f.app a).hom.map_zero.trans
        ((g.app a).hom.map_zero.symm.trans (congrArg (g.app a).hom hv).symm))
  · intro x
    constructor
    · rintro ⟨f, rfl⟩ b hb
      let p : H.birth ⟶ b := homOfLE (WithTop.coe_le_coe.mp (hb ▸ H.birth_lt_death.le))
      have hn := congrArg (fun z => z.hom t) (f.naturality p)
      have hnb : b ∉ U.set := fun h => h.2 (by rw [hb])
      have hp : (U.map p).hom t = 0 := Subtype.ext ((U.map_coe p t).trans (ite_eq_right hnb))
      change (f.app b).hom ((U.map p).hom t) = (M.map p).hom ((f.app H.birth).hom t) at hn
      exact hn.symm.trans ((congrArg (f.app b).hom hp).trans (f.app b).hom.map_zero)
    · intro hx
      refine ⟨{
        app a := ModuleCat.ofHom <| (LinearMap.toSpanSingleton k (M.obj a)
          (if ha : a ∈ U.set then (M.map (homOfLE ha.1)).hom x else 0)).comp (U.value k a).subtype
        naturality := ?_ }, ?_⟩
      · intro a b p
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro v
        change U.value k a at v
        change (((U.map p).hom v : k) • _) = (M.map p).hom ((v : k) • _)
        rw [U.map_coe, map_smul]
        by_cases ha : a ∈ U.set
        · rw [dif_pos ha]
          have hab := ha.1.trans (leOfHom p)
          have hn := congrArg (fun z => z.hom x) (M.map_comp (homOfLE ha.1) p)
          change (M.map (homOfLE hab)).hom x = (M.map p).hom ((M.map (homOfLE ha.1)).hom x) at hn
          by_cases hb : b ∈ U.set
          · rw [ite_eq_left hb, dif_pos hb, ← hn]
          · rw [ite_eq_right hb, dif_neg hb, zero_smul, ← hn]
            have hdb : H.death ≤ (b : WithTop P) := not_not.mp (fun h => hb ⟨hab, h⟩)
            obtain ⟨d, hd'⟩ := WithTop.ne_top_iff_exists.mp (fun h => WithTop.not_top_le_coe b (h ▸ hdb))
            have hd := hd'.symm
            let had := WithTop.coe_le_coe.mp (hd ▸ H.birth_lt_death.le)
            let hdb' := WithTop.coe_le_coe.mp (hd ▸ hdb)
            have hc := congrArg (fun z => z.hom x) (M.map_comp (homOfLE had) (homOfLE hdb'))
            change (M.map (homOfLE hab)).hom x = (M.map (homOfLE hdb')).hom ((M.map (homOfLE had)).hom x) at hc
            rw [hc, hx d hd, map_zero, smul_zero]
        · simp [U.value_coe_eq_zero ha v]
      · have h : H.birth ∈ U.set := ⟨le_rfl, H.birth_lt_death.not_ge⟩
        change (1 : k) • (if ha : H.birth ∈ U.set then (M.map (homOfLE ha.1)).hom x else 0) = x
        rw [dif_pos h, one_smul]
        exact congrArg (fun z => z.hom x) (M.map_id H.birth)

private theorem rankAt_eq_iff_lifts (S : ShortComplex (PMod P k)) (hS : S.ShortExact)
    {a b : P} (hab : a ≤ b) (h₁ : Module.Finite k (S.X₁.obj a))
    (h₂ : Module.Finite k (S.X₂.obj a)) (h₃ : Module.Finite k (S.X₃.obj a)) :
    rankAt S.X₂ hab = rankAt S.X₁ hab + rankAt S.X₃ hab ↔
      ∀ x : S.X₃.obj a, (S.X₃.map (homOfLE hab)).hom x = 0 →
        ∃ y : S.X₂.obj a, (S.X₂.map (homOfLE hab)).hom y = 0 ∧ (S.g.app a).hom y = x := by
  let p := homOfLE hab
  let A := (S.X₁.map p).hom
  let B := (S.X₂.map p).hom
  let C := (S.X₃.map p).hom
  let f := (S.f.app a).hom
  let g := (S.g.app a).hom
  have hs (c : P) := hS.map_of_exact ((evaluation P (ModuleCat.{0} k)).obj c)
  have hf (c : P) : Function.Injective (S.f.app c).hom := (ModuleCat.mono_iff_injective _).mp (hs c).mono_f
  have hg : Function.Surjective g := (ModuleCat.epi_iff_surjective _).mp (hs a).epi_g
  have he : LinearMap.range f = LinearMap.ker g := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp (hs a).exact
  have hn (x : S.X₁.obj a) : (S.f.app b).hom (A x) = B (f x) :=
    congrArg (fun v => v.hom x) (S.f.naturality p)
  let u : LinearMap.ker A →ₗ[k] LinearMap.ker B := (f.comp (LinearMap.ker A).subtype).codRestrict _
    (fun x => LinearMap.mem_ker.mpr ((hn x.1).symm.trans (by rw [LinearMap.mem_ker.mp x.2, map_zero])))
  let v : LinearMap.ker B →ₗ[k] LinearMap.ker C := (g.comp (LinearMap.ker B).subtype).codRestrict _
    (fun x => by
      have hh : (S.g.app b).hom (B x.1) = C (g x.1) := congrArg (fun z => z.hom x.1) (S.g.naturality p)
      exact LinearMap.mem_ker.mpr (hh.symm.trans (by rw [LinearMap.mem_ker.mp x.2, map_zero])))
  have hu : Function.Injective u := fun x y h => Subtype.ext (hf a (congrArg Subtype.val h))
  have huv : LinearMap.range u = LinearMap.ker v := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      have hx : f x.1 ∈ LinearMap.ker g := he ▸ LinearMap.mem_range_self f x.1
      exact LinearMap.mem_ker.mpr (Subtype.ext (LinearMap.mem_ker.mp hx))
    · intro hy
      have hgy : g y.1 = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hy)
      have hyr : y.1 ∈ LinearMap.range f := he.symm ▸ LinearMap.mem_ker.mpr hgy
      obtain ⟨x, hx⟩ := hyr
      have hax : A x = 0 := hf b ((hn x).trans (by rw [hx, LinearMap.mem_ker.mp y.2, map_zero]))
      exact ⟨⟨x, LinearMap.mem_ker.mpr hax⟩, Subtype.ext hx⟩
  have hdim := g.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hg, finrank_top, ← he, LinearMap.finrank_range_of_inj (hf a)] at hdim
  have hdim' := v.finrank_range_add_finrank_ker
  rw [← huv, LinearMap.finrank_range_of_inj hu] at hdim'
  have ha := A.finrank_range_add_finrank_ker
  have hb := B.finrank_range_add_finrank_ker
  have hc := C.finrank_range_add_finrank_ker
  have hv : Function.Surjective v ↔ ∀ x : S.X₃.obj a, C x = 0 →
      ∃ y : S.X₂.obj a, B y = 0 ∧ g y = x := by
    constructor
    · intro h x hx
      obtain ⟨y, hy⟩ := h ⟨x, LinearMap.mem_ker.mpr hx⟩
      exact ⟨y.1, LinearMap.mem_ker.mp y.2, congrArg Subtype.val hy⟩
    · intro h x
      obtain ⟨y, hy, eq⟩ := h x.1 (LinearMap.mem_ker.mp x.2)
      exact ⟨⟨y, LinearMap.mem_ker.mpr hy⟩, Subtype.ext eq⟩
  rw [← hv, ← LinearMap.range_eq_top, Submodule.eq_top_iff_finrank_eq]
  change (Module.finrank k (LinearMap.range B) : ℤ) =
    (Module.finrank k (LinearMap.range A) : ℤ) + (Module.finrank k (LinearMap.range C) : ℤ) ↔ _
  constructor <;> intro h <;> omega

private theorem rankExact_hook_lifts (S : ShortComplex (PMod P k))
    (h₁ : PFD S.X₁) (h₂ : PFD S.X₂) (h₃ : PFD S.X₃) (hS : S.ShortExact) :
    RankExact S ↔ ∀ H : Hook P, ∀ f : hook k H.birth H.death ⟶ S.X₃,
      ∃ g : hook k H.birth H.death ⟶ S.X₂, g ≫ S.g = f := by
  constructor
  · intro h H f
    let x := (f.app H.birth).hom ⟨1, hook_birth_one H⟩
    have hx := ((hook_eval H S.X₃).2 x).mp ⟨f, rfl⟩
    have hex : ∃ y : S.X₂.obj H.birth, (S.g.app H.birth).hom y = x ∧
        ∀ (b : P) (hb : H.death = (b : WithTop P)),
          (S.X₂.map (homOfLE (WithTop.coe_le_coe.mp (hb ▸ H.birth_lt_death.le)))).hom y = 0 := by
      by_cases ht : H.death = ⊤
      · have hg := (hS.map_of_exact ((evaluation P (ModuleCat.{0} k)).obj H.birth)).epi_g
        obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective _).mp hg x
        exact ⟨y, hy, fun b hb => (WithTop.coe_ne_top (hb.symm.trans ht)).elim⟩
      · obtain ⟨b, hb'⟩ := WithTop.ne_top_iff_exists.mp ht
        have hb := hb'.symm
        let hab := WithTop.coe_le_coe.mp (hb ▸ H.birth_lt_death.le)
        obtain ⟨y, hy, he⟩ := (rankAt_eq_iff_lifts S hS hab (h₁ _) (h₂ _) (h₃ _)).mp (h.2 hab) x (hx b hb)
        refine ⟨y, he, fun c hc => ?_⟩
        obtain rfl : b = c := WithTop.coe_injective (hb.symm.trans hc)
        exact hy
    obtain ⟨y, hy, hz⟩ := hex
    obtain ⟨g, hg⟩ := ((hook_eval H S.X₂).2 y).mpr hz
    refine ⟨g, (hook_eval H S.X₃).1 ?_⟩
    exact (congrArg (S.g.app H.birth).hom hg).trans hy
  · intro h
    refine ⟨hS, fun {a b} hab => (rankAt_eq_iff_lifts S hS hab (h₁ _) (h₂ _) (h₃ _)).mpr ?_⟩
    intro x hx
    by_cases e : a = b
    · subst b
      rw [show S.X₃.map (homOfLE hab) = 𝟙 (S.X₃.obj a) from S.X₃.map_id a] at hx
      exact ⟨0, map_zero _, by simp [show x = 0 from hx]⟩
    · let H : Hook P := ⟨a, (b : WithTop P), WithTop.coe_lt_coe.mpr (lt_of_le_of_ne hab e)⟩
      obtain ⟨f, hf⟩ := ((hook_eval H S.X₃).2 x).mpr (fun c hc => by
        obtain rfl : b = c := WithTop.coe_injective hc
        exact hx)
      obtain ⟨g, hg⟩ := h H f
      let y := (g.app a).hom ⟨1, hook_birth_one H⟩
      refine ⟨y, ((hook_eval H S.X₂).2 y).mp ⟨g, rfl⟩ b rfl, ?_⟩
      exact (congrArg (fun z : hook k H.birth H.death ⟶ S.X₃ => (z.app a).hom ⟨1, hook_birth_one H⟩) hg).trans hf

/-- Proposition A.16 (1), p. 23 ([BOO25]). A short complex of finite modules is rank-exact if and
only if `Hom(L, −)` sends it to a short exact sequence. -/
theorem propositionA_16_exact (S : ShortComplex (PMod P k)) (h₁ : PFD S.X₁) (h₂ : PFD S.X₂)
    (h₃ : PFD S.X₃) :
    RankExact S ↔ (S.map ((linearCoyoneda k (PMod P k)).obj (op (hookSum P k)))).ShortExact := by
  classical
  let G (i : HookIdx P) := hook k i.1.1.1 i.1.1.2
  let F := (linearCoyoneda k (PMod P k)).obj (op (hookSum P k))
  change RankExact S ↔ (S.map F).ShortExact
  constructor
  · intro h
    have hl := (rankExact_hook_lifts S h₁ h₂ h₃ h.1).mp h
    let : Mono S.f := h.1.mono_f
    refine { exact := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr ?_
             mono_f := ?_
             epi_g := (ModuleCat.epi_iff_surjective _).mpr ?_ }
    · ext u
      simp only [LinearMap.mem_range, LinearMap.mem_ker]
      change (∃ v : hookSum P k ⟶ S.X₁, v ≫ S.f = u) ↔ u ≫ S.g = 0
      constructor
      · rintro ⟨v, rfl⟩
        rw [Category.assoc, S.zero, comp_zero]
      · intro hu
        obtain ⟨v, hv⟩ := KernelFork.IsLimit.lift' h.1.fIsKernel u hu
        exact ⟨v, hv⟩
    · apply (ModuleCat.mono_iff_injective _).mpr
      intro u v huv
      change u ≫ S.f = v ≫ S.f at huv
      exact (cancel_mono S.f).mp huv
    · intro u
      have hl' (i : HookIdx P) : ∃ v : G i ⟶ S.X₂, v ≫ S.g = biproduct.ι G i ≫ u :=
        hl ⟨i.1.1.1, i.1.1.2, i.2⟩ _
      choose v hv using hl'
      refine ⟨biproduct.desc v, ?_⟩
      change biproduct.desc v ≫ S.g = u
      apply biproduct.hom_ext'
      intro i
      rw [biproduct.ι_desc_assoc, hv]
  · intro h
    let : F.Faithful := ⟨fun {M N} {f g} hfg => by
      apply NatTrans.ext
      funext a
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      let i : HookIdx P := ⟨⟨(a, ⊤), le_top⟩, WithTop.coe_lt_top a⟩
      let H : Hook P := ⟨a, ⊤, WithTop.coe_lt_top a⟩
      obtain ⟨v, hv⟩ := ((hook_eval H M).2 x).mpr (fun b hb => (WithTop.coe_ne_top hb.symm).elim)
      let w : hookSum P k ⟶ M := biproduct.π G i ≫ v
      have hw : w ≫ f = w ≫ g := congrArg (fun t => t.hom w) hfg
      have hw' : v ≫ f = v ≫ g := by
        simpa [w] using congrArg (fun t => biproduct.ι G i ≫ t) hw
      have h₀ := congrArg (fun t : G i ⟶ N => (t.app a).hom ⟨1, hook_birth_one H⟩) hw'
      change (f.app a).hom ((v.app a).hom ⟨1, hook_birth_one H⟩) =
        (g.app a).hom ((v.app a).hom ⟨1, hook_birth_one H⟩) at h₀
      change (v.app a).hom ⟨1, hook_birth_one H⟩ = x at hv
      rw [hv] at h₀
      exact h₀⟩
    have hs := ShortExact.reflects_shortExact_of_faithful F h
    apply (rankExact_hook_lifts S h₁ h₂ h₃ hs).mpr
    intro H f
    let i : HookIdx P := ⟨⟨(H.birth, H.death), H.birth_lt_death.le⟩, H.birth_lt_death⟩
    have hg := (ModuleCat.epi_iff_surjective _).mp h.epi_g
    change Function.Surjective (fun v : hookSum P k ⟶ S.X₂ => v ≫ S.g) at hg
    obtain ⟨v, hv⟩ := hg (biproduct.π G i ≫ f)
    exact ⟨biproduct.ι G i ≫ v, by simp [Category.assoc, hv]⟩

private theorem hook_nonzero_direction (H J : Hook P)
    {f : hook k H.birth H.death ⟶ hook k J.birth J.death} (hf : f ≠ 0) :
    (J.birth, J.death) ≤ (H.birth, H.death) := by
  let U := hookSupport J.birth J.death
  let x := (f.app H.birth).hom ⟨1, hook_birth_one H⟩
  have hx : x ≠ 0 := fun h => hf ((hook_eval H _).1 h)
  have hs : H.birth ∈ U.set := by
    by_contra hn
    exact hx (Subtype.ext (U.value_coe_eq_zero hn x))
  refine ⟨hs.1, ?_⟩
  by_contra hn
  have hnt : H.death ≠ ⊤ := fun h => hn (h.symm ▸ le_top)
  obtain ⟨b, hb'⟩ := WithTop.ne_top_iff_exists.mp hnt
  have hb := hb'.symm
  let p := homOfLE (WithTop.coe_le_coe.mp (hb ▸ H.birth_lt_death.le))
  have hz : (U.map p).hom x = 0 := ((hook_eval H _).2 x).mp ⟨f, rfl⟩ b hb
  have hbi : b ∈ U.set := ⟨hs.1.trans (leOfHom p), fun h => hn (hb.symm ▸ h)⟩
  exact hx (Subtype.ext (((U.map_coe p x).trans (ite_eq_left hbi)).symm.trans (congrArg Subtype.val hz)))

private theorem hook_self_iso (H : Hook P) (f : hook k H.birth H.death ⟶ hook k H.birth H.death)
    (hf : f ≠ 0) : IsIso f := by
  let x := (f.app H.birth).hom ⟨1, hook_birth_one H⟩
  let r : k := (x : (hookSupport H.birth H.death).value k _).1
  have he : f = r • 𝟙 _ := (hook_eval H _).1 (Subtype.ext (mul_one r).symm)
  have hr : r ≠ 0 := fun h => hf (by rw [he, h, zero_smul])
  rw [he]
  refine ⟨r⁻¹ • 𝟙 _, ?_, ?_⟩ <;> simp [Linear.smul_comp, Linear.comp_smul, smul_smul, hr]

private theorem hook_biprod_finite {I : Type} [Fintype I] (H : I → HookIdx P) :
    PFD (⨁ fun i => hook k (H i).1.1.1 (H i).1.1.2) := by
  let G (i : I) := hook k (H i).1.1.1 (H i).1.1.2
  intro a
  letI (i : I) : Module.Finite k ((G i).obj a) :=
    inferInstanceAs (Module.Finite k ((hookSupport (H i).1.1.1 (H i).1.1.2).value k a))
  let t : (⨁ G).obj a →ₗ[k] ((i : I) → (G i).obj a) :=
    LinearMap.pi fun i => ((biproduct.π G i).app a).hom
  apply Module.Finite.of_injective t
  intro x y hxy
  have h (v : (⨁ G).obj a) :
      (∑ i, ((biproduct.ι G i).app a).hom (t v i)) = v := by
    have ht := congrArg (fun f : (⨁ G) ⟶ (⨁ G) => (f.app a).hom v) (biproduct.total (f := G))
    simpa only [NatTrans.app_sum, ModuleCat.hom_sum, LinearMap.sum_apply, NatTrans.comp_app,
      ModuleCat.hom_comp, LinearMap.comp_apply, NatTrans.id_app, ModuleCat.hom_id, LinearMap.id_apply,
      t, LinearMap.pi_apply] using ht
  rw [← h x, ← h y, hxy]

private theorem exists_hook_lift (M : PMod P k) (hM : PFD M) :
    ∃ (n : ℕ) (H : Fin n → HookIdx P) (q : (⨁ fun i => hook k (H i).1.1.1 (H i).1.1.2) ⟶ M),
      ∀ J : HookIdx P, ∀ f : hook k J.1.1.1 J.1.1.2 ⟶ M,
        ∃ g : hook k J.1.1.1 J.1.1.2 ⟶ _, g ≫ q = f := by
  classical
  let H (i : HookIdx P) : Hook P := ⟨i.1.1.1, i.1.1.2, i.2⟩
  let G (i : HookIdx P) := hook k (H i).birth (H i).death
  let V (i : HookIdx P) := G i ⟶ M
  letI (i : HookIdx P) : Module.Finite k (V i) := by
    let t : V i →ₗ[k] M.obj (H i).birth :=
      {toFun := fun f => (f.app (H i).birth).hom ⟨1, hook_birth_one (H i)⟩
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl}
    letI := hM (H i).birth
    exact Module.Finite.of_injective t (hook_eval (H i) M).1
  let I := Σ i : HookIdx P, Fin (Module.finrank k (V i))
  let e := (Fintype.equivFin I).symm
  let b (i : HookIdx P) := Module.finBasis k (V i)
  let F (j : Fin (Fintype.card I)) := G (e j).1
  let q : (⨁ F) ⟶ M := biproduct.desc (fun j => b (e j).1 (e j).2)
  refine ⟨Fintype.card I, (fun j => (e j).1), q, ?_⟩
  intro J f
  let v (l : Fin (Module.finrank k (V J))) : G J ⟶ (⨁ F) :=
    eqToHom (congrArg (fun i : I => G i.1) (e.apply_symm_apply ⟨J, l⟩).symm) ≫
      biproduct.ι F (e.symm ⟨J, l⟩)
  let u := (b J).constr k v
  have he : (Linear.rightComp k (G J) q).comp u = LinearMap.id := by
    apply (b J).ext
    intro l
    change u (b J l) ≫ q = b J l
    rw [(b J).constr_basis, show v l ≫ q = b J l by
      simp only [v, Category.assoc, q, biproduct.ι_desc]
      have h (t : I) (ht : t = ⟨J, l⟩) :
          eqToHom (congrArg (fun i : I => G i.1) ht.symm) ≫ b t.1 t.2 = b J l := by
        subst t
        simp
      exact h _ (e.apply_symm_apply ⟨J, l⟩)]
  exact ⟨u f, LinearMap.congr_fun he f⟩

/-- Proposition A.16 (2), p. 23 ([BOO25]). The rank-projective modules are the hook-decomposable
modules. -/
theorem propositionA_16_projective (M : PMod P k) :
    (rankExactClass P k).Projective M ↔ PFD M ∧ ∃ m : HookIdx P → ℕ, IsHookDecomp M m := by
  classical
  constructor
  · intro hM
    refine ⟨hM.1, ?_⟩
    let HK (i : HookIdx P) := hook k i.1.1.1 i.1.1.2
    let J (i : HookIdx P) : Hook P := ⟨i.1.1.1, i.1.1.2, i.2⟩
    let A (n : ℕ) := ∃ (H : Fin n → HookIdx P) (q : (⨁ fun i => HK (H i)) ⟶ M),
      ∀ i : HookIdx P, ∀ f : HK i ⟶ M, ∃ g : HK i ⟶ _, g ≫ q = f
    have ha : ∃ n, A n := exists_hook_lift M hM.1
    let n := Nat.find ha
    obtain ⟨H, q, hq⟩ := Nat.find_spec ha
    let G := HK ∘ H
    change (⨁ G) ⟶ M at q
    let S := ShortComplex.mk (kernel.ι q) q (kernel.condition q)
    have hepi : Epi q := by
      constructor
      intro Z f g hfg
      apply NatTrans.ext
      funext a
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      let j : HookIdx P := ⟨⟨(a, ⊤), le_top⟩, WithTop.coe_lt_top a⟩
      obtain ⟨z, hz⟩ := ((hook_eval (J j) M).2 x).mpr (fun b hb => (WithTop.coe_ne_top hb.symm).elim)
      obtain ⟨w, hw⟩ := hq j z
      let t := (w.app a).hom ⟨1, hook_birth_one (J j)⟩
      have eq : (q.app a).hom t = x := (congrArg (fun s : HK j ⟶ M =>
        (s.app a).hom ⟨1, hook_birth_one (J j)⟩) hw).trans hz
      rw [← eq]
      exact congrArg (fun s : (⨁ G) ⟶ Z => (s.app a).hom t) hfg
    let : Epi q := hepi
    have hG : PFD (⨁ G) := hook_biprod_finite H
    have hK : PFD (kernel q) := by
      intro a
      letI := hG a
      exact Module.Finite.of_injective ((kernel.ι q).app a).hom ((ModuleCat.mono_iff_injective _).mp inferInstance)
    have hS : S.ShortExact := { exact := ShortComplex.exact_kernel q }
    have hr : RankExact S := (rankExact_hook_lifts S hK hG hM.1 hS).mpr (fun X f =>
      hq ⟨⟨(X.birth, X.death), X.birth_lt_death.le⟩, X.birth_lt_death⟩ f)
    obtain ⟨s, hs⟩ := hM.2 S ⟨hK, hG, hM.1, hr⟩ (𝟙 M)
    change M ⟶ (⨁ G) at s
    change s ≫ q = 𝟙 M at hs
    let T := ⨁ G
    let x : T ⟶ T := 𝟙 T - q ≫ s
    have hxq : x ≫ q = 0 := by simp [x, Preadditive.sub_comp, Category.assoc, hs]
    have hxx : x ≫ x = x := by
      change x ≫ (𝟙 T - q ≫ s) = x
      rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hxq, zero_comp, sub_zero]
    let D (i j : Fin n) := biproduct.ι G i ≫ x ≫ biproduct.π G j
    have hD (i j : Fin n) (he : H i = H j) : D i j = 0 := by
      by_contra hn
      let f := D i j
      let e : G j ≅ G i := eqToIso (congrArg HK he.symm)
      have hne : f ≫ e.hom ≠ 0 := fun hz => hn ((cancel_mono e.hom).mp (hz.trans zero_comp.symm))
      let : IsIso (f ≫ e.hom) := hook_self_iso (J (H i)) _ hne
      let : IsIso f := IsIso.of_isIso_comp_right f e.hom
      let I := {l : Fin n // l ≠ j}
      let G' (l : I) := G l.1
      let q' : (⨁ G') ⟶ M := biproduct.desc (fun l => biproduct.ι G l.1 ≫ q)
      have hsum : (∑ l : Fin n, D i l ≫ biproduct.ι G l ≫ q) = 0 := by
        calc
          _ = (biproduct.ι G i ≫ x) ≫ (∑ l, biproduct.π G l ≫ biproduct.ι G l) ≫ q := by
            simp only [D, Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
            rfl
          _ = 0 := by rw [biproduct.total, Category.id_comp, Category.assoc, hxq, comp_zero]
      have hp : (∑ l : I, D i l.1 ≫ biproduct.ι G l.1 ≫ q) = -(f ≫ biproduct.ι G j ≫ q) := by
        let w (l : Fin n) := D i l ≫ biproduct.ι G l ≫ q
        change (∑ l : I, w l.1) = -w j
        have hw : (∑ l : I, w l.1) = ∑ l ∈ (Finset.univ : Finset (Fin n)).erase j, w l := by
          rw [← Finset.filter_ne']
          exact (congrArg (fun z : Finset I => ∑ l ∈ z, w l.1)
            (Finset.subtype_univ (fun l : Fin n => l ≠ j)).symm).trans
            (Finset.sum_subtype_eq_sum_filter w (p := fun l => l ≠ j))
        rw [hw]
        exact eq_neg_of_add_eq_zero_left ((Finset.sum_erase_add _ w (Finset.mem_univ j)).trans hsum)
      let t : G j ⟶ (⨁ G') := -(inv f ≫ biproduct.lift (fun l : I => D i l.1))
      have ht : t ≫ q' = biproduct.ι G j ≫ q := by
        have hd : biproduct.lift (fun l : I => D i l.1) ≫ q' =
            ∑ l : I, D i l.1 ≫ biproduct.ι G l.1 ≫ q := biproduct.lift_desc
        simp only [t, Preadditive.neg_comp, Category.assoc, hd, hp, Preadditive.comp_neg,
          neg_neg, IsIso.inv_hom_id_assoc]
      let u : T ⟶ (⨁ G') := biproduct.desc (fun l =>
        if hl : l = j then eqToHom (congrArg G hl) ≫ t else biproduct.ι G' ⟨l, hl⟩)
      have hu : u ≫ q' = q := by
        apply biproduct.hom_ext'
        intro l
        rw [biproduct.ι_desc_assoc]
        by_cases hl : l = j
        · subst l
          simpa only [dite_true, eqToHom_refl, Category.id_comp] using ht
        · rw [dite_eq_right hl, biproduct.ι_desc]
      let d := (Fintype.equivFin I).symm
      let z := biproduct.reindex d G'
      have hl : A (Fintype.card I) := ⟨fun l => H (d l).1, z.hom ≫ q', fun l a => by
        obtain ⟨b, hb⟩ := hq l a
        exact ⟨b ≫ u ≫ z.inv, by simp [Category.assoc, hu, hb]⟩⟩
      have hc : Fintype.card I < n := (Fintype.card_subtype_lt (p := fun l : Fin n => l ≠ j)
        (x := j) (not_not_intro rfl)).trans_eq (Fintype.card_fin n)
      exact (Nat.not_lt_of_ge (Nat.find_min' ha hl)) hc
    let L (i : Fin n) := (H i).1
    have hd (i j : Fin n) (h : D i j ≠ 0) : L j < L i := by
      have hle : L j ≤ L i := hook_nonzero_direction (J (H i)) (J (H j)) h
      exact lt_of_le_of_ne hle (fun eq => h (hD i j (Subtype.ext eq.symm)))
    have hz (i : Fin n) : ∀ j : Fin n, D i j = 0 := by
      have wf : WellFounded (fun i j : Fin n => L i < L j) := InvImage.wf L Finite.to_wellFoundedLT
      induction i using wf.induction with
      | _ i ih =>
        intro j
        have hd' : D i j = (∑ l, D i l ≫ D l j) := by
          calc
            _ = biproduct.ι G i ≫ (x ≫ x) ≫ biproduct.π G j := by rw [hxx]
            _ = (biproduct.ι G i ≫ x) ≫ (∑ l, biproduct.π G l ≫ biproduct.ι G l) ≫
                x ≫ biproduct.π G j := by
              rw [biproduct.total]
              simp only [Category.assoc]
              erw [Category.id_comp]
            _ = _ := by
              simp only [D, Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
              rfl
        rw [hd']
        refine Finset.sum_eq_zero fun l _ => ?_
        by_cases h : D i l = 0
        · rw [h, zero_comp]
        · rw [ih l (hd i l h) j, comp_zero]
    have hx : x = 0 := by
      apply biproduct.hom_ext'
      intro i
      apply biproduct.hom_ext
      intro j
      simpa only [comp_zero, zero_comp, Category.assoc] using hz i j
    have hqs : q ≫ s = 𝟙 T := (sub_eq_zero.mp hx).symm
    let e : M ≅ T := ⟨s, q, hs, hqs⟩
    let m (i : HookIdx P) := Fintype.card {j : Fin n // H j = i}
    let d : (Σ i : HookIdx P, Fin (m i)) ≃ Fin n :=
      (Equiv.sigmaCongrRight (fun i => (Fintype.equivFin {j : Fin n // H j = i}).symm)).trans
        (Equiv.sigmaFiberEquiv H)
    have hd' (i : Σ i : HookIdx P, Fin (m i)) : H (d i) = i.1 :=
      ((Fintype.equivFin {j : Fin n // H j = i.1}).symm i.2).2
    refine ⟨m, ⟨e ≪≫ (biproduct.reindex d G).symm ≪≫ biproduct.mapIso (fun i => ?_)⟩⟩
    exact eqToIso (congrArg HK (hd' i))
  · rintro ⟨hM, m, ⟨e⟩⟩
    refine ⟨hM, fun S hS f => ?_⟩
    have hr : RankExact S := hS.2.2.2
    have hl := (rankExact_hook_lifts S hS.1 hS.2.1 hS.2.2.1 hr.1).mp hr
    let G (i : Σ i : HookIdx P, Fin (m i)) : PMod P k := hook k i.1.1.1.1 i.1.1.1.2
    change M ≅ ⨁ G at e
    have hg (i : Σ i : HookIdx P, Fin (m i)) : ∃ g : G i ⟶ S.X₂,
        g ≫ S.g = biproduct.ι G i ≫ e.inv ≫ f :=
      hl ⟨i.1.1.1.1, i.1.1.1.2, i.1.2⟩ _
    choose g hg using hg
    refine ⟨e.hom ≫ biproduct.desc g, ?_⟩
    rw [Category.assoc, ← e.hom_inv_id_assoc f]
    congr 1
    apply biproduct.hom_ext'
    intro i
    rw [biproduct.ι_desc_assoc, hg]

private theorem mem_diagIdeal_iff (f : IncidenceAlgebra k (IntP P)) :
    f ∈ TwoSidedIdeal.span {diagIdem P k} ↔
      ∀ a b : IntP P, ¬ a.1.2 ≤ (b.1.1 : WithTop P) → f a b = 0 := by
  classical
  let R := IncidenceAlgebra k (IntP P)
  let I : TwoSidedIdeal R := TwoSidedIdeal.mk'
    {g | ∀ a b : IntP P, ¬ a.1.2 ≤ (b.1.1 : WithTop P) → g a b = 0}
    (by intro a b _; rfl)
    (by
      intro x y hx hy a b hab
      change (x + y) a b = 0
      rw [IncidenceAlgebra.add_apply, hx a b hab, hy a b hab, add_zero])
    (by
      intro x hx a b hab
      change (-x) a b = 0
      rw [IncidenceAlgebra.neg_apply, hx a b hab, neg_zero])
    (by
      intro x y hy a b hab
      rw [IncidenceAlgebra.mul_apply]
      refine Finset.sum_eq_zero fun c hc => ?_
      have hac : a ≤ c := (Finset.mem_Icc.mp hc).1
      have h : a.1.2 ≤ c.1.2 := (show a.1 ≤ c.1 from hac).2
      rw [hy c b (fun hcb => hab (h.trans hcb)), mul_zero])
    (by
      intro x y hx a b hab
      rw [IncidenceAlgebra.mul_apply]
      refine Finset.sum_eq_zero fun c hc => ?_
      have hcb : c ≤ b := (Finset.mem_Icc.mp hc).2
      have h : c.1.1 ≤ b.1.1 := (show c.1 ≤ b.1 from hcb).1
      rw [hx a c (fun hac => hab (hac.trans (WithTop.coe_le_coe.mpr h))), zero_mul])
  constructor
  · intro hf
    have hspan : TwoSidedIdeal.span {diagIdem P k} ≤ I := TwoSidedIdeal.span_le.mpr (by
      intro g hg
      rcases Set.mem_singleton_iff.mp hg with rfl
      change ∀ a b : IntP P, ¬ a.1.2 ≤ (b.1.1 : WithTop P) → (diagIdem P k - 0) a b = 0
      rw [sub_zero]
      intro a b hab
      exact ite_eq_right (by rintro ⟨rfl, h⟩; exact hab h.ge))
    have hi := hspan hf
    change ∀ a b : IntP P, ¬ a.1.2 ≤ (b.1.1 : WithTop P) → (f - 0) a b = 0 at hi
    rwa [sub_zero] at hi
  · intro hf
    let E (a b : IntP P) (r : k) : R := ⟨fun x y => if x = a ∧ y = b ∧ a ≤ b then r else 0,
      fun x y h => ite_eq_right (by rintro ⟨rfl, rfl, h'⟩; exact h h')⟩
    have hE (a b : IntP P) (r : k) : ∀ x y, E a b r x y = if x = a ∧ y = b ∧ a ≤ b then r else 0 :=
      fun _ _ => rfl
    let J : TwoSidedIdeal R := TwoSidedIdeal.span {diagIdem P k}
    have hdiag : diagIdem P k ∈ J := TwoSidedIdeal.subset_span (Set.mem_singleton _)
    have hJ (a b : IntP P) : E a b (f a b) ∈ J := by
      by_cases hab : a ≤ b
      · by_cases h : a.1.2 ≤ (b.1.1 : WithTop P)
        · let c : IntP P := ⟨(b.1.1, b.1.1), le_rfl⟩
          have hac : a ≤ c := ⟨(show a.1 ≤ b.1 from hab).1, h⟩
          have hcb : c ≤ b := ⟨le_rfl, b.2⟩
          have hmul₁ : E a c (f a b) * diagIdem P k = E a c (f a b) := by
            ext x y
            rw [IncidenceAlgebra.mul_apply, hE]
            by_cases hx : x = a
            · subst x
              rw [Finset.sum_eq_single c]
              · by_cases hy : y = c
                · subst y
                  have hcc : diagIdem P k c c = 1 := by
                    change (if c = c ∧ (c.1.1 : WithTop P) = c.1.2 then (1 : k) else 0) = 1
                    exact ite_eq_left ⟨rfl, rfl⟩
                  rw [hcc, mul_one, hE]
                · simp [hE, diagIdem, hy, Ne.symm hy]
              · intro z _ hz
                simp [hE, hz]
              · intro hz
                have hy : y ≠ c := fun hy => hz (by subst y; exact Finset.mem_Icc.mpr ⟨hac, le_rfl⟩)
                have hc : diagIdem P k c y = 0 := ite_eq_right (fun he => hy he.1.symm)
                simp [hE, hy, hc]
            · simp [hE, hx]
          have hmul₂ : E a c (f a b) * E c b 1 = E a b (f a b) := by
            ext x y
            rw [IncidenceAlgebra.mul_apply, hE]
            by_cases hx : x = a <;> by_cases hy : y = b
            · subst x
              subst y
              rw [Finset.sum_eq_single_of_mem c (Finset.mem_Icc.mpr ⟨hac, hcb⟩)]
              · simp [hE, hac, hcb, hab]
              · intro z _ hz
                simp [hE, hz]
            · simp [hE, hy]
            · simp [hE, hx]
            · simp [hE, hx]
          rw [← hmul₂, ← hmul₁]
          exact J.mul_mem_right _ _ (J.mul_mem_left _ _ hdiag)
        · simp only [hf a b h]
          have he : E a b 0 = 0 := by ext x y; simp [hE]
          rw [he]
          exact J.zero_mem
      · have he : E a b (f a b) = 0 := by ext x y; simp [hE, hab]
        rw [he]
        exact J.zero_mem
    have he : f = ∑ a : IntP P, ∑ b : IntP P, E a b (f a b) := by
      apply IncidenceAlgebra.ext
      intro a b hab
      let v : R →+ k := ⟨⟨fun r => r a b, rfl⟩, fun _ _ => rfl⟩
      change v f = v (∑ x : IntP P, ∑ y : IntP P, E x y (f x y))
      rw [map_sum]
      simp_rw [map_sum]
      change f a b = ∑ x : IntP P, ∑ y : IntP P, E x y (f x y) a b
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b, hE, ite_eq_left ⟨rfl, rfl, hab⟩]
        · intro y _ hy
          exact ite_eq_right (fun hh => hy hh.2.1.symm)
        · simp
      · intro x _ hx
        exact Finset.sum_eq_zero (fun y _ => ite_eq_right (fun hh => hx hh.1.symm))
      · simp
    change f ∈ J
    rw [he]
    exact sum_mem (fun a _ => sum_mem (fun b _ => hJ a b))

/-- Lemma A.17, p. 23. `End(L) ≅ k(Int P)/(e)` as rings. -/
theorem lemmaA_17 : Nonempty (End (hookSum P k) ≃+* quotientAlgebra P k) := by
  classical
  let R := IncidenceAlgebra k (IntP P)
  let H (i : HookIdx P) : Hook P := ⟨i.1.1.1, i.1.1.2, i.2⟩
  let G (i : HookIdx P) := hook k (H i).birth (H i).death
  let U (i : HookIdx P) := hookSupport (H i).birth (H i).death
  let A (i j : IntP P) := ¬ i.1.2 ≤ (j.1.1 : WithTop P)
  let c (i j : HookIdx P) : (G j ⟶ G i) →ₗ[k] k :=
    { toFun := fun f => ((f.app (H j).birth).hom ⟨1, hook_birth_one (H j)⟩ : (U i).value k _).1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hc (i j : HookIdx P) : Function.Injective (c i j) :=
    fun _ _ h => (hook_eval (H j) (G i)).1 (Subtype.ext h)
  have hzero (i j : HookIdx P) (f : G j ⟶ G i) (hf : c i j f ≠ 0) : i.1 ≤ j.1 ∧ A i.1 j.1 := by
    let x := (f.app (H j).birth).hom ⟨1, hook_birth_one (H j)⟩
    have hs : (H j).birth ∈ (U i).set := by
      by_contra hn
      exact hf ((U i).value_coe_eq_zero hn x)
    have hd : (H i).death ≤ (H j).death := by
      by_contra hd
      have hnt : (H j).death ≠ ⊤ := fun h => hd (h.symm ▸ le_top)
      obtain ⟨b, hb'⟩ := WithTop.ne_top_iff_exists.mp hnt
      have hb := hb'.symm
      let p := homOfLE (WithTop.coe_le_coe.mp (hb ▸ (H j).birth_lt_death.le))
      have hz : ((U i).map p).hom x = 0 := ((hook_eval (H j) (G i)).2 x).mp ⟨f, rfl⟩ b hb
      have hbi : b ∈ (U i).set := ⟨hs.1.trans (leOfHom p), fun h => hd (hb.symm ▸ h)⟩
      exact hf ((((U i).map_coe p x).trans (ite_eq_left hbi)).symm.trans (congrArg Subtype.val hz))
    exact ⟨⟨hs.1, hd⟩, hs.2⟩
  have hL (i j : HookIdx P) (r : k) (h : i.1 ≤ j.1 ∧ A i.1 j.1) : ∃ f, c i j f = r := by
    have hi : (H j).birth ∈ (U i).set := ⟨(show i.1.1 ≤ j.1.1 from h.1).1, h.2⟩
    let x : (U i).value k (H j).birth := ⟨r, by simp [ConvexSupport.value, hi]⟩
    obtain ⟨f, hf⟩ := ((hook_eval (H j) (G i)).2 x).mpr (fun b hb => by
      have hnb : b ∉ (U i).set := fun hnb => hnb.2 (hb ▸ (show i.1.1 ≤ j.1.1 from h.1).2)
      let p := homOfLE (WithTop.coe_le_coe.mp (hb ▸ (H j).birth_lt_death.le))
      exact Subtype.ext (((U i).map_coe p x).trans (ite_eq_right hnb)))
    exact ⟨f, congrArg Subtype.val hf⟩
  have hcomp (i l j : HookIdx P) (u : G j ⟶ G l) (v : G l ⟶ G i)
      (hi : (H j).birth ∈ (U i).set) : c i j (u ≫ v) = c i l v * c l j u := by
    let x := (u.app (H j).birth).hom ⟨1, hook_birth_one (H j)⟩
    change ((v.app (H j).birth).hom x : (U i).value k _).1 = _
    by_cases hl : (H j).birth ∈ (U l).set
    · have he := hook_eval_at (H l) v (H j).birth hl x
      have hh := congrArg Subtype.val he
      change ((v.app (H j).birth).hom x : (U i).value k _).1 =
        (x : (U l).value k _).1 * ((((U i).map (homOfLE hl.1)).hom
          ((v.app (H l).birth).hom ⟨1, hook_birth_one (H l)⟩)) : (U i).value k _).1 at hh
      let y : (U i).value k (H l).birth := (v.app (H l).birth).hom ⟨1, hook_birth_one (H l)⟩
      have hm := ((U i).map_coe (homOfLE hl.1) y).trans (ite_eq_left hi)
      exact hh.trans ((congrArg (fun t : k => (x : (U l).value k _).1 * t) hm).trans (mul_comm _ _))
    · have hx : x = 0 := Subtype.ext ((U l).value_coe_eq_zero hl x)
      have hh := congrArg Subtype.val ((v.app (H j).birth).hom.map_zero :
        (v.app (H j).birth).hom (0 : (U l).value k _) = 0)
      change ((v.app (H j).birth).hom x : (U i).value k _).1 = c i l v * (x : (U l).value k _).1
      rw [hx, hh]
      exact (mul_zero _).symm
  let lift (i j : HookIdx P) (r : k) : G j ⟶ G i :=
    if h : i.1 ≤ j.1 ∧ A i.1 j.1 then (hL i j r h).choose else 0
  have hlift (i j : HookIdx P) (r : k) : c i j (lift i j r) = if i.1 ≤ j.1 ∧ A i.1 j.1 then r else 0 := by
    by_cases h : i.1 ≤ j.1 ∧ A i.1 j.1
    · simp only [lift, dif_pos h, ite_eq_left h]
      exact (hL i j r h).choose_spec
    · simp [lift, h]
  let ι := biproduct.ι G
  let π := biproduct.π G
  let matrix (f : End (hookSum P k)) (i j : HookIdx P) := ι j ≫ f.asHom ≫ π i
  have hext (f g : End (hookSum P k)) (h : ∀ i j, c i j (matrix f i j) = c i j (matrix g i j)) : f = g := by
    apply End.ext
    apply biproduct.hom_ext'
    intro j
    apply biproduct.hom_ext
    intro i
    simpa only [Category.assoc] using hc i j (h i j)
  let ρ (f : R) : End (hookSum P k) := End.of <|
    biproduct.desc fun j => biproduct.lift fun i => lift i j (f i.1 j.1)
  have hρ (f : R) (i j : HookIdx P) : c i j (matrix (ρ f) i j) =
      if i.1 ≤ j.1 ∧ A i.1 j.1 then f i.1 j.1 else 0 := by
    change c i j (biproduct.ι G j ≫ (biproduct.desc fun j => biproduct.lift fun i => lift i j (f i.1 j.1)) ≫
      biproduct.π G i) = _
    rw [biproduct.ι_desc_assoc, biproduct.lift_π, hlift]
  have hMmul (f g : End (hookSum P k)) (i j : HookIdx P) :
      matrix (f * g) i j = ∑ l, matrix g l j ≫ matrix f i l := by
    change ι j ≫ (g.asHom ≫ f.asHom) ≫ π i = _
    calc
      _ = (ι j ≫ g.asHom) ≫ (∑ l, π l ≫ ι l) ≫ f.asHom ≫ π i := by
        simp only [ι, π, biproduct.total, Category.id_comp, Category.assoc]
        erw [Category.id_comp]
      _ = _ := by simp only [matrix, Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
  have hMzero (i j : HookIdx P) : matrix 0 i j = 0 := by simp [matrix]
  have hMadd (f g : End (hookSum P k)) (i j : HookIdx P) :
      matrix (f + g) i j = matrix f i j + matrix g i j := by
    simp [matrix, Preadditive.add_comp, Preadditive.comp_add]
  let ψ : R →+* End (hookSum P k) :=
    { toFun := ρ
      map_zero' := by
        apply hext
        intro i j
        rw [hρ, hMzero, map_zero, IncidenceAlgebra.zero_apply, ite_self]
      map_add' := by
        intro f g
        apply hext
        intro i j
        rw [hρ, hMadd, map_add, hρ, hρ, IncidenceAlgebra.add_apply]
        by_cases h : i.1 ≤ j.1 ∧ A i.1 j.1
        · simp only [ite_eq_left h]
        · simp only [ite_eq_right h, add_zero]
      map_one' := by
        apply hext
        intro i j
        by_cases h : j = i
        · subst j
          rw [hρ, ite_eq_left ⟨le_rfl, i.2.not_ge⟩]
          change (1 : R) i.1 i.1 = c i i (ι i ≫ 𝟙 (⨁ G) ≫ π i)
          rw [Category.id_comp, show ι i ≫ π i = 𝟙 _ from biproduct.ι_π_self G i,
            IncidenceAlgebra.one_apply, ite_eq_left rfl]
          rfl
        · have hz : matrix 1 i j = 0 := by
            change ι j ≫ 𝟙 (⨁ G) ≫ π i = 0
            rw [Category.id_comp]
            exact biproduct.ι_π_ne G h
          have hn : i.1 ≠ j.1 := fun e => h (Subtype.ext e.symm)
          have h₁ : (1 : R) i.1 j.1 = 0 := (IncidenceAlgebra.one_apply _ _).trans (ite_eq_right hn)
          rw [hρ, hz, map_zero, h₁, ite_self]
      map_mul' := by
        intro f g
        apply hext
        intro i j
        by_cases h : i.1 ≤ j.1 ∧ A i.1 j.1
        · rw [hρ, ite_eq_left h, hMmul, map_sum, IncidenceAlgebra.mul_apply]
          let s := Finset.Icc i.1 j.1
          let t := (Finset.univ : Finset (HookIdx P)).filter (fun l => l.1 ∈ s)
          have hi : (H j).birth ∈ (U i).set := ⟨(show i.1.1 ≤ j.1.1 from h.1).1, h.2⟩
          have hlt (l : IntP P) (hl : l ∈ s) : (l.1.1 : WithTop P) < l.1.2 := by
            have h₁ := (show i.1.1 ≤ l.1 from (Finset.mem_Icc.mp hl).1).2
            have h₂ := (show l.1 ≤ j.1.1 from (Finset.mem_Icc.mp hl).2).1
            exact lt_of_le_of_ne l.2 (fun he => h.2 (h₁.trans (he ▸ WithTop.coe_le_coe.mpr h₂)))
          have ht : (∑ l ∈ t, c i j (matrix (ρ g) l j ≫ matrix (ρ f) i l)) =
              ∑ l : HookIdx P, c i j (matrix (ρ g) l j ≫ matrix (ρ f) i l) := by
            apply Finset.sum_subset (Finset.filter_subset _ _)
            intro l _ hl
            rw [hcomp i l j _ _ hi, hρ, hρ]
            by_cases h₁ : i.1 ≤ l.1 <;> by_cases h₂ : l.1 ≤ j.1
            · exact (hl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mpr ⟨h₁, h₂⟩⟩)).elim
            all_goals simp [h₁, h₂]
          rw [← ht]
          symm
          apply Finset.sum_bij (fun l _ => l.1)
          · intro l hl
            exact (Finset.mem_filter.mp hl).2
          · intro l _ m _ h
            exact Subtype.ext h
          · intro l hl
            exact ⟨⟨l, hlt l hl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩, rfl⟩
          · intro l hl
            have hl' := Finset.mem_Icc.mp (Finset.mem_filter.mp hl).2
            have h₁ : A i.1 l.1 := fun hh => h.2 (hh.trans (WithTop.coe_le_coe.mpr
              (show l.1.1 ≤ j.1.1 from hl'.2).1))
            have h₂ : A l.1 j.1 := fun hh => h.2 ((show i.1.1 ≤ l.1.1 from hl'.1).2.trans hh)
            rw [hcomp i l j _ _ hi, hρ, hρ, ite_eq_left ⟨hl'.1, h₁⟩, ite_eq_left ⟨hl'.2, h₂⟩]
        · rw [hρ, ite_eq_right h]
          symm
          by_contra hn
          exact h (hzero i j _ hn) }
  have hsurj : Function.Surjective ψ := by
    intro f
    let r : R := ⟨fun a b => if ha : (a.1.1 : WithTop P) < a.1.2 then
        if hb : (b.1.1 : WithTop P) < b.1.2 then c ⟨a, ha⟩ ⟨b, hb⟩ (matrix f ⟨a, ha⟩ ⟨b, hb⟩) else 0
        else 0, by
      intro a b h
      split_ifs with ha hb
      · exact not_ne_iff.mp (fun hn => h (hzero ⟨a, ha⟩ ⟨b, hb⟩ _ hn).1)
      · rfl
      · rfl⟩
    refine ⟨r, hext _ _ (fun i j => ?_)⟩
    change c i j (matrix (ρ r) i j) = _
    rw [hρ]
    by_cases h : i.1 ≤ j.1 ∧ A i.1 j.1
    · rw [ite_eq_left h]
      change (if ha : (i.1.1.1 : WithTop P) < i.1.1.2 then
        if hb : (j.1.1.1 : WithTop P) < j.1.1.2 then c ⟨i.1, ha⟩ ⟨j.1, hb⟩ (matrix f ⟨i.1, ha⟩ ⟨j.1, hb⟩)
          else 0 else 0) = _
      rw [dite_eq_left i.2, dite_eq_left j.2]
      rfl
    · rw [ite_eq_right h]
      exact not_ne_iff.mp (fun hn => h (hzero i j _ hn)) |>.symm
  have hker : TwoSidedIdeal.ker ψ = TwoSidedIdeal.span {diagIdem P k} := by
    ext f
    rw [TwoSidedIdeal.mem_ker, mem_diagIdeal_iff]
    constructor
    · intro hf a b hab
      by_cases h : a ≤ b
      · have ha : (a.1.1 : WithTop P) < a.1.2 := lt_of_le_of_ne a.2 (fun e => hab
          (e ▸ WithTop.coe_le_coe.mpr (show a.1 ≤ b.1 from h).1))
        have hb : (b.1.1 : WithTop P) < b.1.2 := lt_of_le_of_ne b.2 (fun e => hab
          (e.symm ▸ (show a.1 ≤ b.1 from h).2))
        let i : HookIdx P := ⟨a, ha⟩
        let j : HookIdx P := ⟨b, hb⟩
        have hc' := congrArg (fun u => c i j (matrix u i j)) hf
        change c i j (matrix (ρ f) i j) = _ at hc'
        rw [hρ, ite_eq_left ⟨h, hab⟩, hMzero, map_zero] at hc'
        exact hc'
      · exact IncidenceAlgebra.apply_eq_zero_of_not_le h f
    · intro hf
      apply hext
      intro i j
      change c i j (matrix (ρ f) i j) = _
      rw [hρ, hMzero, map_zero]
      split_ifs with h
      · exact hf _ _ h.2
      · rfl
  let J : TwoSidedIdeal R := TwoSidedIdeal.span {diagIdem P k}
  have he : J.ringCon = RingCon.ker ψ := (congrArg TwoSidedIdeal.ringCon hker).symm
  exact ⟨(RingCon.quotientKerEquivOfSurjective ψ hsurj).symm.trans
    (RingCon.congr (RingEquiv.refl R) (show RingCon.ker ψ = J.ringCon.comap (RingEquiv.refl R) by exact he.symm))⟩

/-- Lemma A.19, p. 24 ([ARS97, II.2], cf. [BOOS24, Lemma 5.8]). `Hom(L, −)` is fully faithful on
hook-decomposable modules: morphisms `T → T'` correspond to `End(L)`-linear maps
`Hom(L, T) → Hom(L, T')`. -/
theorem lemmaA_19 {T T' : PMod P k} {m m' : HookIdx P → ℕ} (hT : IsHookDecomp T m)
    (hT' : IsHookDecomp T' m') :
    Function.Bijective (fun f : T ⟶ T' =>
      (⟨(AddMonoidHom.mk' (fun x : hookSum P k ⟶ T => x ≫ f) (fun x y => Preadditive.add_comp _ _ _ _ _ _)),
        fun e x => Category.assoc e x f⟩ :
        {φ : (hookSum P k ⟶ T) →+ (hookSum P k ⟶ T') // ∀ (e : hookSum P k ⟶ hookSum P k) x,
          φ (e ≫ x) = e ≫ φ x})) := by
  classical
  obtain ⟨e⟩ := hT
  let F (i : HookIdx P) := hook k i.1.1.1 i.1.1.2
  let I := Σ i : HookIdx P, Fin (m i)
  let G (i : I) := F i.1
  change T ≅ ⨁ G at e
  let s (i : I) : G i ⟶ T := biproduct.ι G i ≫ e.inv
  let q (i : I) : T ⟶ G i := e.hom ≫ biproduct.π G i
  let t (i : I) : hookSum P k ⟶ T := biproduct.π F i.1 ≫ s i
  have ht (i : I) : biproduct.ι F i.1 ≫ t i = s i := by simp [t]
  have htotal : (∑ i : I, q i ≫ s i) = 𝟙 T := by
    calc
      _ = e.hom ≫ (∑ i : I, biproduct.π G i ≫ biproduct.ι G i) ≫ e.inv := by
        simp only [q, s, Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
      _ = _ := by rw [biproduct.total, Category.id_comp, Iso.hom_inv_id]
  constructor
  · intro f g h
    have hfg (i : I) : s i ≫ f = s i ≫ g := by
      have h' : t i ≫ f = t i ≫ g := congrArg (fun φ => φ.1 (t i)) h
      simpa only [Category.assoc, ← ht i] using congrArg (fun v => biproduct.ι F i.1 ≫ v) h'
    rw [← Category.id_comp f, ← Category.id_comp g, ← htotal]
    simp only [Preadditive.sum_comp, Category.assoc, hfg]
  · intro φ
    let f : T ⟶ T' := ∑ i : I, q i ≫ biproduct.ι F i.1 ≫ φ.1 (t i)
    refine ⟨f, Subtype.ext (AddMonoidHom.ext fun x => ?_)⟩
    change x ≫ f = φ.1 x
    have hx : (∑ i : I, (x ≫ q i ≫ biproduct.ι F i.1) ≫ t i) = x := by
      simp only [Category.assoc, ht, ← Preadditive.comp_sum, htotal, Category.comp_id]
    calc
      x ≫ f = ∑ i : I, (x ≫ q i ≫ biproduct.ι F i.1) ≫ φ.1 (t i) := by
        simp only [f, Preadditive.comp_sum, Category.assoc]
      _ = φ.1 (∑ i : I, (x ≫ q i ≫ biproduct.ι F i.1) ≫ t i) := by
        simp only [map_sum, φ.2]
      _ = φ.1 x := congrArg φ.1 hx

/-- Theorem A.2, p. 22. For `M ∈ vec P` and `a < b`, `dim (H↓ₙ K_M)(a, b) = ρⁿ_M(a, b)`. Results
used: Theorem A.1, Lemmas A.17, A.19, Proposition A.18. -/
theorem theoremA_2 (M : PMod P k) (hM : PFD M) (n : ℕ) (x : HookIdx P) :
    Module.finrank k (mobiusHomology (kernelModule M) n x.1) = relBetti M n x := by
  sorry

end P2604_07022
