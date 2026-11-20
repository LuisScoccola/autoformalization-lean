import P2506_01828.LadderCertificate.WidthNine.FastUpper
import P2506_01828.LadderCertificate.WidthNine.EmptyTarget

open P2506_01828.LadderCertificate.WidthFour (radical_spread_end_iff_zero)


open CategoryTheory CategoryTheory.Limits P2506_01828 P2208_00300 P2410_22242

noncomputable section

namespace P2506_01828.LadderCertificate.WidthNine

open private asSpread_eq_of_support_eq spreadDecomposable_family targetBiproductIso from P2506_01828.LadderCertificate.WidthNine.FastUpper
open private radical_zero from P2506_01828.Projectivization

variable {n : ℕ} [NeZero n] {k : Type} [Field k]

local instance : HasFiniteBiproducts (PMod (Grade n) k) := HasFiniteBiproducts.of_hasFiniteProducts

theorem FastSeries.ambientSimpleResolution_empty (r : FastSeries n) (hr : r.target.Valid)
    (hn : r.steps = []) (h : ∀ U : Shape n, U.Valid → ∀ p ∈ r.windows U, denseExact k p.1 p.2) :
    AmbientSimpleResolution (k := k) (r.target.asSpread hr) 1 := by
  let Z := ⨁ familyModule (k := k) (#[] : Array (Shape n))
  have hz : SpreadDecomposable Z := spreadDecomposable_family #[] (by simp)
  have hu {W : PMod (Grade n) k} (a b : W ⟶ Z) : a = b := by
    apply biproduct.hom_ext
    intro i
    exact Fin.elim0 i
  refine ⟨⟨Z, 0, 0, by decide, HomTail.last _ hz (fun _ a b _ => hu a b), ?_⟩⟩
  intro S g
  obtain ⟨⟨U, hU⟩, _, e⟩ := support_exhaustive S.toConvexSupport S.connected.1 S.connected.2
  revert g
  rw [← asSpread_eq_of_support_eq hU e]
  intro g
  refine ⟨fun hg => ⟨0, ?_⟩, ?_⟩
  · let q := targetBiproductIso (k := k) r hr
    have eg : g ≫ q.inv = 0 := r.empty_hom_image U hn (h U hU) _ (by
      by_cases he : U = r.target
      · subst U
        exact Or.inr (by
          have e0 : g = 0 := (radical_spread_end_iff_zero _ g).mp hg
          rw [e0]
          exact zero_comp)
      · exact Or.inl he)
    have eg' : g = 0 := (cancel_mono q.inv).mp (by simpa only [zero_comp] using eg)
    simp [eg']
  · rintro ⟨a, ha⟩
    rw [← ha, comp_zero]
    exact radical_zero _ _

theorem FastSeries.ambientSimpleResolution_of_windows (r : FastSeries n) (hr : r.target.Valid)
    (hv : ∀ s ∈ r.steps, ∀ u ∈ s.summands, u.Valid)
    (h : ∀ U : Shape n, U.Valid → ∀ p ∈ r.windows U, denseExact k p.1 p.2) (m : ℕ)
    (hm : r.steps.length ≤ m) (hm' : 1 ≤ m) :
    AmbientSimpleResolution (k := k) (r.target.asSpread hr) m := by
  by_cases hn : r.steps = []
  · obtain ⟨Z, f, j, hj, t, h'⟩ := (r.ambientSimpleResolution_empty hr hn h).exists_head
    exact ⟨⟨Z, f, j, hj.trans hm', t, h'⟩⟩
  · exact r.ambientSimpleResolution_of_length_le hr hn hv (fun U hU => r.homExact U (h U hU)) m hm

theorem spreadGlobalDim_le_of_fastWindows (d : ℕ)
    (h : ∀ T : Shape n, T.Valid → ∃ r : FastSeries n,
      r.target = T ∧ r.steps.length ≤ d + 2 ∧
      (∀ s ∈ r.steps, ∀ t ∈ s.summands, t.Valid) ∧
      (∀ U : Shape n, U.Valid → ∀ p ∈ r.windows U, denseExact k p.1 p.2)) :
    spreadGlobalDim (Grade n) k ≤ d := by
  apply spreadGlobalDim_le_of_ambient
  intro S
  obtain ⟨⟨T, hT⟩, _, e⟩ := support_exhaustive S.toConvexSupport S.connected.1 S.connected.2
  obtain ⟨r, hr, hm, hv, hw⟩ := h T hT
  have rT : r.target.Valid := hr.symm ▸ hT
  have er : r.target.support = S.toConvexSupport := by rw [hr]; exact e
  rw [← asSpread_eq_of_support_eq rT er]
  exact r.ambientSimpleResolution_of_windows rT hv hw _ hm (by omega)

end P2506_01828.LadderCertificate.WidthNine
