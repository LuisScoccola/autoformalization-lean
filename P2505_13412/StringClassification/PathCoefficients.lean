import P2505_13412.StringClassification.PointwiseAssembly

open scoped Classical

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace P2505_13412.BoundQuiver

variable {Q : BoundQuiver} {k : Type} [Field k] {M : Q.Rep k}
  {W : PathWord Q} {U : Type*} [AddCommGroup U] [Module k U]

structure PathCoefficients (W : PathWord Q) (M : Q.Rep k) (U : Type*)
    [AddCommGroup U] [Module k U] where
  lift : ∀ v, (W.occurrences k).Fiber v → U →ₗ[k] M.obj v
  forward : ∀ (a : Q.Arrow) (i : (W.occurrences k).Fiber (Q.source a))
    (j : (W.occurrences k).Fiber (Q.target a)) (hi : i.val.val + 1 ∈ W.positions),
    W.letter i.val hi = ⟨a, true⟩ → j.val.val = i.val.val + 1 → ∀ x,
      (M.map a).hom (lift _ i x) = lift _ j x
  backward : ∀ (a : Q.Arrow) (i : (W.occurrences k).Fiber (Q.source a))
    (j : (W.occurrences k).Fiber (Q.target a)) (hj : j.val.val + 1 ∈ W.positions),
    W.letter j.val hj = ⟨a, false⟩ → i.val.val = j.val.val + 1 → ∀ x,
      (M.map a).hom (lift _ i x) = lift _ j x
  miss : ∀ (a : Q.Arrow) (i : (W.occurrences k).Fiber (Q.source a)),
    (¬ ∃ j : (W.occurrences k).Fiber (Q.target a), (W.occurrences k).directed a i.val j.val) → ∀ x,
      (M.map a).hom (lift _ i x) = 0

namespace PathCoefficients

variable (L : PathCoefficients W M U)

def specialize (u : U) : OccurrenceLifts (W.occurrences k) M :=
  OccurrenceLifts.ofPathEdges W
    (fun v i => (L.lift v i).comp (LinearMap.toSpanSingleton k U u))
    (fun a i j hi h e x => L.forward a i j hi h e (x • u))
    (fun a i j hj h e x => L.backward a i j hj h e (x • u))
    (fun a i h x => L.miss a i h (x • u))

@[simp] theorem specialize_lift_apply (u : U) (v : Q.Vertex)
    (i : (W.occurrences k).Fiber v) (x : k) :
    (L.specialize u).lift v i x = x • L.lift v i u :=
  (L.lift v i).map_smul x u

variable {B : Type*}

def atom (_b : Module.Basis B k U) (hW : ¬ W.Periodic) (_j : B) : AtomicRep Q k :=
  .string W hW

def basisLifts (b : Module.Basis B k U) (hW : ¬ W.Periodic) (j : B) :
    OccurrenceLifts (atom b hW j).assemblyOccurrences M :=
  L.specialize (b j)

def basisMap (b : Module.Basis B k U) (hW : ¬ W.Periodic) (j : B) :
    Map (atom b hW j).rep M :=
  (L.basisLifts b hW j).fromAtom (atom b hW j)

@[simp] theorem basisMap_app_single (b : Module.Basis B k U) (hW : ¬ W.Periodic) (j : B)
    (v : Q.Vertex) (i : (W.occurrences k).Fiber v) (x : k) :
    ((L.basisMap b hW j).app v).hom (Finsupp.single i x) = x • L.lift v i (b j) := by
  change ((OccurrenceLifts.fromPath W (L.specialize (b j))).app v).hom (Finsupp.single i x) = _
  rw [OccurrenceLifts.fromPath_app_single, specialize_lift_apply]

structure Site (v : Q.Vertex) (i : (W.occurrences k).Fiber v) where
  upper : Submodule k (M.obj v)
  lower : Submodule k upper
  quotient : U ≃ₗ[k] (upper ⧸ lower)
  lift : U →ₗ[k] upper
  ambient : upper.subtype.comp lift = L.lift v i
  transport : lower.mkQ.comp lift = quotient.toLinearMap

namespace Site

variable {L} {v : Q.Vertex} {i : (W.occurrences k).Fiber v} (S : L.Site v i)

private theorem transport_apply (x : U) :
    S.lower.mkQ (S.lift x) = S.quotient x := LinearMap.congr_fun S.transport x

include S in
theorem ambient_injective : Function.Injective (L.lift v i) := by
  rw [← S.ambient]
  refine S.upper.injective_subtype.comp ?_
  intro x y h
  exact S.quotient.injective (by rw [← S.transport_apply, ← S.transport_apply, h])

theorem range_isCompl_lower : IsCompl S.lift.range S.lower := by
  refine ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr ?_⟩
  · rintro _ ⟨x, rfl⟩ hx
    have h : S.lower.mkQ (S.lift x) = 0 :=
      LinearMap.mem_ker.mp (by rwa [Submodule.ker_mkQ])
    rw [S.transport_apply, ← map_zero S.quotient] at h
    rw [S.quotient.injective h, map_zero]
  · refine top_unique fun x _ => Submodule.mem_sup.mpr ?_
    let u := S.quotient.symm (S.lower.mkQ x)
    refine ⟨S.lift u, ⟨u, rfl⟩, x - S.lift u, ?_, by abel⟩
    have hk : S.lower.mkQ (x - S.lift u) = 0 := by
      rw [map_sub, S.transport_apply, S.quotient.apply_symm_apply, sub_self]
    simpa only [Submodule.ker_mkQ] using (LinearMap.mem_ker.mpr hk)

include S in
theorem basisLifts_injective (b : Module.Basis B k U) (hW : ¬ W.Periodic) (j : B) :
    Function.Injective ((L.basisLifts b hW j).lift v i) := by
  change Function.Injective (fun (x : k) => L.lift v i (x • b j))
  exact S.ambient_injective.comp (smul_left_injective k (b.ne_zero j))

include S in
theorem basisLifts_finrank_range (b : Module.Basis B k U) (hW : ¬ W.Periodic) (j : B) :
    Module.finrank k ((L.basisLifts b hW j).lift v i).range = 1 :=
  (LinearEquiv.ofInjective _ (S.basisLifts_injective b hW j)).finrank_eq.symm.trans
    (Module.finrank_self k)

include S in
theorem basisLifts_indep (b : Module.Basis B k U) (hW : ¬ W.Periodic) :
    iSupIndep fun j => ((L.basisLifts b hW j).lift v i).range := by
  have hr (j : B) : ((L.basisLifts b hW j).lift v i).range =
      Submodule.span k {L.lift v i (b j)} := by
    change ((L.lift v i).comp (LinearMap.toSpanSingleton k U (b j))).range = _
    rw [LinearMap.comp_toSpanSingleton, LinearMap.range_toSpanSingleton]
  simpa only [hr, Function.comp_apply] using
    (b.linearIndependent.map' (L.lift v i) (LinearMap.ker_eq_bot.mpr S.ambient_injective)).iSupIndep_span_singleton

end Site

theorem basisLifts_iSup_range (b : Module.Basis B k U) (hW : ¬ W.Periodic)
    (v : Q.Vertex) (i : (W.occurrences k).Fiber v) :
    (⨆ j, ((L.basisLifts b hW j).lift v i).range) = (L.lift v i).range := by
  change (⨆ j : B, ((L.lift v i).comp (LinearMap.toSpanSingleton k U (b j))).range) = _
  simp_rw [LinearMap.comp_toSpanSingleton, LinearMap.range_toSpanSingleton]
  rw [Submodule.iSup_span, Set.iUnion_singleton_eq_range]
  change Submodule.span k (Set.range ((L.lift v i) ∘ b)) = _
  rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top]

end PathCoefficients

end P2505_13412.BoundQuiver
