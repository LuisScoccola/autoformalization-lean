import P2411_19319.Decomposition
import P2411_19319.KrullSchmidt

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
  sorry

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
  · sorry

end P2411_19319
