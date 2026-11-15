import P2411_19319.Decomposition

/-!
# 2411.19319: transport along isomorphisms

Source: arXiv:2411.19319v2. The source identifies a rooted tree quiver with its inductive form
(Lemmas 2.10 and 2.12) without comment. These statements make that identification usable: they
transport `k_T`, reducedness and reduced rooted tree modules along isomorphisms, and reorder the
branches of an inductive rooted tree quiver over `Q`.
-/

open CategoryTheory Limits

noncomputable section

namespace P2411_19319

variable (k : Type) [Field k]

/-- Transport of a rooted tree quiver over `Q` along an isomorphism `e : Q ≅ Q'`. -/
def RTreeOver.transport {Q Q' : RTree} (e : Q ≅ Q') (T : RTreeOver Q) : RTreeOver Q' where
  T := T.T
  f := T.f.comp (RTree.Hom.toHom e.hom)
  root := by
    show (RTree.Hom.toHom e.hom).v (T.f.v T.T.root) = Q'.root
    rw [T.root, RTree.Hom.root e.hom]

/-- Isomorphic rooted tree quivers over `Q` have isomorphic linearizations. -/
theorem lin_of_iso {Q : RTree} {S T : RTreeOver Q} (e : S ≅ T) :
    Nonempty (lin k S.f ≅ lin k T.f) := by
  sorry

/-- Reducedness is invariant under isomorphism over `Q`. -/
theorem isReduced_of_iso {Q : RTree} {S T : RTreeOver Q} (e : S ≅ T) :
    S.IsReduced ↔ T.IsReduced := by
  sorry

/-- The pushforward along a composite is the composite of the pushforwards. -/
theorem pushforward_comp {T Q R : FinQuiver} (f : FinQuiver.Hom T Q) (g : FinQuiver.Hom Q R)
    (V : QRep k T) : Nonempty (pushforward (f.comp g) V ≅ pushforward g (pushforward f V)) := by
  sorry

/-- The pushforward along the identity is the identity. -/
theorem pushforward_id {Q : FinQuiver} (V : QRep k Q) :
    Nonempty (pushforward (FinQuiver.Hom.id Q) V ≅ V) := by
  sorry

/-- The pushforward preserves isomorphisms. -/
theorem pushforward_of_iso {T Q : FinQuiver} (f : FinQuiver.Hom T Q) {V W : QRep k T}
    (e : V ≅ W) : Nonempty (pushforward f V ≅ pushforward f W) := by
  sorry

/-- The pushforward preserves binary biproducts. -/
theorem pushforward_biprod {T Q : FinQuiver} (f : FinQuiver.Hom T Q) (V W : QRep k T) :
    Nonempty (pushforward f (V ⊞ W) ≅ pushforward f V ⊞ pushforward f W) := by
  sorry

/-- Linearization commutes with composition: `k_{g ∘ f} ≅ g_*(k_f)`. -/
theorem lin_comp {T Q R : FinQuiver} (f : FinQuiver.Hom T Q) (g : FinQuiver.Hom Q R) :
    Nonempty (lin k (f.comp g) ≅ pushforward g (lin k f)) := by
  sorry

/-- The pushforward along an isomorphism of rooted tree quivers is an equivalence. -/
theorem pushforward_equivalence {Q Q' : RTree} (e : Q ≅ Q') :
    ∃ E : QRep k Q.Q ≌ QRep k Q'.Q,
      ∀ V, Nonempty (E.functor.obj V ≅ pushforward (RTree.Hom.toHom e.hom) V) := by
  sorry

/-- `k_{T.transport e} ≅ e_*(k_T)`. -/
theorem transport_lin {Q Q' : RTree} (e : Q ≅ Q') (T : RTreeOver Q) :
    Nonempty (lin k (T.transport e).f ≅ pushforward (RTree.Hom.toHom e.hom) (lin k T.f)) := by
  sorry

/-- Transport back and forth gives an isomorphic rooted tree quiver over `Q'`. -/
theorem transport_symm {Q Q' : RTree} (e : Q ≅ Q') (T : RTreeOver Q') :
    Nonempty ((T.transport e.symm).transport e ≅ T) := by
  sorry

/-- Transport preserves reducedness. -/
theorem transport_isReduced {Q Q' : RTree} (e : Q ≅ Q') (T : RTreeOver Q) :
    (T.transport e).IsReduced ↔ T.IsReduced := by
  sorry

/-- The pushforward along an isomorphism preserves reduced rooted tree modules. -/
theorem transport_reducedModule {Q Q' : RTree} (e : Q ≅ Q') (N : QRep k Q.Q)
    (hN : IsReducedRootedTreeModule k Q N) :
    IsReducedRootedTreeModule k Q' (pushforward (RTree.Hom.toHom e.hom) N) := by
  sorry

/-- `k_T` is one-dimensional at the root of `Q`. -/
theorem lin_root_finrank {Q : RTree} (T : RTreeOver Q) :
    Module.finrank k ((lin k T.f).at Q.root) = 1 := by
  sorry

/-- The branches of an inductive rooted tree quiver over `Q` can be reordered: up to isomorphism,
`T = G(T•)` is `addBranch` of `T` without its branch `Tᵢʲ`, with `Tᵢʲ` put last. The map `e`
lists the remaining branches. -/
theorem node_remove_branch {n : ℕ} {cs : Fin n → Shape} (ℓ : Fin n → ℕ)
    (ts : (i : Fin n) → Fin (ℓ i) → OShape (cs i)) (i : Fin n) (j : Fin (ℓ i)) :
    ∃ (ℓ' : Fin n → ℕ) (ts' : (i : Fin n) → Fin (ℓ' i) → OShape (cs i))
      (e : ∀ i', Fin (ℓ' i') → Fin (ℓ i')),
      (∀ i', Function.Injective (e i')) ∧ (∀ i' b, ts' i' b = ts i' (e i' b)) ∧
      (∀ i' a, (∃ b, e i' b = a) ↔ (i' ≠ i ∨ a.val ≠ j.val)) ∧
      Nonempty ((OShape.node ℓ ts).realize ≅ (OShape.addBranch ℓ' ts' i (ts i j)).realize) := by
  sorry

end P2411_19319
