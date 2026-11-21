import P2505_13412.StringClassification.PointwiseAssembly

open scoped Classical

noncomputable section

namespace P2505_13412.BoundQuiver

variable {Q : BoundQuiver} {k : Type} [Field k] {M : Q.Rep k}

structure LiftedAtom (M : Q.Rep k) where
  atom : AtomicRep Q k
  lifts : OccurrenceLifts atom.assemblyOccurrences M
  injective : ∀ v i, Function.Injective (lifts.lift v i)

def occurrenceFiberEquivOfPositions {S C : Type} (vertex : S → Q.Vertex) (component : S → C)
    {c : C} (atom : AtomicRep Q k)
    (e : atom.assemblyOccurrences.Position ≃ {s : S // component s = c})
    (he : ∀ i, vertex (e i).val = atom.assemblyOccurrences.vertex i) (v : Q.Vertex) :
    atom.assemblyOccurrences.Fiber v ≃
      {s : {s : S // vertex s = v} // component s.val = c} :=
  (e.subtypeEquiv (q := fun s => vertex s.val = v) fun i => by rw [he]).trans
    { toFun := fun s => ⟨⟨s.val.val, s.property⟩, s.val.property⟩
      invFun := fun s => ⟨⟨s.val.val, s.property⟩, s.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

structure ComponentAssembly (M : Q.Rep k) (Site : Q.Vertex → Type) where
  Component : Type
  component : ∀ v, Site v → Component
  Piece : Component → Type
  lifted : ∀ c, Piece c → LiftedAtom M
  occurrence : ∀ c (j : Piece c) v, (lifted c j).atom.assemblyOccurrences.Fiber v ≃
    {s : Site v // component v s = c}

namespace ComponentAssembly

variable {Site : Q.Vertex → Type} (A : ComponentAssembly M Site)

private def occurrenceIndex (v : Q.Vertex) :
    (Σ s : Site v, A.Piece (A.component v s)) ≃
      Σ j : Sigma A.Piece, (A.lifted j.1 j.2).atom.assemblyOccurrences.Fiber v :=
  let e : (Σ s : Site v, A.Piece (A.component v s)) ≃
      Σ c : A.Component, Σ _ : A.Piece c, {s : Site v // A.component v s = c} :=
    { toFun := fun ⟨s, j⟩ => ⟨A.component v s, j, ⟨s, rfl⟩⟩
      invFun := fun ⟨_, j, s⟩ => ⟨s.val, s.property.symm ▸ j⟩
      left_inv := by rintro ⟨s, j⟩; rfl
      right_inv := by
        rintro ⟨c, j, s, hs⟩
        subst c
        rfl }
  e.trans ((Equiv.sigmaCongrRight fun c => Equiv.sigmaCongrRight fun j =>
    (A.occurrence c j v).symm).trans (Equiv.sigmaAssoc _).symm)

def localMap (v : Q.Vertex) (s : Site v) (j : A.Piece (A.component v s)) :
    (A.lifted (A.component v s) j).atom.assemblyOccurrences.space →ₗ[k] M.obj v :=
  (A.lifted (A.component v s) j).lifts.lift v
    ((A.occurrence (A.component v s) j v).symm ⟨s, rfl⟩)

theorem localMap_eq_lift (v : Q.Vertex) (s : Site v) (j : A.Piece (A.component v s))
    (i : (A.lifted (A.component v s) j).atom.assemblyOccurrences.Fiber v)
    (hi : (A.occurrence (A.component v s) j v i).val = s) :
    A.localMap v s j = (A.lifted (A.component v s) j).lifts.lift v i := by
  have he : A.occurrence (A.component v s) j v i = ⟨s, rfl⟩ := Subtype.ext hi
  rw [localMap, ← he, Equiv.symm_apply_apply]

theorem localMap_injective (v : Q.Vertex) (s : Site v) (j : A.Piece (A.component v s)) :
    Function.Injective (A.localMap v s j) :=
  (A.lifted (A.component v s) j).injective _ _

def localSpan (v : Q.Vertex) (s : Site v) : Submodule k (M.obj v) :=
  ⨆ j, (A.localMap v s j).range

theorem classifies (hlocal : ∀ v s, iSupIndep fun j => (A.localMap v s j).range)
    (hind : ∀ v, iSupIndep (A.localSpan v))
    (hspan : ∀ v, (⨆ s, A.localSpan v s) = ⊤) :
    ∃ (I : Type) (D : I → AtomicRep Q k), Nonempty (Iso M (sum fun i => (D i).rep)) := by
  let D (j : Sigma A.Piece) := (A.lifted j.1 j.2).atom
  let L (j : Sigma A.Piece) := (A.lifted j.1 j.2).lifts
  have h (v : Q.Vertex) := iSupIndep_spans_of_equiv_sigma_refinement (A.localSpan v)
    (fun s : Σ j, (D j).assemblyOccurrences.Fiber v => ((L s.1).lift v s.2).range)
    (A.occurrenceIndex v) (hind v) (hspan v) (hlocal v) (fun _ => rfl)
  exact (AtomicAssembly.ofOccurrenceLifts D L (fun v j => (A.lifted j.1 j.2).injective v)
    (fun v => (h v).1) (fun v => (h v).2)).classifies

abbrev IsCutComplement {V : Type} [AddCommGroup V] [Module k V] (lo hi C : Submodule k V) : Prop :=
  C ≤ hi ∧ Disjoint C lo ∧ hi ≤ C ⊔ lo

theorem classifies_of_complements
    (lower upper : ∀ v, Site v → Submodule k (M.obj v))
    (hlocal : ∀ v s, iSupIndep fun j => (A.localMap v s j).range)
    (hcomplement : ∀ v s, IsCutComplement (lower v s) (upper v s) (A.localSpan v s))
    (hcover : ∀ v (C : Site v → Submodule k (M.obj v)),
      (∀ s, IsCutComplement (lower v s) (upper v s) (C s)) →
        iSupIndep C ∧ (⨆ s, C s) = ⊤) : Classification M := by
  exact A.classifies hlocal (fun v => (hcover v _ (hcomplement v)).1)
    (fun v => (hcover v _ (hcomplement v)).2)

end ComponentAssembly

end P2505_13412.BoundQuiver
