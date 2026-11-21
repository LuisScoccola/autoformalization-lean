import P2505_13412.StringClassification.TrackAssemblyIndex
import P2505_13412.StringClassification.PairedCutComplements

noncomputable section

namespace P2505_13412.BoundQuiver.TrackAssemblyIndex

variable {Q : BoundQuiver} {k : Type} [Field k] {M : Q.Rep k} (I : TrackAssemblyIndex Q)

abbrev Bounds := ∀ v, I.SiteAt v → Submodule k (M.obj v)

structure PathPieces (lower upper : I.Bounds (M := M)) (c : I.Component)
    (h : ¬ (I.rootWord c).Periodic) where
  Piece : Type
  lift : Piece → OccurrenceLifts ((I.rootWord c).occurrences k) M
  injective : ∀ j v i, Function.Injective ((lift j).lift v i)
  independent : ∀ i : (I.rootWord c).positions,
    iSupIndep fun j => ((lift j).lift ((I.rootWord c).vertex i) ⟨i, rfl⟩).range
  complement : ∀ i : (I.rootWord c).positions,
    let v := (I.rootWord c).vertex i
    let p : I.SiteAt v := ⟨(I.pathPositions c h i).val, I.pathPositions_vertex c h i⟩
    ComponentAssembly.IsCutComplement (lower v p) (upper v p)
      (⨆ j, ((lift j).lift v ⟨i, rfl⟩).range)

structure CyclePieces (lower upper : I.Bounds (M := M)) (c : I.Component)
    (C : PrimitiveCycle (I.rootWord c) 0) where
  Piece : Type
  space : Piece → LaurentSpace k
  indecomposable : ∀ j, (space j).Indecomposable
  lift : ∀ j, OccurrenceLifts (C.word.occurrences (space j)) M
  injective : ∀ j v i, Function.Injective ((lift j).lift v i)
  independent : ∀ i : Fin C.word.length,
    iSupIndep fun j => ((lift j).lift (C.word.vertex i) ⟨i, rfl⟩).range
  complement : ∀ i : Fin C.word.length,
    let v := C.word.vertex i
    let p : I.SiteAt v := ⟨(I.cyclePositions c C i).val, I.cyclePositions_vertex c C i⟩
    ComponentAssembly.IsCutComplement (lower v p) (upper v p)
      (⨆ j, ((lift j).lift v ⟨i, rfl⟩).range)

private def componentRange {c : I.Component} {P : Type} (L : P → I.IndexedLift c M)
    (v : Q.Vertex) (p : {x : I.SiteAt v // I.component x.val = c}) (j : P) :
    Submodule k (M.obj v) :=
  let z := L j
  let e := occurrenceFiberEquivOfPositions I.vertex I.component z.lifted.atom
    z.positions z.vertex_positions v
  (z.lifted.lifts.lift v (e.symm p)).range

private structure ComplementedPieces (lower upper : I.Bounds (M := M)) (c : I.Component) where
  Piece : Type
  lift : Piece → I.IndexedLift c M
  localCuts : ∀ v (p : {x : I.SiteAt v // I.component x.val = c}),
    iSupIndep (I.componentRange lift v p) ∧
      ComponentAssembly.IsCutComplement (lower v p.val) (upper v p.val)
        (⨆ j, I.componentRange lift v p j)

private theorem localCuts_of_positions (lower upper : I.Bounds (M := M))
    {c : I.Component} {P J : Type} (L : P → I.IndexedLift c M)
    (vertex : J → Q.Vertex) (f : J ≃ I.Sites c) (hf : ∀ i, I.vertex (f i).val = vertex i)
    (g : ∀ j : P, J → (L j).lifted.atom.assemblyOccurrences.Position)
    (hg : ∀ j i, (L j).positions (g j i) = f i)
    (hgv : ∀ j i, (L j).lifted.atom.assemblyOccurrences.vertex (g j i) = vertex i)
    (H : ∀ i : J,
      let R := fun j => ((L j).lifted.lifts.lift (vertex i) ⟨g j i, hgv j i⟩).range
      let p : I.SiteAt (vertex i) := ⟨(f i).val, hf i⟩
      iSupIndep R ∧ ComponentAssembly.IsCutComplement (lower _ p) (upper _ p) (⨆ j, R j)) :
    ∀ v (p : {x : I.SiteAt v // I.component x.val = c}),
      iSupIndep (I.componentRange L v p) ∧
        ComponentAssembly.IsCutComplement (lower v p.val) (upper v p.val)
          (⨆ j, I.componentRange L v p j) := by
  intro v p
  obtain ⟨i, hi⟩ := f.surjective (⟨p.val.val, p.property⟩ : I.Sites c)
  have hv : vertex i = v := (hf i).symm.trans ((congrArg I.vertex (congrArg Subtype.val hi)).trans p.val.property)
  subst v
  have hp : p = ⟨⟨(f i).val, hf i⟩, (f i).property⟩ :=
    Subtype.ext (Subtype.ext (congrArg Subtype.val hi).symm)
  subst p
  have hr (j : P) : I.componentRange L (vertex i) ⟨⟨(f i).val, hf i⟩, (f i).property⟩ j =
      ((L j).lifted.lifts.lift (vertex i) ⟨g j i, hgv j i⟩).range := by
    let z := L j
    let e := occurrenceFiberEquivOfPositions I.vertex I.component z.lifted.atom
      z.positions z.vertex_positions (vertex i)
    let x : z.lifted.atom.assemblyOccurrences.Fiber (vertex i) := ⟨g j i, hgv j i⟩
    have he : e x = ⟨⟨(f i).val, hf i⟩, (f i).property⟩ := by
      apply Subtype.ext
      apply Subtype.ext
      change ((L j).positions (g j i)).val = (f i).val
      exact congrArg Subtype.val (hg j i)
    change (z.lifted.lifts.lift _ (e.symm _)).range = (z.lifted.lifts.lift _ x).range
    exact congrArg (fun y => (z.lifted.lifts.lift (vertex i) y).range)
      ((congrArg e.symm he.symm).trans (e.symm_apply_apply x))
  simpa only [funext hr, hr] using H i

private def PathPieces.toComplemented {lower upper : I.Bounds (M := M)} {c : I.Component}
    {h : ¬ (I.rootWord c).Periodic} (D : I.PathPieces lower upper c h) : I.ComplementedPieces lower upper c where
  Piece := D.Piece
  lift j := I.pathPiece c h (D.lift j) (D.injective j)
  localCuts := I.localCuts_of_positions lower upper _ (I.rootWord c).vertex
    (I.pathPositions c h) (I.pathPositions_vertex c h) (fun _ i => i) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun i => ⟨D.independent i, D.complement i⟩)

private def CyclePieces.toComplemented {lower upper : I.Bounds (M := M)} {c : I.Component}
    {C : PrimitiveCycle (I.rootWord c) 0} (D : I.CyclePieces lower upper c C) : I.ComplementedPieces lower upper c where
  Piece := D.Piece
  lift j := I.cyclePiece c C (D.space j) (D.indecomposable j) (D.lift j) (D.injective j)
  localCuts := I.localCuts_of_positions lower upper _ C.word.vertex
    (I.cyclePositions c C) (I.cyclePositions_vertex c C) (fun _ i => i) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun i => ⟨D.independent i, D.complement i⟩)

abbrev pairedLower (s : Letter Q → Bool)
    (hs : ∀ a b : Letter Q, a.Follows b → s a.reverse ≠ s b)
    (e : ∀ v, I.SiteAt v ≃ M.LiveCutPair s hs v false) : I.Bounds (M := M) :=
  fun v p => M.pairedLo s hs v false (e v p).val.1 (e v p).val.2

abbrev pairedUpper (s : Letter Q → Bool)
    (hs : ∀ a b : Letter Q, a.Follows b → s a.reverse ≠ s b)
    (e : ∀ v, I.SiteAt v ≃ M.LiveCutPair s hs v false) : I.Bounds (M := M) :=
  fun v p => M.pairedHi s hs v false (e v p).val.1 (e v p).val.2

theorem classifies_of_shape_lifts (s : Letter Q → Bool)
    (hs : ∀ a b : Letter Q, a.Follows b → s a.reverse ≠ s b) (hM : M.PFD)
    (e : ∀ v, I.SiteAt v ≃ M.LiveCutPair s hs v false)
    (path : ∀ c h, Nonempty (I.PathPieces (I.pairedLower s hs e) (I.pairedUpper s hs e) c h))
    (cycle : ∀ c C, Nonempty (I.CyclePieces (I.pairedLower s hs e) (I.pairedUpper s hs e) c C)) :
    Classification M := by
  let D (c : I.Component) : I.ComplementedPieces (I.pairedLower s hs e) (I.pairedUpper s hs e) c :=
    match I.shape c with
    | .path h => (Classical.choice (path c h)).toComplemented I
    | .cycle C => (Classical.choice (cycle c C)).toComplemented I
  let A := I.toAssembly (fun c => (D c).Piece) (fun c => (D c).lift)
  exact A.classifies_of_paired_complements s hs hM e
    (fun v p => ((D (I.component p.val)).localCuts v ⟨p, rfl⟩).1)
    (fun v p => ((D (I.component p.val)).localCuts v ⟨p, rfl⟩).2)

end P2505_13412.BoundQuiver.TrackAssemblyIndex
