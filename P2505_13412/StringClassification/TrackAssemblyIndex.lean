import P2505_13412.StringClassification.TrackComponents
import P2505_13412.StringClassification.PeriodicWord
import P2505_13412.StringClassification.ComponentAssembly

noncomputable section

namespace P2505_13412.BoundQuiver

open P7Track

structure TrackAssemblyIndex (Q : BoundQuiver) where
  State : Type
  Site : Type
  track : Track State
  site : State → Site
  site_eq : ∀ {a b}, site a = site b ↔ a = b ∨ a = track.flip b
  orient : Site → State
  site_orient : ∀ x, site (orient x) = x
  vertex : Site → Q.Vertex
  word : State → PathWord Q
  valid_iff : ∀ p i, i ∈ (word p).positions ↔ track.valid p i
  vertex_at : ∀ p (i : (word p).positions),
    vertex (site (track.at p i.val)) = (word p).vertex i
  translationPeriod_iff_return : ∀ p, (∀ i, track.valid p i) → ∀ t,
    (word p).TranslationPeriod t ↔ track.at p t = p

namespace TrackAssemblyIndex

variable {Q : BoundQuiver} (I : TrackAssemblyIndex Q)

abbrev Component : Type := Quotient I.track.componentSetoid

def component (x : I.Site) : I.Component := Quotient.mk _ (I.orient x)

def root (c : I.Component) : I.State := c.out

abbrev SiteAt (v : Q.Vertex) : Type := {x : I.Site // I.vertex x = v}

abbrev Sites (c : I.Component) : Type := {x : I.Site // I.component x = c}

abbrev rootWord (c : I.Component) : PathWord Q := I.word (I.root c)

inductive Shape (c : I.Component) where
  | path (aperiodic : ¬ (I.rootWord c).Periodic)
  | cycle (primitive : PrimitiveCycle (I.rootWord c) 0)

def shape (c : I.Component) : I.Shape c := by
  by_cases h : (I.rootWord c).Periodic
  · exact .cycle ((I.rootWord c).primitiveCycle h 0)
  · exact .path h

theorem mk_root (c : I.Component) : Quotient.mk I.track.componentSetoid (I.root c) = c :=
  Quotient.out_eq c

theorem component_eq_iff (c : I.Component) (x : I.Site) :
    I.component x = c ↔ I.track.componentSetoid.r (I.root c) (I.orient x) := by
  calc
    I.component x = c ↔ I.component x = Quotient.mk _ (I.root c) := by rw [I.mk_root c]
    _ ↔ I.track.componentSetoid.r (I.root c) (I.orient x) := eq_comm.trans Quotient.eq

theorem component_site_at (c : I.Component) (i : ℤ) :
    I.component (I.site (I.track.at (I.root c) i)) = c := by
  apply (I.component_eq_iff c _).mpr
  have h := I.track.componentSetoid_at (I.root c) i
  have he := I.site_eq.mp (I.site_orient (I.site (I.track.at (I.root c) i)))
  rcases he with he | he <;> rw [he]
  · exact h
  · exact I.track.componentSetoid.iseqv.trans h (I.track.componentSetoid_flip _)

private theorem no_repeat_of_aperiodic (c : I.Component) (h : ¬ (I.rootWord c).Periodic)
    {i j : ℤ} (hi : I.track.valid (I.root c) i) (hj : I.track.valid (I.root c) j) (hij : i < j) :
    I.track.at (I.root c) i ≠ I.track.at (I.root c) j := by
  intro he
  have hv := I.track.valid_all_of_repeat (I.root c) hi hj hij he
  have hret := (I.track.at_period_of_eq (I.root c) he).eq.trans (I.track.at_zero (I.root c))
  exact h ((I.rootWord c).periodic_iff_exists_translationPeriod.mpr
    ⟨j - i, by omega, (I.translationPeriod_iff_return (I.root c) hv _).mpr hret⟩)

def pathPositions (c : I.Component) (h : ¬ (I.rootWord c).Periodic) :
    (I.rootWord c).positions ≃ I.Sites c := by
  let f (i : (I.rootWord c).positions) : I.Sites c :=
    ⟨I.site (I.track.at (I.root c) i.val), I.component_site_at c i.val⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro i j e
    let a : {i : ℤ // I.track.valid (I.root c) i} := ⟨i.val, (I.valid_iff _ _).mp i.property⟩
    let b : {i : ℤ // I.track.valid (I.root c) i} := ⟨j.val, (I.valid_iff _ _).mp j.property⟩
    have hab : a = b := I.track.project_injective_of_no_repeat I.site I.site_eq (I.root c)
      (fun _ _ hi hj hij => I.no_repeat_of_aperiodic c h hi hj hij) (congrArg Subtype.val e)
    exact Subtype.ext (congrArg (fun x : {i : ℤ // I.track.valid (I.root c) i} => x.val) hab)
  · intro x
    obtain ⟨i, hi, he⟩ := (I.track.componentSetoid_iff_exists_project I.site I.site_eq
      (I.root c) (I.orient x.val)).mp ((I.component_eq_iff c x.val).mp x.property)
    refine ⟨⟨i, (I.valid_iff _ _).mpr hi⟩, Subtype.ext ?_⟩
    exact he.trans (I.site_orient x.val)

@[simp] theorem pathPositions_site (c : I.Component) (h : ¬ (I.rootWord c).Periodic)
    (i : (I.rootWord c).positions) :
    (I.pathPositions c h i).val = I.site (I.track.at (I.root c) i.val) := rfl

theorem pathPositions_vertex (c : I.Component) (h : ¬ (I.rootWord c).Periodic)
    (i : (I.rootWord c).positions) :
    I.vertex (I.pathPositions c h i).val = (I.rootWord c).vertex i := I.vertex_at _ i

theorem cycle_valid (c : I.Component) (C : PrimitiveCycle (I.rootWord c) 0) (i : ℤ) :
    I.track.valid (I.root c) i := (I.valid_iff _ _).mp (C.mem i)

theorem cycle_return_iff (c : I.Component) (C : PrimitiveCycle (I.rootWord c) 0) (t : ℤ) :
    I.track.at (I.root c) t = I.root c ↔ (C.word.length : ℤ) ∣ t :=
  (I.translationPeriod_iff_return _ (I.cycle_valid c C) t).symm.trans (C.translationPeriod_iff_dvd t)

theorem cycle_track_period (c : I.Component) (C : PrimitiveCycle (I.rootWord c) 0) :
    Function.Periodic (I.track.at (I.root c)) (C.word.length : ℤ) := by
  have hr := (I.cycle_return_iff c C _).mpr (dvd_refl _)
  simpa only [sub_zero] using I.track.at_period_of_eq (I.root c)
    ((I.track.at_zero (I.root c)).trans hr.symm)

private theorem cycle_index_fin (c : I.Component) (C : PrimitiveCycle (I.rootWord c) 0)
    (i : Fin C.word.length) : C.index (i.val : ℤ) = i := by
  apply Fin.ext
  have he := C.index_val (i.val : ℤ)
  rw [sub_zero, Int.emod_eq_of_lt (by omega) (by exact_mod_cast i.isLt)] at he
  exact_mod_cast he

def cyclePositions (c : I.Component) (C : PrimitiveCycle (I.rootWord c) 0) :
    Fin C.word.length ≃ I.Sites c := by
  let f (i : Fin C.word.length) : I.Sites c :=
    ⟨I.site (I.track.at (I.root c) (i.val : ℤ)), I.component_site_at c _⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro i j e
    have he := (I.track.project_eq_iff_at_eq I.site I.site_eq (I.root c)
      (I.cycle_valid c C (i.val : ℤ)) (I.cycle_valid c C (j.val : ℤ))).mp (congrArg Subtype.val e)
    have hr := (I.track.at_period_of_eq (I.root c) he).eq.trans (I.track.at_zero (I.root c))
    have hd := (I.cycle_return_iff c C _).mp hr
    have hindex := (C.index_eq_iff (j.val : ℤ) (i.val : ℤ)).mpr hd
    simpa only [I.cycle_index_fin c C] using hindex.symm
  · intro x
    obtain ⟨i, he⟩ := (I.track.componentSetoid_iff_exists_project_fin I.site I.site_eq
      (I.root c) (I.orient x.val) C.word.length C.word.positive (I.cycle_track_period c C)
      (I.cycle_valid c C)).mp ((I.component_eq_iff c x.val).mp x.property)
    exact ⟨i, Subtype.ext (he.trans (I.site_orient x.val))⟩

@[simp] theorem cyclePositions_site (c : I.Component) (C : PrimitiveCycle (I.rootWord c) 0)
    (i : Fin C.word.length) :
    (I.cyclePositions c C i).val = I.site (I.track.at (I.root c) (i.val : ℤ)) := rfl

theorem cyclePositions_index_site (c : I.Component) (C : PrimitiveCycle (I.rootWord c) 0)
    (i : ℤ) : (I.cyclePositions c C (C.index i)).val = I.site (I.track.at (I.root c) i) := by
  have h := I.track.at_mod_of_period (I.cycle_track_period c C) 0 i
  simp only [zero_add, sub_zero] at h
  rw [cyclePositions_site, C.index_val, sub_zero, ← h]

theorem cyclePositions_vertex (c : I.Component) (C : PrimitiveCycle (I.rootWord c) 0)
    (i : Fin C.word.length) : I.vertex (I.cyclePositions c C i).val = C.word.vertex i := by
  rw [cyclePositions_site]
  have h := (I.vertex_at (I.root c) (C.position (i.val : ℤ))).trans (C.vertex_position (i.val : ℤ))
  simpa only [I.cycle_index_fin c C, PrimitiveCycle.position] using h

variable {k : Type} [Field k] {M : Q.Rep k}

structure IndexedLift (c : I.Component) (M : Q.Rep k) where
  lifted : LiftedAtom M
  positions : lifted.atom.assemblyOccurrences.Position ≃ I.Sites c
  vertex_positions : ∀ i, I.vertex (positions i).val = lifted.atom.assemblyOccurrences.vertex i

def pathPiece (c : I.Component) (h : ¬ (I.rootWord c).Periodic)
    (L : OccurrenceLifts ((I.rootWord c).occurrences k) M)
    (hL : ∀ v i, Function.Injective (L.lift v i)) : I.IndexedLift c M where
  lifted := ⟨.string (I.rootWord c) h, L, hL⟩
  positions := I.pathPositions c h
  vertex_positions := I.pathPositions_vertex c h

def cyclePiece (c : I.Component) (C : PrimitiveCycle (I.rootWord c) 0)
    (A : LaurentSpace k) (hA : A.Indecomposable) (L : OccurrenceLifts (C.word.occurrences A) M)
    (hL : ∀ v i, Function.Injective (L.lift v i)) : I.IndexedLift c M where
  lifted := ⟨.band C.word C.primitive A hA, L, hL⟩
  positions := I.cyclePositions c C
  vertex_positions := I.cyclePositions_vertex c C

def toAssembly (P : I.Component → Type) (L : ∀ c, P c → I.IndexedLift c M) :
    ComponentAssembly M I.SiteAt where
  Component := I.Component
  component := fun _ x => I.component x.val
  Piece := P
  lifted := fun c j => (L c j).lifted
  occurrence := fun c j v => occurrenceFiberEquivOfPositions I.vertex I.component (L c j).lifted.atom
    (L c j).positions (L c j).vertex_positions v

@[simp] theorem toAssembly_occurrence_site (P : I.Component → Type)
    (L : ∀ c, P c → I.IndexedLift c M) (c : I.Component) (j : P c) (v : Q.Vertex)
    (i : (L c j).lifted.atom.assemblyOccurrences.Fiber v) :
    ((I.toAssembly P L).occurrence c j v i).val.val = ((L c j).positions i.val).val := rfl

end TrackAssemblyIndex

end P2505_13412.BoundQuiver
