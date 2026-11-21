import P2505_13412.StringClassification.PeriodicWord
import P2505_13412.StringClassification.CycleCoefficients

open CategoryTheory
open scoped Classical

noncomputable section

namespace P2505_13412.BoundQuiver

variable {Q : BoundQuiver} {k : Type} [Field k] {W : PathWord Q}

namespace PrimitiveCycle

variable (C : PrimitiveCycle W 0)

theorem index_periodIndex (i : Fin (C.word.length + 1)) :
    C.index (i.val : ℤ) = C.word.periodIndex i := by
  apply Fin.ext
  apply Int.ofNat_inj.mp
  rw [C.index_val, sub_zero]
  exact Int.ofNat_mod_ofNat i.val C.word.length

theorem index_at_rep (i : Fin C.word.length) : C.index (i.val : ℤ) = i := by
  simpa only [zero_add] using C.index_root_add i

theorem no_path_hit_of_no_cycle_hit (a : Q.Arrow) (i : Fin C.word.length)
    (h : ¬ ∃ j : Fin C.word.length, C.word.vertex j = Q.target a ∧
      ((C.word.letter i = ⟨a, true⟩ ∧ j = C.word.next i) ∨
        (C.word.letter j = ⟨a, false⟩ ∧ i = C.word.next j))) :
    ¬ ∃ j : (W.occurrences k).Fiber (Q.target a),
      (W.occurrences k).directed a (C.position (i.val : ℤ)) j.val := by
  rintro ⟨j, hj⟩
  have hdir (A : LaurentSpace k) :
      (C.word.occurrences A).directed a i (C.index j.val.val) := by
    have e : C.position j.val.val = j.val := Subtype.ext rfl
    rw [← e] at hj
    simpa only [C.index_at_rep] using C.directed_index A a (i.val : ℤ) j.val.val hj
  let A : LaurentSpace k := ⟨ModuleCat.of k k, inferInstance, LinearEquiv.refl k k⟩
  have ht : C.word.vertex (C.index j.val.val) = Q.target a :=
    (C.vertex_position j.val.val).symm.trans j.property
  exact h ⟨C.index j.val.val, ht, hdir A⟩

abbrev periodVertex (i : Fin (C.word.length + 1)) : Q.Vertex :=
  W.vertex (C.position (i.val : ℤ))

theorem periodVertex_eq (i : Fin (C.word.length + 1)) :
    C.periodVertex i = C.word.vertex (C.word.periodIndex i) := by
  simpa only [C.index_periodIndex] using C.vertex_position (i.val : ℤ)

variable (M : Q.Rep k)
  (H : ∀ i : Fin (C.word.length + 1), Submodule k (M.obj (C.periodVertex i)))

theorem cast_comp {u v w : Q.Vertex} (h : u = v) (g : v = w) (x : M.obj u) :
    (eqToHom (congrArg M.obj g)).hom ((eqToHom (congrArg M.obj h)).hom x) =
      (eqToHom (congrArg M.obj (h.trans g))).hom x := by
  subst v w
  rfl

def periodEmbedding : CycleWord.PeriodEmbedding C.word M (fun i => H i) :=
  fun i => ((eqToHom (congrArg M.obj (C.periodVertex_eq i))).hom).comp (H i).subtype

theorem periodEmbedding_injective (i : Fin (C.word.length + 1)) :
    Function.Injective (C.periodEmbedding M H i) := by
  have hinj {v w : Q.Vertex} (h : v = w) :
      Function.Injective ((eqToHom (congrArg M.obj h)).hom) := by
    subst w
    exact fun _ _ e => e
  exact (hinj (C.periodVertex_eq i)).comp Subtype.val_injective

theorem periodAt_eq (i : Fin (C.word.length + 1)) {v : Q.Vertex}
    (h : C.word.vertex (C.word.periodIndex i) = v) (x : H i) :
    CycleWord.periodAt (C.periodEmbedding M H) i h x =
      (eqToHom (congrArg M.obj ((C.periodVertex_eq i).trans h))).hom x.val :=
  cast_comp M (C.periodVertex_eq i) h x.val

theorem periodRelations_of_ambient
    (e : ∀ i : Fin C.word.length, P7PeriodPath.Edge k (H i.castSucc) (H i.succ))
    (close : H (Fin.last C.word.length) ≃ₗ[k] H 0)
    (hclose : C.periodVertex (Fin.last C.word.length) = C.periodVertex 0)
    (hclose_apply : ∀ x, (close x).val = (eqToHom (congrArg M.obj hclose)).hom x.val)
    (hforward : ∀ (a : Q.Arrow) (i : Fin C.word.length)
      (hs : C.periodVertex i.castSucc = Q.source a) (ht : C.periodVertex i.succ = Q.target a),
      W.letter (C.position (i.val : ℤ)) (C.mem ((i.val : ℤ) + 1)) = ⟨a, true⟩ →
      ∀ {x y}, (e i).Holds x y →
        (M.map a).hom ((eqToHom (congrArg M.obj hs)).hom x.val) =
          (eqToHom (congrArg M.obj ht)).hom y.val)
    (hbackward : ∀ (a : Q.Arrow) (i : Fin C.word.length)
      (hs : C.periodVertex i.succ = Q.source a) (ht : C.periodVertex i.castSucc = Q.target a),
      W.letter (C.position (i.val : ℤ)) (C.mem ((i.val : ℤ) + 1)) = ⟨a, false⟩ →
      ∀ {x y}, (e i).Holds x y →
        (M.map a).hom ((eqToHom (congrArg M.obj hs)).hom y.val) =
          (eqToHom (congrArg M.obj ht)).hom x.val)
    (hmiss : ∀ (a : Q.Arrow) (i : Fin C.word.length) (hs : C.periodVertex i.castSucc = Q.source a),
      (¬ ∃ j : (W.occurrences k).Fiber (Q.target a),
        (W.occurrences k).directed a (C.position (i.val : ℤ)) j.val) →
      ∀ x : H i.castSucc, (M.map a).hom ((eqToHom (congrArg M.obj hs)).hom x.val) = 0) :
    CycleWord.PeriodRelations (C.periodEmbedding M H) e close := by
  have letter_eq (i : Fin C.word.length) :
      W.letter (C.position (i.val : ℤ)) (C.mem ((i.val : ℤ) + 1)) = C.word.letter i := by
    simpa only [C.index_at_rep] using C.letter_position (i.val : ℤ)
  have left_eq (i : Fin C.word.length) : C.periodVertex i.castSucc = C.word.vertex i :=
    (C.periodVertex_eq i.castSucc).trans (congrArg C.word.vertex (C.word.periodIndex_castSucc i))
  have right_eq (i : Fin C.word.length) : C.periodVertex i.succ = C.word.vertex (C.word.next i) :=
    (C.periodVertex_eq i.succ).trans (congrArg C.word.vertex (C.word.periodIndex_succ i))
  constructor
  · intro a i hs ht ha x y hxy
    simp only [periodAt_eq]
    exact hforward a i ((left_eq i).trans hs) ((right_eq i).trans ht) ((letter_eq i).trans ha) hxy
  · intro a i hs ht ha x y hxy
    simp only [periodAt_eq]
    exact hbackward a i ((right_eq i).trans hs) ((left_eq i).trans ht) ((letter_eq i).trans ha) hxy
  · intro a i hs hm x
    rw [periodAt_eq]
    exact hmiss a i ((left_eq i).trans hs) (C.no_path_hit_of_no_cycle_hit (k := k) a i hm) x
  · intro x
    rw [periodAt_eq]
    change (eqToHom (congrArg M.obj (hclose.trans (C.periodVertex_eq 0)))).hom x.val =
      (eqToHom (congrArg M.obj (C.periodVertex_eq 0))).hom (close x).val
    rw [hclose_apply x]
    exact (cast_comp M hclose (C.periodVertex_eq 0) x.val).symm

end PrimitiveCycle

end P2505_13412.BoundQuiver
