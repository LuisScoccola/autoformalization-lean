import P2505_13412.StringQuiver

open CategoryTheory CategoryTheory.Limits
open scoped Classical

noncomputable section

namespace P2505_13412.BoundQuiver

variable {Q : BoundQuiver} {k : Type} [Field k]

structure PathWord (Q : BoundQuiver) where
  positions : Set ℤ
  nonempty : positions.Nonempty
  convex : ∀ ⦃a b c : ℤ⦄, a ∈ positions → c ∈ positions → a ≤ b → b ≤ c → b ∈ positions
  vertex : positions → Q.Vertex
  letter : (i : positions) → (hi : (i : ℤ) + 1 ∈ positions) → Letter Q
  start_eq : ∀ i hi, (letter i hi).start = vertex i
  finish_eq : ∀ i hi, (letter i hi).finish = vertex ⟨(i : ℤ) + 1, hi⟩
  follows : ∀ i hi hj, (letter i hi).Follows (letter ⟨(i : ℤ) + 1, hi⟩ hj)

structure CycleWord (Q : BoundQuiver) where
  length : ℕ
  positive : 0 < length
  vertex : Fin length → Q.Vertex
  letter : Fin length → Letter Q
  start_eq : ∀ i, (letter i).start = vertex i
  finish_eq : ∀ i, (letter i).finish = vertex (i + ⟨1 % length, Nat.mod_lt 1 positive⟩)
  follows : ∀ i, (letter i).Follows (letter (i + ⟨1 % length, Nat.mod_lt 1 positive⟩))

namespace CycleWord

variable (W : CycleWord Q)

def next (i : Fin W.length) : Fin W.length := i + ⟨1 % W.length, Nat.mod_lt 1 W.positive⟩

def Primitive : Prop := ∀ j : Fin W.length, (∀ i, W.letter (i + j) = W.letter i) → j.val = 0

end CycleWord

structure LaurentSpace (k : Type) [Field k] where
  space : ModuleCat.{0} k
  finite : Module.Finite k space
  monodromy : space ≃ₗ[k] space

namespace LaurentSpace

variable (A : LaurentSpace k)

def Indecomposable : Prop := ¬ Subsingleton A.space ∧
  ∀ U V : Submodule k A.space, IsCompl U V →
    U.map A.monodromy.toLinearMap = U → V.map A.monodromy.toLinearMap = V → U = ⊥ ∨ V = ⊥

def Similar (B : LaurentSpace k) : Prop :=
  ∃ e : A.space ≃ₗ[k] B.space, ∀ x, e (A.monodromy x) = B.monodromy (e x)

def inverse : LaurentSpace k := ⟨A.space, A.finite, A.monodromy.symm⟩

end LaurentSpace

structure Occurrences (Q : BoundQuiver) (k : Type) [Field k] where
  Position : Type
  vertex : Position → Q.Vertex
  space : ModuleCat.{0} k
  directed : Q.Arrow → Position → Position → Prop
  coefficient : Q.Arrow → Position → Position → space →ₗ[k] space

def Occurrences.Fiber (O : Occurrences Q k) (v : Q.Vertex) := {i : O.Position // O.vertex i = v}

def Occurrences.obj (O : Occurrences Q k) (v : Q.Vertex) : ModuleCat.{0} k :=
  ModuleCat.of k (O.Fiber v →₀ O.space)

def Occurrences.map (O : Occurrences Q k) (a : Q.Arrow) : O.obj (Q.source a) ⟶ O.obj (Q.target a) :=
  ModuleCat.ofHom <| Finsupp.lsum k fun i =>
    if h : ∃ j : O.Fiber (Q.target a), O.directed a i.val j.val then
      (Finsupp.lsingle h.choose).comp (O.coefficient a i.val h.choose.val)
    else 0

def PathWord.occurrences (W : PathWord Q) (k : Type) [Field k] : Occurrences Q k where
  Position := W.positions
  vertex := W.vertex
  space := ModuleCat.of k k
  directed a i j :=
    (∃ hi, W.letter i hi = ⟨a, true⟩ ∧ j.val = i.val + 1) ∨
    (∃ hj, W.letter j hj = ⟨a, false⟩ ∧ i.val = j.val + 1)
  coefficient _ _ _ := LinearMap.id

def CycleWord.occurrences (W : CycleWord Q) (A : LaurentSpace k) : Occurrences Q k where
  Position := Fin W.length
  vertex := W.vertex
  space := A.space
  directed a i j := (W.letter i = ⟨a, true⟩ ∧ j = W.next i) ∨ (W.letter j = ⟨a, false⟩ ∧ i = W.next j)
  coefficient a i j :=
    if W.letter i = ⟨a, true⟩ ∧ j = W.next i ∧ i.val + 1 = W.length then A.monodromy.toLinearMap
    else if W.letter j = ⟨a, false⟩ ∧ i = W.next j ∧ j.val + 1 = W.length then A.monodromy.symm.toLinearMap
    else LinearMap.id

private theorem occurrences_cast_single (O : Occurrences Q k) {v w : Q.Vertex} (h : v = w)
    (i : O.Fiber v) (x : O.space) :
    (eqToHom (congrArg O.obj h)).hom (Finsupp.single i x) =
      Finsupp.single (⟨i.val, i.property.trans h⟩ : O.Fiber w) x := by
  subst w
  rw [eqToHom_refl]
  rfl

private theorem occurrences_map_single (O : Occurrences Q k) (a : Q.Arrow)
    (i : O.Fiber (Q.source a)) (x : O.space) :
    (O.map a).hom (Finsupp.single i x) =
      if h : ∃ j : O.Fiber (Q.target a), O.directed a i.val j.val then
        Finsupp.single h.choose (O.coefficient a i.val h.choose.val x)
      else 0 := by
  change Finsupp.lsum k (fun j : O.Fiber (Q.source a) =>
    if h : ∃ l : O.Fiber (Q.target a), O.directed a j.val l.val then
      (Finsupp.lsingle h.choose).comp (O.coefficient a j.val h.choose.val) else 0)
      (Finsupp.single i x) = _
  rw [Finsupp.lsum_single]
  split_ifs <;> rfl

private theorem occurrences_zero_comp (O : Occurrences Q k) (a b : Q.Arrow)
    (h : Q.target a = Q.source b)
    (hn : ∀ i j l, O.directed a i j → O.directed b j l → False) :
    O.map a ≫ eqToHom (congrArg O.obj h) ≫ O.map b = 0 := by
  apply ModuleCat.hom_ext
  apply Finsupp.lhom_ext
  intro i x
  change (O.map b).hom ((eqToHom (congrArg O.obj h)).hom
    ((O.map a).hom (Finsupp.single i x))) = (0 : O.Fiber (Q.target b) →₀ O.space)
  rw [occurrences_map_single]
  split_ifs with ha
  · rw [occurrences_cast_single O h]
    have hb : ¬ ∃ l : O.Fiber (Q.target b), O.directed b ha.choose.val l.val :=
      fun ⟨l, hl⟩ => hn _ _ _ ha.choose_spec hl
    exact (occurrences_map_single O b ⟨ha.choose.val, ha.choose.property.trans h⟩
      (O.coefficient a i.val ha.choose.val x)).trans (dite_eq_right hb)
  · exact (congrArg (O.map b).hom (map_zero (eqToHom (congrArg O.obj h)).hom)).trans
      (map_zero (O.map b).hom)

private theorem path_no_zeroPair (W : PathWord Q) (k : Type) [Field k]
    {a b : Q.Arrow} (hz : Q.zeroPair a b) {i j l : W.positions}
    (ha : (W.occurrences k).directed a i j) (hb : (W.occurrences k).directed b j l) : False := by
  change (∃ hi, W.letter i hi = ⟨a, true⟩ ∧ j.val = i.val + 1) ∨
    (∃ hj, W.letter j hj = ⟨a, false⟩ ∧ i.val = j.val + 1) at ha
  change (∃ hj, W.letter j hj = ⟨b, true⟩ ∧ l.val = j.val + 1) ∨
    (∃ hl, W.letter l hl = ⟨b, false⟩ ∧ j.val = l.val + 1) at hb
  rcases ha with ⟨hi, hai, hji⟩ | ⟨hj, haj, hij⟩
  · have ej : j = ⟨i.val + 1, hi⟩ := Subtype.ext hji
    subst j
    rcases hb with ⟨hj, hbj, _⟩ | ⟨hl, hbl, hjl⟩
    · have hf := W.follows i hi hj
      rw [hai, hbj] at hf
      exact hf.2.2.1 rfl rfl hz
    · have ei : i = l := Subtype.ext (by omega)
      subst l
      rw [hai] at hbl
      exact Bool.noConfusion (congrArg Letter.forward hbl)
  · rcases hb with ⟨hj', hbj, _⟩ | ⟨hl, hbl, hjl⟩
    · rw [haj] at hbj
      exact Bool.noConfusion (congrArg Letter.forward hbj)
    · have ej : j = ⟨l.val + 1, hl⟩ := Subtype.ext hjl
      subst j
      have hf := W.follows l hl hj
      rw [hbl, haj] at hf
      exact hf.2.2.2 rfl rfl hz

private theorem cycle_no_zeroPair (W : CycleWord Q) (A : LaurentSpace k)
    {a b : Q.Arrow} (hz : Q.zeroPair a b) {i j l : Fin W.length}
    (ha : (W.occurrences A).directed a i j) (hb : (W.occurrences A).directed b j l) : False := by
  change (W.letter i = ⟨a, true⟩ ∧ j = W.next i) ∨
    (W.letter j = ⟨a, false⟩ ∧ i = W.next j) at ha
  change (W.letter j = ⟨b, true⟩ ∧ l = W.next j) ∨
    (W.letter l = ⟨b, false⟩ ∧ j = W.next l) at hb
  rcases ha with ⟨hai, rfl⟩ | ⟨haj, _⟩
  · rcases hb with ⟨hbj, _⟩ | ⟨hbl, hjl⟩
    · have hf : (W.letter i).Follows (W.letter (W.next i)) := W.follows i
      rw [hai, hbj] at hf
      exact hf.2.2.1 rfl rfl hz
    · have eil : i = l := add_right_cancel (show W.next i = W.next l from hjl)
      subst l
      rw [hai] at hbl
      exact Bool.noConfusion (congrArg Letter.forward hbl)
  · rcases hb with ⟨hbj, _⟩ | ⟨hbl, rfl⟩
    · rw [haj] at hbj
      exact Bool.noConfusion (congrArg Letter.forward hbj)
    · have hf : (W.letter l).Follows (W.letter (W.next l)) := W.follows l
      rw [hbl, haj] at hf
      exact hf.2.2.2 rfl rfl hz

/-- Section 2.10, p. 13. **Gap (error).** The action is covariant from the source occurrence to the target occurrence. -/
theorem path_zeroPair (W : PathWord Q) (a b : Q.Arrow) (h : Q.target a = Q.source b) (hz : Q.zeroPair a b) :
    (W.occurrences k).map a ≫ eqToHom (congrArg (W.occurrences k).obj h) ≫ (W.occurrences k).map b = 0 := by
  exact occurrences_zero_comp _ a b h fun _ _ _ => path_no_zeroPair W k hz

/-- Section 2.10, p. 13. Only consecutive admissible letters give nonzero compositions. -/
theorem cycle_zeroPair (W : CycleWord Q) (A : LaurentSpace k) (a b : Q.Arrow)
    (h : Q.target a = Q.source b) (hz : Q.zeroPair a b) :
    (W.occurrences A).map a ≫ eqToHom (congrArg (W.occurrences A).obj h) ≫ (W.occurrences A).map b = 0 := by
  exact occurrences_zero_comp _ a b h fun _ _ _ => cycle_no_zeroPair W A hz

def PathWord.rep (W : PathWord Q) (k : Type) [Field k] : Q.Rep k :=
  ⟨(W.occurrences k).obj, (W.occurrences k).map, path_zeroPair W⟩

def CycleWord.rep (W : CycleWord Q) (A : LaurentSpace k) : Q.Rep k :=
  ⟨(W.occurrences A).obj, (W.occurrences A).map, cycle_zeroPair W A⟩

def PathWord.vertexAt (W : PathWord Q) (i : ℤ) : Option Q.Vertex :=
  if hi : i ∈ W.positions then some (W.vertex ⟨i, hi⟩) else none

def PathWord.letterAt (W : PathWord Q) (i : ℤ) : Option (Letter Q) :=
  if hi : i ∈ W.positions then
    if hj : i + 1 ∈ W.positions then some (W.letter ⟨i, hi⟩ hj) else none
  else none

def PathWord.Periodic (W : PathWord Q) : Prop :=
  W.positions = Set.univ ∧ ∃ t : ℤ, 0 < t ∧ ∀ i, W.letterAt (i + t) = W.letterAt i

def PathWord.Equivalent (W Z : PathWord Q) : Prop :=
  (∃ t : ℤ, (∀ i, W.vertexAt i = Z.vertexAt (i + t)) ∧
    ∀ i, W.letterAt i = Z.letterAt (i + t)) ∨
  (∃ t : ℤ, (∀ i, W.vertexAt i = Z.vertexAt (t - i)) ∧
    ∀ i, (W.letterAt i).map Letter.reverse = Z.letterAt (t - i - 1))

inductive AtomicRep (Q : BoundQuiver) (k : Type) [Field k]
  | string (word : PathWord Q) (aperiodic : ¬ word.Periodic)
  | band (word : CycleWord Q) (primitive : word.Primitive) (coefficients : LaurentSpace k)
      (indecomposable : coefficients.Indecomposable)

def AtomicRep.rep : AtomicRep Q k → Q.Rep k
  | .string word _ => word.rep k
  | .band word _ A _ => word.rep A

private theorem path_vertexAt_some (W : PathWord Q) {i : ℤ} {v : Q.Vertex} :
    W.vertexAt i = some v ↔ ∃ h : i ∈ W.positions, W.vertex ⟨i, h⟩ = v := by
  by_cases h : i ∈ W.positions <;> simp [PathWord.vertexAt, h]

private theorem path_directed_at (W : PathWord Q) (k : Type) [Field k] (a : Q.Arrow)
    (i j : W.positions) :
    (W.occurrences k).directed a i j ↔
      (W.letterAt i.val = some ⟨a, true⟩ ∧ j.val = i.val + 1) ∨
      (W.letterAt j.val = some ⟨a, false⟩ ∧ i.val = j.val + 1) := by
  change ((∃ hi, W.letter i hi = ⟨a, true⟩ ∧ j.val = i.val + 1) ∨
    (∃ hj, W.letter j hj = ⟨a, false⟩ ∧ i.val = j.val + 1)) ↔ _
  by_cases hi : i.val + 1 ∈ W.positions <;> by_cases hj : j.val + 1 ∈ W.positions <;>
    simp [PathWord.letterAt, i.property, j.property, hi, hj]

private theorem path_directed_unique (W : PathWord Q) (k : Type) [Field k]
    {a : Q.Arrow} {i j l : W.positions}
    (hj : (W.occurrences k).directed a i j) (hl : (W.occurrences k).directed a i l) : j = l := by
  change (∃ hi, W.letter i hi = ⟨a, true⟩ ∧ j.val = i.val + 1) ∨
    (∃ hj, W.letter j hj = ⟨a, false⟩ ∧ i.val = j.val + 1) at hj
  change (∃ hi, W.letter i hi = ⟨a, true⟩ ∧ l.val = i.val + 1) ∨
    (∃ hl, W.letter l hl = ⟨a, false⟩ ∧ i.val = l.val + 1) at hl
  rcases hj with ⟨hi, hif, hji⟩ | ⟨hj, hjb, hij⟩ <;>
    rcases hl with ⟨hi', hif', hli⟩ | ⟨hl, hlb, hil⟩
  · exact Subtype.ext (by omega)
  · have ei : i = ⟨l.val + 1, hl⟩ := Subtype.ext hil
    subst i
    have hf := W.follows l hl hi
    rw [hlb, hif] at hf
    exact (hf.2.1 rfl).elim
  · have ei : i = ⟨j.val + 1, hj⟩ := Subtype.ext hij
    subst i
    have hf := W.follows j hj hi'
    rw [hjb, hif'] at hf
    exact (hf.2.1 rfl).elim
  · exact Subtype.ext (by omega)

private theorem path_iso_relabel (W Z : PathWord Q) (e : W.positions ≃ Z.positions)
    (ev : ∀ i, W.vertex i = Z.vertex (e i))
    (ed : ∀ a i j, (W.occurrences k).directed a i j ↔ (Z.occurrences k).directed a (e i) (e j)) :
    Nonempty (Iso (W.rep k) (Z.rep k)) := by
  let O := W.occurrences k
  let P := Z.occurrences k
  let E (v : Q.Vertex) : O.Fiber v ≃ P.Fiber v :=
    e.subtypeEquiv fun i => Iff.of_eq (congrArg (· = v) (ev i))
  let L (v : Q.Vertex) : (O.Fiber v →₀ k) ≃ₗ[k] (P.Fiber v →₀ k) :=
    Finsupp.domLCongr (E v)
  let T (v : Q.Vertex) : O.obj v ≅ P.obj v := (L v).toModuleIso
  refine ⟨⟨⟨fun v => (T v).hom, ?_⟩, fun v => show IsIso (T v).hom from inferInstance⟩⟩
  intro a
  apply ModuleCat.hom_ext
  apply Finsupp.lhom_ext
  intro i x
  change L (Q.target a) ((O.map a).hom (Finsupp.single i x)) =
    (P.map a).hom (L (Q.source a) (Finsupp.single i x))
  rw [show L (Q.source a) (Finsupp.single i x) = Finsupp.single (E (Q.source a) i) x
    from Finsupp.domLCongr_single _ _ _]
  by_cases ha : ∃ j : O.Fiber (Q.target a), O.directed a i.val j.val
  · let j := ha.choose
    have hb : ∃ l : P.Fiber (Q.target a), P.directed a (E (Q.source a) i).val l.val :=
      ⟨E (Q.target a) j, (ed a i.val j.val).mp ha.choose_spec⟩
    have ej : hb.choose = E (Q.target a) j := Subtype.ext
      (path_directed_unique Z k hb.choose_spec ((ed a i.val j.val).mp ha.choose_spec))
    have hleft : (O.map a).hom (Finsupp.single i x) = Finsupp.single j x :=
      (occurrences_map_single O a i x).trans (dite_eq_left ha)
    have hright : (P.map a).hom (Finsupp.single (E (Q.source a) i) x) = Finsupp.single hb.choose x :=
      (occurrences_map_single P a (E (Q.source a) i) x).trans (dite_eq_left hb)
    exact (congrArg (L (Q.target a)) hleft).trans ((Finsupp.domLCongr_single _ _ _).trans
      ((congrArg (fun u => Finsupp.single u x) ej.symm).trans hright.symm))
  · have hb : ¬ ∃ l : P.Fiber (Q.target a), P.directed a (E (Q.source a) i).val l.val := by
      rintro ⟨l, hl⟩
      obtain ⟨j, rfl⟩ := (E (Q.target a)).surjective l
      exact ha ⟨j, (ed a i.val j.val).mpr hl⟩
    have hleft : (O.map a).hom (Finsupp.single i x) = 0 :=
      (occurrences_map_single O a i x).trans (dite_eq_right ha)
    have hright : (P.map a).hom (Finsupp.single (E (Q.source a) i) x) = 0 :=
      (occurrences_map_single P a (E (Q.source a) i) x).trans (dite_eq_right hb)
    exact (congrArg (L (Q.target a)) hleft).trans ((map_zero (L (Q.target a))).trans hright.symm)

private theorem path_reverse_some {x : Option (Letter Q)} (a : Q.Arrow) (b : Bool) :
    x.map Letter.reverse = some ⟨a, !b⟩ ↔ x = some ⟨a, b⟩ := by
  cases x with
  | none => simp
  | some l => cases l; cases b <;> simp [Letter.reverse]

private theorem path_equivalent_iso (W Z : PathWord Q) (h : W.Equivalent Z) :
    Nonempty (Iso (W.rep k) (Z.rep k)) := by
  rcases h with ⟨t, hv, hl⟩ | ⟨t, hv, hl⟩
  · let f : ℤ ≃ ℤ := ⟨fun i => i + t, fun i => i - t, by intro i; change i + t - t = i; omega,
      by intro i; change i - t + t = i; omega⟩
    have hf (i : ℤ) : i ∈ W.positions ↔ f i ∈ Z.positions := by
      constructor
      · intro hi
        exact ((path_vertexAt_some Z).mp ((hv i).symm.trans
          ((path_vertexAt_some W).mpr ⟨hi, rfl⟩))).choose
      · intro hi
        exact ((path_vertexAt_some W).mp ((hv i).trans
          ((path_vertexAt_some Z).mpr ⟨hi, rfl⟩))).choose
    let e := f.subtypeEquiv hf
    apply path_iso_relabel W Z e
    · intro i
      obtain ⟨_, h⟩ := (path_vertexAt_some Z).mp ((hv i.val).symm.trans
        ((path_vertexAt_some W).mpr ⟨i.property, rfl⟩))
      exact h.symm
    · intro a (i : W.positions) (j : W.positions)
      refine (path_directed_at W k a i j).trans
        (Iff.trans ?hshift (path_directed_at Z k a (e i) (e j)).symm)
      change (_ ∧ j.val = i.val + 1) ∨ (_ ∧ i.val = j.val + 1) ↔
        (Z.letterAt (i.val + t) = _ ∧ j.val + t = i.val + t + 1) ∨
        (Z.letterAt (j.val + t) = _ ∧ i.val + t = j.val + t + 1)
      rw [hl i.val, hl j.val]
      exact or_congr (and_congr_right fun _ => by omega) (and_congr_right fun _ => by omega)
  · let f : ℤ ≃ ℤ := ⟨fun i => t - i, fun i => t - i, by intro i; change t - (t - i) = i; omega,
      by intro i; change t - (t - i) = i; omega⟩
    have hf (i : ℤ) : i ∈ W.positions ↔ f i ∈ Z.positions := by
      constructor
      · intro hi
        exact ((path_vertexAt_some Z).mp ((hv i).symm.trans
          ((path_vertexAt_some W).mpr ⟨hi, rfl⟩))).choose
      · intro hi
        exact ((path_vertexAt_some W).mp ((hv i).trans
          ((path_vertexAt_some Z).mpr ⟨hi, rfl⟩))).choose
    let e := f.subtypeEquiv hf
    apply path_iso_relabel W Z e
    · intro i
      obtain ⟨_, h⟩ := (path_vertexAt_some Z).mp ((hv i.val).symm.trans
        ((path_vertexAt_some W).mpr ⟨i.property, rfl⟩))
      exact h.symm
    · intro a (i : W.positions) (j : W.positions)
      refine (path_directed_at W k a i j).trans
        (Iff.trans ?hreflect (path_directed_at Z k a (e i) (e j)).symm)
      change (_ ∧ j.val = i.val + 1) ∨ (_ ∧ i.val = j.val + 1) ↔
        (Z.letterAt (t - i.val) = some ⟨a, true⟩ ∧ t - j.val = t - i.val + 1) ∨
        (Z.letterAt (t - j.val) = some ⟨a, false⟩ ∧ t - i.val = t - j.val + 1)
      refine (or_congr ?_ ?_).trans or_comm
      · have hpos : j.val = i.val + 1 ↔ t - i.val = t - j.val + 1 := by omega
        rw [← hpos, and_congr_left_iff]
        intro hij
        rw [show t - j.val = t - i.val - 1 by omega, ← hl i.val]
        exact (path_reverse_some a true).symm
      · have hpos : i.val = j.val + 1 ↔ t - j.val = t - i.val + 1 := by omega
        rw [← hpos, and_congr_left_iff]
        intro hij
        rw [show t - i.val = t - j.val - 1 by omega, ← hl j.val]
        exact (path_reverse_some a false).symm

private theorem path_rep_nonzero (W : PathWord Q) : ¬ (W.rep k).IsZero := by
  intro h
  obtain ⟨i, hi⟩ := W.nonempty
  let j : W.positions := ⟨i, hi⟩
  let v := W.vertex j
  let p : (W.occurrences k).Fiber v := ⟨j, rfl⟩
  have e : Finsupp.single p (1 : k) = 0 :=
    @Subsingleton.elim ((W.occurrences k).Fiber v →₀ k) (h v) _ _
  apply (one_ne_zero : (1 : k) ≠ 0)
  simpa using congrArg (fun f : (W.occurrences k).Fiber v →₀ k => f p) e

private theorem cycle_rep_nonzero (W : CycleWord Q) (A : LaurentSpace k)
    (hA : A.Indecomposable) : ¬ (W.rep A).IsZero := by
  intro h
  let i : Fin W.length := ⟨0, W.positive⟩
  let v := W.vertex i
  let p : (W.occurrences A).Fiber v := ⟨i, rfl⟩
  apply hA.1
  constructor
  intro x y
  have e : Finsupp.single p x = Finsupp.single p y :=
    @Subsingleton.elim ((W.occurrences A).Fiber v →₀ A.space) (h v) _ _
  simpa using congrArg (fun f : (W.occurrences A).Fiber v →₀ A.space => f p) e

private theorem atomic_rep_nonzero (A : AtomicRep Q k) : ¬ A.rep.IsZero := by
  cases A with
  | string W _ => exact path_rep_nonzero W
  | band W _ B hB => exact cycle_rep_nonzero W B hB

private theorem pfd_relation_chain_realize {V : ℕ → Type}
    [∀ n, AddCommGroup (V n)] [∀ n, Module k (V n)]
    (hV : ∀ n, Module.Finite k (V n))
    (R : ∀ n, Submodule k (V n × V (n + 1))) (x : V 0)
    (h : ∀ N, ∃ u : (∀ n, V n), u 0 = x ∧ ∀ n < N, (u n, u (n + 1)) ∈ R n) :
    ∃ u : (∀ n, V n), u 0 = x ∧ ∀ n, (u n, u (n + 1)) ∈ R n := by
  classical
  let pair : ∀ n, (∀ i, V i) →ₗ[k] (V n × V (n + 1)) :=
    fun n => (LinearMap.proj n).prod (LinearMap.proj (n + 1))
  let C : ℕ → ℕ → Submodule k (∀ i, V i) := fun n N =>
    ⨅ (i : ℕ) (_ : n ≤ i) (_ : i < N), (R i).comap (pair i)
  have hC {n N} {u : ∀ i, V i} : u ∈ C n N ↔
      ∀ i, n ≤ i → i < N → (u i, u (i + 1)) ∈ R i := by
    simp [C, pair]
  let S : ∀ n, ℕ → Submodule k (V n) := fun n N => (C n N).map (LinearMap.proj n)
  have hS {n N} {v : V n} : v ∈ S n N ↔ ∃ u : (∀ i, V i), u ∈ C n N ∧ u n = v := by
    rfl
  have antiS (n : ℕ) : Antitone (S n) := by
    intro N L hNL v hv
    obtain ⟨u, hu, rfl⟩ := hS.mp hv
    exact hS.mpr ⟨u, hC.mpr fun i hi hiN => hC.mp hu i hi (hiN.trans_le hNL), rfl⟩
  have stable (n : ℕ) : ∃ N, ∀ L, N ≤ L → S n N = S n L := by
    let inst := hV n
    exact IsArtinian.monotone_stabilizes (R := k) (M := V n) ⟨S n, antiS n⟩
  let T : ℕ → Type := fun n => {v : V n // ∀ N, v ∈ S n N}
  have nextExists (n : ℕ) (v : T n) : ∃ w : T (n + 1), (v.1, w.1) ∈ R n := by
    obtain ⟨N, hN⟩ := stable (n + 1)
    let L := max N (n + 1)
    have hNL : N ≤ L := le_max_left _ _
    have hnL : n < L := (Nat.lt_succ_self n).trans_le (le_max_right _ _)
    obtain ⟨u, hu, huv⟩ := hS.mp (v.2 L)
    have hmem : u (n + 1) ∈ S (n + 1) L := by
      exact hS.mpr ⟨u, hC.mpr fun i hi hiL => hC.mp hu i (by omega) hiL, rfl⟩
    refine ⟨⟨u (n + 1), fun M => ?_⟩, ?_⟩
    · by_cases hNM : N ≤ M
      · rw [← hN M hNM, hN L hNL]
        exact hmem
      · exact antiS (n + 1) (by omega : M ≤ L) hmem
    · rw [← huv]
      exact hC.mp hu n le_rfl hnL
  let start : T 0 := ⟨x, fun N => by
    obtain ⟨u, hu, huR⟩ := h N
    exact hS.mpr ⟨u, hC.mpr fun i _ hiN => huR i hiN, hu⟩⟩
  let traj : ∀ n, T n := fun n => Nat.rec start (fun n v => (nextExists n v).choose) n
  exact ⟨fun n => (traj n).1, rfl, fun n => (nextExists n (traj n)).choose_spec⟩

private theorem pfd_letter_chain_realize (M : Q.Rep k) (hM : M.PFD)
    (v : ℕ → Q.Vertex) (a : ℕ → Letter Q)
    (hs : ∀ n, (a n).start = v n) (ht : ∀ n, (a n).finish = v (n + 1))
    (x : M.obj (v 0)) :
    let f : ∀ n, (a n).forward = true → M.obj (v n) →ₗ[k] M.obj (v (n + 1)) := fun n h =>
      let s : Q.source (a n).arrow = v n := by simpa [Letter.start, h] using hs n
      let t : Q.target (a n).arrow = v (n + 1) := by simpa [Letter.finish, h] using ht n
      (eqToHom (congrArg M.obj s.symm) ≫ M.map (a n).arrow ≫ eqToHom (congrArg M.obj t)).hom
    let g : ∀ n, (a n).forward = false → M.obj (v (n + 1)) →ₗ[k] M.obj (v n) := fun n h =>
      let s : Q.source (a n).arrow = v (n + 1) := by simpa [Letter.finish, h] using ht n
      let t : Q.target (a n).arrow = v n := by simpa [Letter.start, h] using hs n
      (eqToHom (congrArg M.obj s.symm) ≫ M.map (a n).arrow ≫ eqToHom (congrArg M.obj t)).hom
    let E : ∀ n, M.obj (v n) → M.obj (v (n + 1)) → Prop := fun n y z =>
      (∀ h, f n h y = z) ∧ (∀ h, g n h z = y)
    (∀ N, ∃ u : (∀ n, M.obj (v n)), u 0 = x ∧ ∀ n < N, E n (u n) (u (n + 1))) →
      ∃ u : (∀ n, M.obj (v n)), u 0 = x ∧ ∀ n, E n (u n) (u (n + 1)) := by
  classical
  intro f g E h
  let R : ∀ n, Submodule k (M.obj (v n) × M.obj (v (n + 1))) := fun n =>
    if hf : (a n).forward = true then (f n hf).graph else
      (g n (Bool.eq_false_of_not_eq_true hf)).graph.comap (LinearEquiv.prodComm k _ _).toLinearMap
  have hR (n : ℕ) (y : M.obj (v n)) (z : M.obj (v (n + 1))) : (y, z) ∈ R n ↔ E n y z := by
    change (y, z) ∈ R n ↔ (∀ hf, f n hf y = z) ∧ ∀ hf, g n hf z = y
    by_cases hf : (a n).forward = true
    · rw [show R n = (f n hf).graph from dite_eq_left hf, LinearMap.mem_graph_iff]
      refine ⟨fun e => ⟨fun _ => e.symm, fun hg => ?_⟩, fun e => (e.1 hf).symm⟩
      cases hf.symm.trans hg
    · let hb := Bool.eq_false_of_not_eq_true hf
      rw [show R n = (g n hb).graph.comap (LinearEquiv.prodComm k _ _).toLinearMap from dite_eq_right hf]
      change y = g n hb z ↔ _
      exact ⟨fun e => ⟨fun hh => (hf hh).elim, fun _ => e.symm⟩, fun e => (e.2 hb).symm⟩
  obtain ⟨u, hu, huR⟩ := pfd_relation_chain_realize (fun n => hM (v n)) R x (by
    intro N
    obtain ⟨u, hu, huE⟩ := h N
    exact ⟨u, hu, fun n hn => (hR n _ _).mpr (huE n hn)⟩)
  exact ⟨u, hu, fun n => (hR n _ _).mp (huR n)⟩

/-- Crawley-Boevey, arXiv:1308.6410v2, Theorems 1.1 and 1.2. Pointwise finite representations are finitely controlled. -/
theorem string_classification (hQ : Q.IsString) (M : Q.Rep k) (hM : M.PFD) :
    ∃ (I : Type) (D : I → AtomicRep Q k), Nonempty (Iso M (sum fun i => (D i).rep)) := by
  sorry

private theorem occurrences_single_hit (O : Occurrences Q k) (a : Q.Arrow)
    (i : O.Fiber (Q.source a)) (j : O.Fiber (Q.target a)) (x : O.space)
    (hij : O.directed a i.val j.val)
    (hu : ∀ l : O.Fiber (Q.target a), O.directed a i.val l.val → l = j) :
    (O.map a).hom (Finsupp.single i x) = Finsupp.single j (O.coefficient a i.val j.val x) := by
  have h : ∃ l : O.Fiber (Q.target a), O.directed a i.val l.val := ⟨j, hij⟩
  exact (occurrences_map_single O a i x).trans ((dite_eq_left h).trans
    (congrArg (fun l : O.Fiber (Q.target a) => Finsupp.single l (O.coefficient a i.val l.val x))
      (hu h.choose h.choose_spec)))

private theorem occurrences_eval_miss (O : Occurrences Q k) (a : Q.Arrow)
    (j : O.Fiber (Q.target a)) (x : O.Fiber (Q.source a) →₀ O.space)
    (hm : ∀ i : O.Fiber (Q.source a), ¬ O.directed a i.val j.val) :
    Finsupp.toFun ((O.map a).hom x) j = 0 := by
  let L : (O.Fiber (Q.source a) →₀ O.space) →ₗ[k] O.space :=
    (Finsupp.lapply j).comp (O.map a).hom
  have e : L = 0 := by
    apply Finsupp.lhom_ext
    intro i y
    change Finsupp.toFun ((O.map a).hom (Finsupp.single i y)) j = 0
    by_cases h : ∃ l : O.Fiber (Q.target a), O.directed a i.val l.val
    · have hne : h.choose ≠ j := fun he => hm i (he ▸ h.choose_spec)
      exact (congrArg (fun f : O.Fiber (Q.target a) →₀ O.space => f j)
        ((occurrences_map_single O a i y).trans (dite_eq_left h))).trans
          (Finsupp.single_eq_of_ne (Ne.symm hne))
    · exact (congrArg (fun f : O.Fiber (Q.target a) →₀ O.space => f j)
        ((occurrences_map_single O a i y).trans (dite_eq_right h))).trans rfl
  exact congrArg (fun l : (O.Fiber (Q.source a) →₀ O.space) →ₗ[k] O.space => l x) e

private theorem occurrences_eval_hit (O : Occurrences Q k) (a : Q.Arrow)
    (i : O.Fiber (Q.source a)) (j : O.Fiber (Q.target a))
    (x : O.Fiber (Q.source a) →₀ O.space) (hij : O.directed a i.val j.val)
    (hr : ∀ l : O.Fiber (Q.target a), O.directed a i.val l.val → l = j)
    (hl : ∀ u : O.Fiber (Q.source a), O.directed a u.val j.val → u = i) :
    Finsupp.toFun ((O.map a).hom x) j = O.coefficient a i.val j.val (x i) := by
  let L : (O.Fiber (Q.source a) →₀ O.space) →ₗ[k] O.space :=
    (Finsupp.lapply j).comp (O.map a).hom
  let R : (O.Fiber (Q.source a) →₀ O.space) →ₗ[k] O.space :=
    (O.coefficient a i.val j.val).comp (Finsupp.lapply i)
  have e : L = R := by
    apply Finsupp.lhom_ext
    intro u y
    change Finsupp.toFun ((O.map a).hom (Finsupp.single u y)) j =
      O.coefficient a i.val j.val ((Finsupp.single u y) i)
    by_cases hui : u = i
    · subst u
      exact (congrArg (fun f : O.Fiber (Q.target a) →₀ O.space => f j)
        (occurrences_single_hit O a i j y hij hr)).trans (by simp)
    · by_cases h : ∃ l : O.Fiber (Q.target a), O.directed a u.val l.val
      · have hne : h.choose ≠ j := fun he => hui (hl u (he ▸ h.choose_spec))
        exact (congrArg (fun f : O.Fiber (Q.target a) →₀ O.space => f j)
          ((occurrences_map_single O a u y).trans (dite_eq_left h))).trans (by
            rw [Finsupp.single_eq_of_ne (Ne.symm hne), Finsupp.single_eq_of_ne (Ne.symm hui)]
            exact (map_zero (O.coefficient a i.val j.val)).symm)
      · exact (congrArg (fun f : O.Fiber (Q.target a) →₀ O.space => f j)
          ((occurrences_map_single O a u y).trans (dite_eq_right h))).trans (by
            rw [Finsupp.single_eq_of_ne (Ne.symm hui)]
            exact (map_zero (O.coefficient a i.val j.val)).symm)
  exact congrArg (fun l : (O.Fiber (Q.source a) →₀ O.space) →ₗ[k] O.space => l x) e

private theorem iso_inv_transfer (M N : Q.Rep k) (e : Iso M N) (a : Q.Arrow)
    (x : N.obj (Q.source a)) :
    letI (v : Q.Vertex) : IsIso (e.toMap.app v) := e.isIso v
    (inv (e.toMap.app (Q.target a))).hom ((N.map a).hom x) =
      (M.map a).hom ((inv (e.toMap.app (Q.source a))).hom x) := by
  let inst (v : Q.Vertex) : IsIso (e.toMap.app v) := e.isIso v
  have h : N.map a ≫ inv (e.toMap.app (Q.target a)) = inv (e.toMap.app (Q.source a)) ≫ M.map a := by
    apply (cancel_mono (e.toMap.app (Q.target a))).mp
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, e.comm a, IsIso.inv_hom_id_assoc]
  exact congrArg (fun f : N.obj (Q.source a) ⟶ M.obj (Q.target a) => f.hom x) h

private theorem path_directed_left_unique (W : PathWord Q) (k : Type) [Field k]
    {a : Q.Arrow} {i j l : W.positions}
    (hi : (W.occurrences k).directed a i j) (hl : (W.occurrences k).directed a l j) : i = l := by
  change (∃ h, W.letter i h = ⟨a, true⟩ ∧ j.val = i.val + 1) ∨
    (∃ h, W.letter j h = ⟨a, false⟩ ∧ i.val = j.val + 1) at hi
  change (∃ h, W.letter l h = ⟨a, true⟩ ∧ j.val = l.val + 1) ∨
    (∃ h, W.letter j h = ⟨a, false⟩ ∧ l.val = j.val + 1) at hl
  rcases hi with ⟨hi, his, hji⟩ | ⟨hj, hjs, hij⟩ <;>
    rcases hl with ⟨hl, hls, hjl⟩ | ⟨hj', hjs', hlj⟩
  · exact Subtype.ext (by omega)
  · have ej : j = ⟨i.val + 1, hi⟩ := Subtype.ext hji
    subst j
    have h := W.follows i hi hj'
    rw [his, hjs'] at h
    exact (h.2.1 rfl).elim
  · have ej : j = ⟨l.val + 1, hl⟩ := Subtype.ext hjl
    subst j
    have h := W.follows l hl hj
    rw [hls, hjs] at h
    exact (h.2.1 rfl).elim
  · exact Subtype.ext (by omega)

private theorem path_directed_vertices (W : PathWord Q) (k : Type) [Field k]
    {a : Q.Arrow} {i j : W.positions} (h : (W.occurrences k).directed a i j) :
    W.vertex i = Q.source a ∧ W.vertex j = Q.target a := by
  change (∃ h, W.letter i h = ⟨a, true⟩ ∧ j.val = i.val + 1) ∨
    (∃ h, W.letter j h = ⟨a, false⟩ ∧ i.val = j.val + 1) at h
  rcases h with ⟨hi, hl, hj⟩ | ⟨hj, hl, hi⟩
  · have ej : j = ⟨i.val + 1, hi⟩ := Subtype.ext hj
    subst j
    exact ⟨(W.start_eq i hi).symm.trans (congrArg Letter.start hl),
      (W.finish_eq i hi).symm.trans (congrArg Letter.finish hl)⟩
  · have ei : i = ⟨j.val + 1, hj⟩ := Subtype.ext hi
    subst i
    exact ⟨(W.finish_eq j hj).symm.trans (congrArg Letter.finish hl),
      (W.start_eq j hj).symm.trans (congrArg Letter.start hl)⟩

private theorem line_pair_step
    (E D : ℤ → ℤ → Letter Q → Prop) (R : ℤ → Prop)
    (hD : ∀ {i j c}, D i j c → j = i + 1 ∨ j = i - 1)
    (hEun : ∀ {i j l c}, E i j c → E i l c → j = l)
    (hDun : ∀ {i j c d}, D i j c → D i j d → c = d)
    (h : ∀ {i l c}, R i → E i l c → ∃ q, D i q c ∧ R l ∧ q = l ∨ D i q c ∧ q ≠ l)
    {i p n : ℤ} {c d : Letter Q} (hr : R i) (hen : E i n d)
    (hep : E i p c) (hdp : D i p c) (hne : n ≠ p)
    (hi : n = i + 1 ∨ n = i - 1) (hp : p = i + 1 ∨ p = i - 1) :
    D i n d ∧ R n := by
  obtain ⟨q, hq | hq⟩ := h hr hen
  · rcases hq with ⟨hq, hr, rfl⟩
    exact ⟨hq, hr⟩
  · rcases hq with ⟨hq, hqn⟩
    obtain rfl : q = p := by rcases hD hq <;> rcases hi <;> rcases hp <;> omega
    exact (hne (hEun (hDun hq hdp ▸ hen) hep)).elim

private theorem line_cover_from_pair (A B : Set ℤ)
    (hA : ∀ ⦃i j l : ℤ⦄, i ∈ A → l ∈ A → i ≤ j → j ≤ l → j ∈ A)
    (hB : ∀ ⦃i j l : ℤ⦄, i ∈ B → l ∈ B → i ≤ j → j ≤ l → j ∈ B)
    (R : ℤ → Prop) (E : ℤ → ℤ → Prop)
    (hE : ∀ {i j}, E i j → R i ∧ R j)
    (hEs : ∀ {i j}, E i j → E j i)
    (hR : ∀ {i}, R i → i ∈ A ∧ i ∈ B)
    (hstep : ∀ {i p n}, E i p → n ≠ p → (n = i + 1 ∨ n = i - 1) →
      (n ∈ A ∨ n ∈ B) → E i n)
    (r : ℤ) (hseed : E r (r + 1)) :
    (∀ i, i ∈ A ∨ i ∈ B → R i) ∧
      ∀ i, (i ∈ A ∨ i ∈ B) → (i + 1 ∈ A ∨ i + 1 ∈ B) → E i (i + 1) := by
  have ar := hR (hE hseed).1
  have al := hR (hE hseed).2
  have hright (n : ℕ) (h : r + (n : ℤ) + 1 ∈ A ∨ r + (n : ℤ) + 1 ∈ B) :
      E (r + (n : ℤ)) (r + (n : ℤ) + 1) := by
    induction n with
    | zero => simpa using hseed
    | succ n ih =>
      have hprev : r + (n : ℤ) + 1 ∈ A ∨ r + (n : ℤ) + 1 ∈ B := by
        rcases h with h | h
        · exact Or.inl (hA ar.1 h (by omega) (by omega))
        · exact Or.inr (hB ar.2 h (by omega) (by omega))
      have hh := hstep (hEs (ih hprev))
        (show r + (n.succ : ℤ) + 1 ≠ r + (n : ℤ) by omega)
        (Or.inl (show r + (n.succ : ℤ) + 1 = r + (n : ℤ) + 1 + 1 by omega)) h
      simpa only [Nat.cast_succ, ← add_assoc] using hh
  have hleft (n : ℕ) (h : r - (n : ℤ) ∈ A ∨ r - (n : ℤ) ∈ B) :
      E (r - (n : ℤ)) (r - (n : ℤ) + 1) := by
    induction n with
    | zero => simpa using hseed
    | succ n ih =>
      have hprev : r - (n : ℤ) ∈ A ∨ r - (n : ℤ) ∈ B := by
        rcases h with h | h
        · exact Or.inl (hA h al.1 (by omega) (by omega))
        · exact Or.inr (hB h al.2 (by omega) (by omega))
      have hh := hEs (hstep (ih hprev)
        (show r - (n.succ : ℤ) ≠ r - (n : ℤ) + 1 by omega)
        (Or.inr (show r - (n.succ : ℤ) = r - (n : ℤ) - 1 by omega)) h)
      rwa [show r - (n.succ : ℤ) + 1 = r - (n : ℤ) by omega]
  constructor
  · intro i hi
    by_cases h : i ≤ r
    · let n := (r - i).toNat
      have hn : r - (n : ℤ) = i := by dsimp [n]; omega
      exact (hE (show E i (i + 1) by simpa only [hn] using hleft n (by simpa only [hn] using hi))).1
    · let n := (i - r - 1).toNat
      have hn : r + (n : ℤ) + 1 = i := by dsimp [n]; omega
      exact (hE (hright n (by simpa only [hn] using hi))).2 |> (fun h => hn ▸ h)
  · intro i hi hj
    by_cases h : i ≤ r
    · let n := (r - i).toNat
      have hn : r - (n : ℤ) = i := by dsimp [n]; omega
      simpa only [hn] using hleft n (by simpa only [hn] using hi)
    · let n := (i - r).toNat
      have hn : r + (n : ℤ) = i := by dsimp [n]; omega
      simpa only [hn] using hright n (by simpa only [hn] using hj)

private theorem path_signed_edge (W : PathWord Q) (k : Type) [Field k]
    (i j : W.positions) (c : Letter Q) :
    (if c.forward then (W.occurrences k).directed c.arrow i j else
      (W.occurrences k).directed c.arrow j i) ↔
    (j.val = i.val + 1 ∧ W.letterAt i.val = some c) ∨
      (i.val = j.val + 1 ∧ W.letterAt j.val = some c.reverse) := by
  rcases c with ⟨a, b⟩
  cases b
  · exact (path_directed_at W k a j i).trans (by simp [Letter.reverse, and_comm, or_comm])
  · exact (path_directed_at W k a i j).trans (by simp [Letter.reverse, and_comm])

private theorem path_letterAt_valid (W : PathWord Q) {i : ℤ} {c : Letter Q} :
    W.letterAt i = some c ↔ ∃ (hi : i ∈ W.positions) (hj : i + 1 ∈ W.positions),
      W.letter ⟨i, hi⟩ hj = c := by
  by_cases hi : i ∈ W.positions <;> by_cases hj : i + 1 ∈ W.positions <;>
    simp [PathWord.letterAt, hi, hj]

private theorem path_signed_label_unique (W : PathWord Q) {i j : ℤ} {c d : Letter Q}
    (hc : (j = i + 1 ∧ W.letterAt i = some c) ∨ (i = j + 1 ∧ W.letterAt j = some c.reverse))
    (hd : (j = i + 1 ∧ W.letterAt i = some d) ∨ (i = j + 1 ∧ W.letterAt j = some d.reverse)) : c = d := by
  rcases hc with ⟨hc, hc'⟩ | ⟨hc, hc'⟩ <;> rcases hd with ⟨hd, hd'⟩ | ⟨hd, hd'⟩
  · exact Option.some.inj (hc'.symm.trans hd')
  · omega
  · omega
  · have he := congrArg Letter.reverse (Option.some.inj (hc'.symm.trans hd'))
    rcases c with ⟨_, b⟩
    rcases d with ⟨_, b'⟩
    cases b <;> cases b' <;> exact he

private theorem path_signed_neighbor_unique (W : PathWord Q) (k : Type) [Field k]
    {i j l : ℤ} {c : Letter Q}
    (hj : (j = i + 1 ∧ W.letterAt i = some c) ∨ (i = j + 1 ∧ W.letterAt j = some c.reverse))
    (hl : (l = i + 1 ∧ W.letterAt i = some c) ∨ (i = l + 1 ∧ W.letterAt l = some c.reverse)) : j = l := by
  have hp {m : ℤ} (h : (m = i + 1 ∧ W.letterAt i = some c) ∨
      (i = m + 1 ∧ W.letterAt m = some c.reverse)) : i ∈ W.positions ∧ m ∈ W.positions := by
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · obtain ⟨hi, hm, _⟩ := path_letterAt_valid W |>.mp h
      exact ⟨hi, hm⟩
    · obtain ⟨hm, hi, _⟩ := path_letterAt_valid W |>.mp h
      exact ⟨hi, hm⟩
  let I : W.positions := ⟨i, (hp hj).1⟩
  let J : W.positions := ⟨j, (hp hj).2⟩
  let L : W.positions := ⟨l, (hp hl).2⟩
  have hJ := (path_signed_edge W k I J c).mpr hj
  have hL := (path_signed_edge W k I L c).mpr hl
  cases hc : c.forward
  · rw [hc] at hJ hL
    exact congrArg Subtype.val (path_directed_left_unique W k hJ hL)
  · rw [hc] at hJ hL
    exact congrArg Subtype.val (path_directed_unique W k hJ hL)

private theorem path_signed_reverse (W : PathWord Q) {i j : ℤ} {c : Letter Q}
    (h : (j = i + 1 ∧ W.letterAt i = some c) ∨ (i = j + 1 ∧ W.letterAt j = some c.reverse)) :
    (i = j + 1 ∧ W.letterAt j = some c.reverse) ∨ (j = i + 1 ∧ W.letterAt i = some c.reverse.reverse) := by
  rcases h with h | h
  · rcases c with ⟨a, b⟩
    cases b <;> exact Or.inr h
  · exact Or.inl h

private theorem path_raw_relation (W Z : PathWord Q)
    (S : W.positions → Z.positions → Prop)
    (hv : ∀ i j, S i j → W.vertex i = Z.vertex j)
    (hwo : ∀ a i j i', S i j → (W.occurrences k).directed a i i' →
      ∃ j', (Z.occurrences k).directed a j j' ∧ S i' j')
    (hwi : ∀ a i j i', S i j → (W.occurrences k).directed a i' i →
      ∃ j', (Z.occurrences k).directed a j' j ∧ S i' j')
    (hzo : ∀ a i j j', S i j → (Z.occurrences k).directed a j j' →
      ∃ i', (W.occurrences k).directed a i i' ∧ S i' j')
    (hzi : ∀ a i j j', S i j → (Z.occurrences k).directed a j' j →
      ∃ i', (W.occurrences k).directed a i' i ∧ S i' j') :
    let R (i j : ℤ) : Prop := ∃ (hi : i ∈ W.positions) (hj : j ∈ Z.positions), S ⟨i, hi⟩ ⟨j, hj⟩
    ;
      (∀ {i j}, R i j → i ∈ W.positions ∧ j ∈ Z.positions ∧ W.vertexAt i = Z.vertexAt j) ∧
      (∀ {i j i' c}, R i j →
        ((i' = i + 1 ∧ W.letterAt i = some c) ∨ (i = i' + 1 ∧ W.letterAt i' = some c.reverse)) →
        ∃ j', R i' j' ∧
          ((j' = j + 1 ∧ Z.letterAt j = some c) ∨ (j = j' + 1 ∧ Z.letterAt j' = some c.reverse))) ∧
      (∀ {i j j' c}, R i j →
        ((j' = j + 1 ∧ Z.letterAt j = some c) ∨ (j = j' + 1 ∧ Z.letterAt j' = some c.reverse)) →
        ∃ i', R i' j' ∧
          ((i' = i + 1 ∧ W.letterAt i = some c) ∨ (i = i' + 1 ∧ W.letterAt i' = some c.reverse))) := by
  intro R
  have hp (X : PathWord Q) {i j : ℤ} {c : Letter Q}
      (h : (j = i + 1 ∧ X.letterAt i = some c) ∨ (i = j + 1 ∧ X.letterAt j = some c.reverse)) :
      j ∈ X.positions := by
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact (path_letterAt_valid X |>.mp h).choose_spec.choose
    · exact (path_letterAt_valid X |>.mp h).choose
  refine ⟨?_, ?_, ?_⟩
  · rintro i j ⟨hi, hj, hr⟩
    exact ⟨hi, hj, by simp only [PathWord.vertexAt, dite_eq_left hi, dite_eq_left hj, hv _ _ hr]⟩
  · rintro i j i' ⟨a, b⟩ ⟨hi, hj, hr⟩ he
    let I : W.positions := ⟨i, hi⟩
    let J : Z.positions := ⟨j, hj⟩
    let I' : W.positions := ⟨i', hp W he⟩
    have hd := (path_signed_edge W k I I' ⟨a, b⟩).mpr he
    cases b
    · obtain ⟨j', hj', hs⟩ := hwi a I J I' hr hd
      exact ⟨j'.val, ⟨I'.property, j'.property, hs⟩, (path_signed_edge Z k J j' ⟨a, false⟩).mp hj'⟩
    · obtain ⟨j', hj', hs⟩ := hwo a I J I' hr hd
      exact ⟨j'.val, ⟨I'.property, j'.property, hs⟩, (path_signed_edge Z k J j' ⟨a, true⟩).mp hj'⟩
  · rintro i j j' ⟨a, b⟩ ⟨hi, hj, hr⟩ he
    let I : W.positions := ⟨i, hi⟩
    let J : Z.positions := ⟨j, hj⟩
    let J' : Z.positions := ⟨j', hp Z he⟩
    have hd := (path_signed_edge Z k J J' ⟨a, b⟩).mpr he
    cases b
    · obtain ⟨i', hi', hs⟩ := hzi a I J J' hr hd
      exact ⟨i'.val, ⟨i'.property, J'.property, hs⟩, (path_signed_edge W k I i' ⟨a, false⟩).mp hi'⟩
    · obtain ⟨i', hi', hs⟩ := hzo a I J J' hr hd
      exact ⟨i'.val, ⟨i'.property, J'.property, hs⟩, (path_signed_edge W k I i' ⟨a, true⟩).mp hi'⟩

private theorem path_usable_edge (W : PathWord Q) {i j : ℤ}
    (hi : i ∈ W.positions) (hj : j ∈ W.positions) (hadj : j = i + 1 ∨ j = i - 1) :
    ∃ c : Letter Q,
      (j = i + 1 ∧ W.letterAt i = some c) ∨ (i = j + 1 ∧ W.letterAt j = some c.reverse) := by
  rcases hadj with rfl | h
  · exact ⟨_, Or.inl ⟨rfl, (path_letterAt_valid W).mpr ⟨hi, hj, rfl⟩⟩⟩
  · have e : i = j + 1 := by omega
    subst i
    let c := W.letter ⟨j, hj⟩ hi
    refine ⟨c.reverse, Or.inr ⟨rfl, (path_letterAt_valid W).mpr ⟨hj, hi, ?_⟩⟩⟩
    change c = c.reverse.reverse
    rcases c with ⟨a, b⟩
    cases b <;> rfl

private theorem path_neighbor_of_two (W : PathWord Q) {i j : ℤ}
    (hi : i ∈ W.positions) (hj : j ∈ W.positions) (hne : j ≠ i) :
    ∃ n ∈ W.positions, n = i + 1 ∨ n = i - 1 := by
  by_cases h : i < j
  · exact ⟨i + 1, W.convex hi hj (by omega) (by omega), Or.inl rfl⟩
  · exact ⟨i - 1, W.convex hj hi (by omega) (by omega), Or.inr rfl⟩

private theorem path_affine_cover (W Z : PathWord Q) (k : Type) [Field k] (R : ℤ → ℤ → Prop)
    (r u v : ℤ) (c : Letter Q)
    (hru : R r u) (hrv : R (r + 1) v) (hrc : W.letterAt r = some c)
    (huv : (v = u + 1 ∧ Z.letterAt u = some c) ∨ (u = v + 1 ∧ Z.letterAt v = some c.reverse))
    (hR : ∀ {i j}, R i j → i ∈ W.positions ∧ j ∈ Z.positions ∧ W.vertexAt i = Z.vertexAt j)
    (hWZ : ∀ {i j i' c}, R i j →
        ((i' = i + 1 ∧ W.letterAt i = some c) ∨ (i = i' + 1 ∧ W.letterAt i' = some c.reverse)) →
        ∃ j', R i' j' ∧
          ((j' = j + 1 ∧ Z.letterAt j = some c) ∨ (j = j' + 1 ∧ Z.letterAt j' = some c.reverse)))
    (hZW : ∀ {i j j' c}, R i j →
        ((j' = j + 1 ∧ Z.letterAt j = some c) ∨ (j = j' + 1 ∧ Z.letterAt j' = some c.reverse)) →
        ∃ i', R i' j' ∧
          ((i' = i + 1 ∧ W.letterAt i = some c) ∨ (i = i' + 1 ∧ W.letterAt i' = some c.reverse))):
    (∃ t : ℤ, u = r + t ∧ v = r + 1 + t ∧
      (∀ i : ℤ, W.vertexAt i = Z.vertexAt (i + t)) ∧
      ∀ i : ℤ, W.letterAt i = Z.letterAt (i + t)) ∨
    (∃ t : ℤ, u = t - r ∧ v = t - (r + 1) ∧
      (∀ i : ℤ, W.vertexAt i = Z.vertexAt (t - i)) ∧
      ∀ i : ℤ, (W.letterAt i).map Letter.reverse = Z.letterAt (t - i - 1)) := by
  let E (X : PathWord Q) (i j : ℤ) (c : Letter Q) : Prop :=
    (j = i + 1 ∧ X.letterAt i = some c) ∨ (i = j + 1 ∧ X.letterAt j = some c.reverse)
  have hEadj (X : PathWord Q) {i j c} (h : E X i j c) : j = i + 1 ∨ j = i - 1 := by
    rcases h with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr (by omega)
  let b := decide (v = u + 1)
  let f (i : ℤ) : ℤ := if b then u + (i - r) else u - (i - r)
  have h0 : f r = u := by dsimp [f]; split <;> omega
  have h1 : f (r + 1) = v := by
    rcases hEadj Z huv with h | h
    · simp [f, b, h]
    · simp [f, b, h] <;> omega
  have hfs : Function.Surjective f := by
    intro y
    cases hb : b
    · exact ⟨r + (u - y), by simp [f, hb]⟩
    · exact ⟨r + (y - u), by simp [f, hb]⟩
  have hadj {i j : ℤ} : (f j = f i + 1 ∨ f j = f i - 1) ↔ (j = i + 1 ∨ j = i - 1) := by
    cases hb : b <;> simp only [f, hb, Bool.false_eq_true, ↓reduceIte] <;> omega
  let B : Set ℤ := {i | f i ∈ Z.positions}
  have hB : ∀ ⦃i j l : ℤ⦄, i ∈ B → l ∈ B → i ≤ j → j ≤ l → j ∈ B := by
    intro i j l hi hl hij hjl
    change f i ∈ Z.positions at hi
    change f l ∈ Z.positions at hl
    change f j ∈ Z.positions
    cases hb : b
    · apply Z.convex hl hi <;> simp only [f, hb, Bool.false_eq_true, ↓reduceIte] <;> omega
    · apply Z.convex hi hl <;> simp only [f, hb, ↓reduceIte] <;> omega
  let H (i : ℤ) := R i (f i)
  let D (i j : ℤ) (c : Letter Q) := E Z (f i) (f j) c
  let L (i j : ℤ) := H i ∧ H j ∧ ∃ c, E W i j c ∧ D i j c
  have hLsym {i j : ℤ} (h : L i j) : L j i := by
    rcases h with ⟨hi, hj, c, he, hd⟩
    exact ⟨hj, hi, c.reverse, path_signed_reverse W he, path_signed_reverse Z hd⟩
  have hDadj {i j c} (h : D i j c) : j = i + 1 ∨ j = i - 1 := hadj.mp (hEadj Z h)
  have hLstep {i p n : ℤ} (h : L i p) (hne : n ≠ p) (hn : n = i + 1 ∨ n = i - 1)
      (hnmem : n ∈ W.positions ∨ n ∈ B) : L i n := by
    rcases h with ⟨hi, hp, c, he, hd⟩
    have hpa : p = i + 1 ∨ p = i - 1 := hEadj W he
    rcases hnmem with hm | hm
    · obtain ⟨d, hen⟩ := path_usable_edge W (hR hi).1 hm hn
      have hstep {i l : ℤ} {c : Letter Q} (hi : H i) (he : E W i l c) :
          ∃ q, D i q c ∧ H l ∧ q = l ∨ D i q c ∧ q ≠ l := by
        obtain ⟨j, hj, hE⟩ := hWZ hi he
        obtain ⟨q, rfl⟩ := hfs j
        by_cases h : q = l
        · subst q
          exact ⟨l, Or.inl ⟨hE, hj, rfl⟩⟩
        · exact ⟨q, Or.inr ⟨hE, h⟩⟩
      obtain ⟨hdn, hrn⟩ := line_pair_step (E W) D H hDadj (path_signed_neighbor_unique W k)
        (fun h h' => path_signed_label_unique Z h h') hstep hi hen he hd hne hn hpa
      exact ⟨hi, hrn, d, hen, hdn⟩
    · obtain ⟨d, hdn⟩ := path_usable_edge Z (hR hi).2.1 hm (hadj.mpr hn)
      have hstep {i l : ℤ} {c : Letter Q} (hi : H i) (he : D i l c) :
          ∃ q, E W i q c ∧ H l ∧ q = l ∨ E W i q c ∧ q ≠ l := by
        obtain ⟨q, hq, hE⟩ := hZW hi he
        by_cases h : q = l
        · subst q
          exact ⟨l, Or.inl ⟨hE, hq, rfl⟩⟩
        · exact ⟨q, Or.inr ⟨hE, h⟩⟩
      obtain ⟨hen, hrn⟩ := line_pair_step D (E W) H (hEadj W)
        (fun hj hl => by
          have h := path_signed_neighbor_unique Z k hj hl
          have : Function.Injective f := by
            intro x y hxy
            cases hb : b <;> simp only [f, hb, Bool.false_eq_true, ↓reduceIte] at hxy <;> omega
          exact this h)
        (path_signed_label_unique W) hstep hi hdn hd he hne hn hpa
      exact ⟨hi, hrn, d, hen, hdn⟩
  have hs : L r (r + 1) := by
    refine ⟨?_, ?_, c, Or.inl ⟨rfl, hrc⟩, ?_⟩
    · simpa only [H, h0] using hru
    · simpa only [H, h1] using hrv
    · simpa only [D, h0, h1] using huv
  obtain ⟨hc, hl⟩ := line_cover_from_pair W.positions B W.convex hB H L
    (fun h => ⟨h.1, h.2.1⟩) hLsym (fun h => ⟨(hR h).1, (hR h).2.1⟩) hLstep r hs
  have hv (i : ℤ) : W.vertexAt i = Z.vertexAt (f i) := by
    by_cases hm : i ∈ W.positions ∨ i ∈ B
    · exact (hR (hc i hm)).2.2
    · have hW : i ∉ W.positions := fun h => hm (Or.inl h)
      have hZ : f i ∉ Z.positions := fun h => hm (Or.inr h)
      simp [PathWord.vertexAt, hW, hZ]
  have hblank (X : PathWord Q) {i : ℤ} (h : ¬ (i ∈ X.positions ∧ i + 1 ∈ X.positions)) :
      X.letterAt i = none := by
    cases he : X.letterAt i with
    | none => rfl
    | some c =>
      obtain ⟨hi, hj, _⟩ := (path_letterAt_valid X).mp he
      exact (h ⟨hi, hj⟩).elim
  have hm (i : ℤ) : i ∈ W.positions ↔ i ∈ B :=
    ⟨fun h => (hR (hc i (Or.inl h))).2.1, fun h => (hR (hc i (Or.inr h))).1⟩
  cases hb : b
  · have hf (i : ℤ) : f i = (u + r) - i := by simp [f, hb]; omega
    right
    refine ⟨u + r, h0.symm.trans (hf _), h1.symm.trans (hf _), fun i => (hv i).trans (congrArg Z.vertexAt (hf i)), ?_⟩
    intro i
    have hfn : f (i + 1) = (u + r) - i - 1 := by rw [hf]; omega
    rw [← hfn]
    by_cases h : i ∈ W.positions ∧ i + 1 ∈ W.positions
    · obtain ⟨_, _, c, he, hd⟩ := hl i (Or.inl h.1) (Or.inl h.2)
      rcases he with ⟨_, he⟩ | ⟨he, _⟩
      · rcases hd with ⟨hd, _⟩ | ⟨_, hd⟩
        · change f (i + 1) = f i + 1 at hd
          rw [hfn, hf i] at hd
          omega
        · rw [he, Option.map_some, hd]
      · omega
    · rw [hblank W h, Option.map_none]
      symm
      apply hblank Z
      intro hz
      apply h
      have hff : f (i + 1) + 1 = f i := by rw [hf i, hfn]; omega
      exact ⟨(hm i).mpr (show f i ∈ Z.positions from hff ▸ hz.2), (hm (i + 1)).mpr hz.1⟩
  · have hf (i : ℤ) : f i = i + (u - r) := by simp [f, hb]; omega
    left
    refine ⟨u - r, h0.symm.trans (hf _), h1.symm.trans (hf _), fun i => (hv i).trans (congrArg Z.vertexAt (hf i)), ?_⟩
    intro i
    rw [← hf]
    by_cases h : i ∈ W.positions ∧ i + 1 ∈ W.positions
    · obtain ⟨_, _, c, he, hd⟩ := hl i (Or.inl h.1) (Or.inl h.2)
      rcases he with ⟨_, he⟩ | ⟨he, _⟩
      · rcases hd with ⟨_, hd⟩ | ⟨hd, _⟩
        · exact he.trans hd.symm
        · change f i = f (i + 1) + 1 at hd
          rw [hf i, hf (i + 1)] at hd
          omega
      · omega
    · rw [hblank W h]
      symm
      apply hblank Z
      intro hz
      apply h
      have hff : f i + 1 = f (i + 1) := by rw [hf, hf]; omega
      exact ⟨(hm i).mpr hz.1, (hm (i + 1)).mpr (show f (i + 1) ∈ Z.positions from hff ▸ hz.2)⟩

private theorem cycle_directed_right (W : CycleWord Q) (B : LaurentSpace k) (a : Q.Arrow)
    {i j l : Fin W.length} (hj : (W.occurrences B).directed a i j)
    (hl : (W.occurrences B).directed a i l) : j = l := by
  change (W.letter i = ⟨a, true⟩ ∧ j = W.next i) ∨
    (W.letter j = ⟨a, false⟩ ∧ i = W.next j) at hj
  change (W.letter i = ⟨a, true⟩ ∧ l = W.next i) ∨
    (W.letter l = ⟨a, false⟩ ∧ i = W.next l) at hl
  rcases hj with ⟨hif, hji⟩ | ⟨hjb, hij⟩ <;> rcases hl with ⟨hif', hli⟩ | ⟨hlb, hil⟩
  · exact hji.trans hli.symm
  · subst i
    have h : (W.letter l).Follows (W.letter (W.next l)) := W.follows l
    rw [hlb, hif] at h
    exact (h.2.1 rfl).elim
  · subst i
    have h : (W.letter j).Follows (W.letter (W.next j)) := W.follows j
    rw [hjb, hif'] at h
    exact (h.2.1 rfl).elim
  · exact add_right_cancel (show W.next j = W.next l from hij.symm.trans hil)

private theorem cycle_directed_left (W : CycleWord Q) (B : LaurentSpace k) (a : Q.Arrow)
    {i j l : Fin W.length} (hi : (W.occurrences B).directed a i j)
    (hl : (W.occurrences B).directed a l j) : i = l := by
  change (W.letter i = ⟨a, true⟩ ∧ j = W.next i) ∨
    (W.letter j = ⟨a, false⟩ ∧ i = W.next j) at hi
  change (W.letter l = ⟨a, true⟩ ∧ j = W.next l) ∨
    (W.letter j = ⟨a, false⟩ ∧ l = W.next j) at hl
  rcases hi with ⟨hif, hji⟩ | ⟨hjb, hij⟩ <;> rcases hl with ⟨hlf, hjl⟩ | ⟨hjb', hlj⟩
  · exact add_right_cancel (show W.next i = W.next l from hji.symm.trans hjl)
  · subst j
    have h : (W.letter i).Follows (W.letter (W.next i)) := W.follows i
    rw [hif, hjb'] at h
    exact (h.2.1 rfl).elim
  · subst j
    have h : (W.letter l).Follows (W.letter (W.next l)) := W.follows l
    rw [hlf, hjb] at h
    exact (h.2.1 rfl).elim
  · exact hij.trans hlj.symm

private theorem cycle_coefficient_bijective (W : CycleWord Q) (B : LaurentSpace k)
    (a : Q.Arrow) (i j : Fin W.length) :
    Function.Bijective ((W.occurrences B).coefficient a i j) := by
  change Function.Bijective (⇑(if W.letter i = ⟨a, true⟩ ∧ j = W.next i ∧ i.val + 1 = W.length
    then B.monodromy.toLinearMap else if W.letter j = ⟨a, false⟩ ∧ i = W.next j ∧ j.val + 1 = W.length
    then B.monodromy.symm.toLinearMap else LinearMap.id))
  split_ifs
  · exact B.monodromy.bijective
  · exact B.monodromy.symm.bijective
  · exact Function.bijective_id

private theorem cycle_directed_vertices (W : CycleWord Q) (A : LaurentSpace k)
    {a : Q.Arrow} {i j : Fin W.length} (h : (W.occurrences A).directed a i j) :
    W.vertex i = Q.source a ∧ W.vertex j = Q.target a := by
  change (W.letter i = ⟨a, true⟩ ∧ j = W.next i) ∨
    (W.letter j = ⟨a, false⟩ ∧ i = W.next j) at h
  rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · exact ⟨(W.start_eq i).symm.trans (congrArg Letter.start h),
      (W.finish_eq i).symm.trans (congrArg Letter.finish h)⟩
  · exact ⟨(W.finish_eq j).symm.trans (congrArg Letter.finish h),
      (W.start_eq j).symm.trans (congrArg Letter.start h)⟩

private theorem cycle_block_natural :
  let cycle_block : ∀ (W Z : CycleWord Q)
      (A B : LaurentSpace k)
      (_F : Map (W.rep A)
      (Z.rep B))
      (v : Q.Vertex)
      (_i : (W.occurrences A).Fiber v)
      (_j : (Z.occurrences B).Fiber v), A.space →ₗ[k] B.space :=
    fun _W _Z _A _B F v i j => (Finsupp.lapply j).comp ((F.app v).hom.comp (Finsupp.lsingle i))
  ∀ (W Z : CycleWord Q) (A B : LaurentSpace k)
      (F : Map (W.rep A) (Z.rep B)) (a : Q.Arrow)
      (i : (W.occurrences A).Fiber (Q.source a)) (j : (W.occurrences A).Fiber (Q.target a))
      (p : (Z.occurrences B).Fiber (Q.source a)) (q : (Z.occurrences B).Fiber (Q.target a))
      (hij : (W.occurrences A).directed a i.val j.val) (hpq : (Z.occurrences B).directed a p.val q.val)
      (x : A.space),
    cycle_block W Z A B F (Q.target a) j q ((W.occurrences A).coefficient a i.val j.val x) =
        (Z.occurrences B).coefficient a p.val q.val (cycle_block W Z A B F (Q.source a) i p x) := by
  intro cycle_block W Z A B F a i j p q hij hpq x
  let O := W.occurrences A
  let P := Z.occurrences B
  have h := congrArg (fun f : O.obj (Q.source a) ⟶ P.obj (Q.target a) =>
    Finsupp.toFun (f.hom (Finsupp.single i x)) q) (F.comm a)
  change Finsupp.toFun ((F.app (Q.target a)).hom ((O.map a).hom (Finsupp.single i x))) q =
    Finsupp.toFun ((P.map a).hom ((F.app (Q.source a)).hom (Finsupp.single i x))) q at h
  exact ((congrArg (fun y => Finsupp.toFun ((F.app (Q.target a)).hom y) q)
    (occurrences_single_hit O a i j x hij (fun l hl => Subtype.ext (cycle_directed_right W A a hl hij)))).symm.trans h).trans
    (occurrences_eval_hit P a p q _ hpq (fun l hl => Subtype.ext (cycle_directed_right Z B a hl hpq))
      (fun l hl => Subtype.ext (cycle_directed_left Z B a hl hpq)))

private theorem cycle_signed_step (W Z : CycleWord Q) (A B : LaurentSpace k)
    (R : Fin W.length → Fin Z.length → Prop)
    (ho : ∀ a i j i', R i j → (W.occurrences A).directed a i i' →
      ∃ j', (Z.occurrences B).directed a j j' ∧ R i' j')
    (hi : ∀ a i j i', R i j → (W.occurrences A).directed a i' i →
      ∃ j', (Z.occurrences B).directed a j' j ∧ R i' j')
    (i : Fin W.length) (j : Fin Z.length) (hr : R i j) :
    (W.letter i = Z.letter j ∧ R (W.next i) (Z.next j)) ∨
    ∃ p, j = Z.next p ∧ (W.letter i).reverse = Z.letter p ∧ R (W.next i) p := by
  cases h : (W.letter i).forward
  · have h' : W.letter i = ⟨(W.letter i).arrow, false⟩ := congrArg (Letter.mk (W.letter i).arrow) h
    obtain ⟨j', hj', hr'⟩ := hi (W.letter i).arrow i j (W.next i) hr (Or.inr ⟨h', rfl⟩)
    change (Z.letter j' = ⟨(W.letter i).arrow, true⟩ ∧ j = Z.next j') ∨
      (Z.letter j = ⟨(W.letter i).arrow, false⟩ ∧ j' = Z.next j) at hj'
    rcases hj' with ⟨hl, hnext⟩ | ⟨hl, rfl⟩
    · exact Or.inr ⟨j', hnext, (congrArg Letter.reverse h').trans hl.symm, hr'⟩
    · exact Or.inl ⟨h'.trans hl.symm, hr'⟩
  · have h' : W.letter i = ⟨(W.letter i).arrow, true⟩ := congrArg (Letter.mk (W.letter i).arrow) h
    obtain ⟨j', hj', hr'⟩ := ho (W.letter i).arrow i j (W.next i) hr (Or.inl ⟨h', rfl⟩)
    change (Z.letter j = ⟨(W.letter i).arrow, true⟩ ∧ j' = Z.next j) ∨
      (Z.letter j' = ⟨(W.letter i).arrow, false⟩ ∧ j = Z.next j') at hj'
    rcases hj' with ⟨hl, rfl⟩ | ⟨hl, hnext⟩
    · exact Or.inl ⟨h'.trans hl.symm, hr'⟩
    · exact Or.inr ⟨j', hnext, (congrArg Letter.reverse h').trans hl.symm, hr'⟩

private theorem letter_reverse_reverse (c : Letter Q) : c.reverse.reverse = c := by
  rcases c with ⟨a, b⟩
  cases b <;> rfl

private theorem cycle_index_val (W : CycleWord Q) (i : Fin W.length) : @Fin.ofNat W.length ⟨Nat.ne_of_gt W.positive⟩ i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

private theorem cycle_index_add (W : CycleWord Q) (m n : ℕ) :
    @Fin.ofNat W.length ⟨Nat.ne_of_gt W.positive⟩ (m + n) = @Fin.ofNat W.length ⟨Nat.ne_of_gt W.positive⟩ m + @Fin.ofNat W.length ⟨Nat.ne_of_gt W.positive⟩ n := by
  apply Fin.ext
  exact Nat.add_mod m n W.length

private theorem cycle_index_add_period (W : CycleWord Q) (n : ℕ) :
    @Fin.ofNat W.length ⟨Nat.ne_of_gt W.positive⟩ (n + W.length) = @Fin.ofNat W.length ⟨Nat.ne_of_gt W.positive⟩ n := by
  apply Fin.ext
  exact Nat.add_mod_right n W.length

private theorem cycle_index_succ (W : CycleWord Q) (n : ℕ) :
    @Fin.ofNat W.length ⟨Nat.ne_of_gt W.positive⟩ (n + 1) = W.next (@Fin.ofNat W.length ⟨Nat.ne_of_gt W.positive⟩ n) := cycle_index_add W n 1

private theorem cycle_forward_trace (W Z : CycleWord Q)
    (R : Fin W.length → Fin Z.length → Prop)
    (hstep : ∀ i j, R i j →
      (W.letter i = Z.letter j ∧ R (W.next i) (Z.next j)) ∨
      ∃ p, j = Z.next p ∧ (W.letter i).reverse = Z.letter p ∧ R (W.next i) p)
    (i : Fin W.length) (j : Fin Z.length) (hij : R i j)
    (hl : W.letter i = Z.letter j) :
    R (W.next i) (Z.next j) ∧ W.letter (W.next i) = Z.letter (Z.next j) := by
  have hr : R (W.next i) (Z.next j) := by
    rcases hstep i j hij with hh | ⟨p, hp, hrev, _⟩
    · exact hh.2
    · have hm : (Z.letter p).Follows (Z.letter j) := hp ▸ Z.follows p
      have he := congrArg Letter.reverse hrev
      rw [letter_reverse_reverse, hl] at he
      exact (hm.2.1 he).elim
  refine ⟨hr, ?_⟩
  rcases hstep _ _ hr with h | ⟨p, hp, hrev, _⟩
  · exact h.1
  · have he : j = p := add_right_cancel hp
    subst p
    have he := congrArg Letter.reverse hrev
    rw [letter_reverse_reverse, ← hl] at he
    exact ((W.follows i).2.1 he).elim

private theorem cycle_reverse_trace (W Z : CycleWord Q)
    (R : Fin W.length → Fin Z.length → Prop)
    (hstep : ∀ i j, R i j →
      (W.letter i = Z.letter j ∧ R (W.next i) (Z.next j)) ∨
      ∃ p, j = Z.next p ∧ (W.letter i).reverse = Z.letter p ∧ R (W.next i) p)
    (i : Fin W.length) (p q : Fin Z.length) (hij : R i (Z.next p))
    (hl : (W.letter i).reverse = Z.letter p) (hq : p = Z.next q) :
    R (W.next i) p ∧ (W.letter (W.next i)).reverse = Z.letter q := by
  have hr : R (W.next i) p := by
    rcases hstep i (Z.next p) hij with h | ⟨p', hp', _, h⟩
    · exact ((Z.follows p).2.1 (h.1.symm.trans (by rw [← hl, letter_reverse_reverse]))).elim
    · exact (show p = p' from add_right_cancel hp') ▸ h
  refine ⟨hr, ?_⟩
  rcases hstep _ _ hr with h | ⟨p', hp', hrev, _⟩
  · exact ((W.follows i).2.1 (h.1.trans hl.symm)).elim
  · have hh : p' = q := add_right_cancel (hp'.symm.trans hq)
    exact hrev.trans (congrArg Z.letter hh)

private theorem cycle_coef_pos :
  let cycle_transport : ∀ (W : CycleWord Q)
      (A : LaurentSpace k)
      (_i : Fin W.length), A.space ≃ₗ[k] A.space :=
    fun W A i => if i.val + 1 = W.length then A.monodromy else LinearEquiv.refl k A.space
  ∀ (W : CycleWord Q) (A : LaurentSpace k) (a : Q.Arrow)
      (i : Fin W.length) (h : W.letter i = ⟨a, true⟩),
    (W.occurrences A).coefficient a i (W.next i) = (cycle_transport W A i).toLinearMap := by
  intro cycle_transport W A a i h
  have hn : W.letter (W.next i) ≠ ⟨a, false⟩ := by
    intro he
    have hf := W.follows i
    change (W.letter i).Follows (W.letter (W.next i)) at hf
    rw [h, he] at hf
    exact hf.2.1 rfl
  change (if W.letter i = ⟨a, true⟩ ∧ W.next i = W.next i ∧ i.val + 1 = W.length then
    A.monodromy.toLinearMap else if W.letter (W.next i) = ⟨a, false⟩ ∧
    i = W.next (W.next i) ∧ (W.next i).val + 1 = W.length then A.monodromy.symm.toLinearMap else LinearMap.id) = _
  by_cases hh : i.val + 1 = W.length <;> simp [cycle_transport, h, hn, hh]

private theorem cycle_coef_neg :
  let cycle_transport : ∀ (W : CycleWord Q)
      (A : LaurentSpace k)
      (_i : Fin W.length), A.space ≃ₗ[k] A.space :=
    fun W A i => if i.val + 1 = W.length then A.monodromy else LinearEquiv.refl k A.space
  ∀ (W : CycleWord Q) (A : LaurentSpace k) (a : Q.Arrow)
      (i : Fin W.length) (h : W.letter i = ⟨a, false⟩),
    (W.occurrences A).coefficient a (W.next i) i = (cycle_transport W A i).symm.toLinearMap := by
  intro cycle_transport W A a i h
  have hn : W.letter (W.next i) ≠ ⟨a, true⟩ := by
    intro he
    have hf := W.follows i
    change (W.letter i).Follows (W.letter (W.next i)) at hf
    rw [h, he] at hf
    exact hf.2.1 rfl
  change (if W.letter (W.next i) = ⟨a, true⟩ ∧ i = W.next (W.next i) ∧
    (W.next i).val + 1 = W.length then A.monodromy.toLinearMap else if W.letter i = ⟨a, false⟩ ∧
    W.next i = W.next i ∧ i.val + 1 = W.length then A.monodromy.symm.toLinearMap else LinearMap.id) = _
  by_cases hh : i.val + 1 = W.length <;> simp [cycle_transport, h, hn, hh]

private theorem cycle_next_val (W : CycleWord Q) (i : Fin W.length) :
    (W.next i).val = if i.val + 1 = W.length then 0 else i.val + 1 := by
  have h := congrArg Fin.val (cycle_index_succ W i.val)
  rw [cycle_index_val] at h
  refine h.symm.trans ?_
  change (i.val + 1) % W.length = _
  split
  · rename_i he
    rw [he, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by have := i.isLt; omega)

private theorem letter_ne_reverse (c : Letter Q) : c.reverse ≠ c := by
  intro h
  have hb := congrArg Letter.forward h
  rcases c with ⟨a, b⟩
  cases b <;> contradiction

private theorem cycle_no_reflection (W : CycleWord Q) (s : Fin W.length) :
    ¬ ∀ i, (W.letter i).reverse = W.letter (s - i) := by
  intro h
  let m := s.val / 2
  have hm : m < W.length := by have := s.isLt; dsimp [m]; omega
  let i : Fin W.length := ⟨m, hm⟩
  have hi : (s - i).val = s.val - m := by
    change ((W.length - m) + s.val) % W.length = s.val - m
    have hh : W.length - m + s.val = (s.val - m) + W.length := by
      have := s.isLt
      dsimp [m]
      omega
    rw [hh, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by have := s.isLt; omega)
  have hc : s.val - m = m ∨ s.val - m = m + 1 := by dsimp [m]; omega
  rcases hc with hh | hh
  · have hEq : s - i = i := Fin.ext (hi.trans hh)
    exact letter_ne_reverse (W.letter i) ((h i).trans (congrArg W.letter hEq))
  · have he : s - i = W.next i := by
      apply Fin.ext
      rw [hi, hh, cycle_next_val]
      have hh' : i.val + 1 ≠ W.length := by
        change m + 1 ≠ W.length
        have := s.isLt
        omega
      rw [ite_eq_right hh']
    exact (W.follows i).2.1 ((h i).trans (congrArg W.letter he)).symm

private theorem cycle_diagonal_at :
  let cycle_block : ∀ (W Z : CycleWord Q)
      (A B : LaurentSpace k)
      (_F : Map (W.rep A)
      (Z.rep B))
      (v : Q.Vertex)
      (_i : (W.occurrences A).Fiber v)
      (_j : (Z.occurrences B).Fiber v), A.space →ₗ[k] B.space :=
    fun _W _Z _A _B F v i j => (Finsupp.lapply j).comp ((F.app v).hom.comp (Finsupp.lsingle i))
  let cycle_diagonal : ∀ (W : CycleWord Q)
      (A B : LaurentSpace k)
      (_F : Map (W.rep A)
      (W.rep B))
      (_i : Fin W.length), A.space →ₗ[k] B.space :=
    fun W A B F i => cycle_block W W A B F (W.vertex i) ⟨i, rfl⟩ ⟨i, rfl⟩
  ∀ (W : CycleWord Q) (A B : LaurentSpace k)
      (F : Map (W.rep A) (W.rep B)) (v : Q.Vertex) (i : Fin W.length) (h : W.vertex i = v),
    cycle_diagonal W A B F i = cycle_block W W A B F v ⟨i, h⟩ ⟨i, h⟩ := by
  intro cycle_block cycle_diagonal W A B F v i h
  subst v
  rfl

private theorem cycle_diagonal_natural :
  let cycle_block : ∀ (W Z : CycleWord Q)
      (A B : LaurentSpace k)
      (_F : Map (W.rep A)
      (Z.rep B))
      (v : Q.Vertex)
      (_i : (W.occurrences A).Fiber v)
      (_j : (Z.occurrences B).Fiber v), A.space →ₗ[k] B.space :=
    fun _W _Z _A _B F v i j => (Finsupp.lapply j).comp ((F.app v).hom.comp (Finsupp.lsingle i))
  let cycle_transport : ∀ (W : CycleWord Q)
      (A : LaurentSpace k)
      (_i : Fin W.length), A.space ≃ₗ[k] A.space :=
    fun W A i => if i.val + 1 = W.length then A.monodromy else LinearEquiv.refl k A.space
  let cycle_diagonal : ∀ (W : CycleWord Q)
      (A B : LaurentSpace k)
      (_F : Map (W.rep A)
      (W.rep B))
      (_i : Fin W.length), A.space →ₗ[k] B.space :=
    fun W A B F i => cycle_block W W A B F (W.vertex i) ⟨i, rfl⟩ ⟨i, rfl⟩
  ∀ (W : CycleWord Q) (A B : LaurentSpace k)
      (F : Map (W.rep A) (W.rep B)) (i : Fin W.length) (x : A.space),
    cycle_diagonal W A B F (W.next i) (cycle_transport W A i x) =
        cycle_transport W B i (cycle_diagonal W A B F i x) := by
  intro cycle_block cycle_transport cycle_diagonal W A B F i x
  let a := (W.letter i).arrow
  cases hb : (W.letter i).forward
  · have hl : W.letter i = ⟨a, false⟩ := congrArg (Letter.mk a) hb
    have hi : W.vertex i = Q.target a := (W.start_eq i).symm.trans (congrArg Letter.start hl)
    have hj : W.vertex (W.next i) = Q.source a := (W.finish_eq i).symm.trans (congrArg Letter.finish hl)
    have h := cycle_block_natural W W A B F a ⟨W.next i, hj⟩ ⟨i, hi⟩
      ⟨W.next i, hj⟩ ⟨i, hi⟩ (Or.inr ⟨hl, rfl⟩) (Or.inr ⟨hl, rfl⟩) (cycle_transport W A i x)
    simp only [cycle_coef_neg W A a i hl, cycle_coef_neg W B a i hl, ← cycle_diagonal_at] at h
    change cycle_diagonal W A B F i ((cycle_transport W A i).symm (cycle_transport W A i x)) =
      (cycle_transport W B i).symm (cycle_diagonal W A B F (W.next i) (cycle_transport W A i x)) at h
    rw [LinearEquiv.symm_apply_apply] at h
    exact ((cycle_transport W B i).apply_symm_apply _).symm.trans
      (congrArg (cycle_transport W B i) h.symm)
  · have hl : W.letter i = ⟨a, true⟩ := congrArg (Letter.mk a) hb
    have hi : W.vertex i = Q.source a := (W.start_eq i).symm.trans (congrArg Letter.start hl)
    have hj : W.vertex (W.next i) = Q.target a := (W.finish_eq i).symm.trans (congrArg Letter.finish hl)
    have h := cycle_block_natural W W A B F a ⟨i, hi⟩ ⟨W.next i, hj⟩
      ⟨i, hi⟩ ⟨W.next i, hj⟩ (Or.inl ⟨hl, rfl⟩) (Or.inl ⟨hl, rfl⟩) x
    simp only [cycle_coef_pos W A a i hl, cycle_coef_pos W B a i hl, ← cycle_diagonal_at] at h
    exact h

private theorem cycle_diagonal_intertwines :
  let cycle_block : ∀ (W Z : CycleWord Q)
      (A B : LaurentSpace k)
      (_F : Map (W.rep A)
      (Z.rep B))
      (v : Q.Vertex)
      (_i : (W.occurrences A).Fiber v)
      (_j : (Z.occurrences B).Fiber v), A.space →ₗ[k] B.space :=
    fun _W _Z _A _B F v i j => (Finsupp.lapply j).comp ((F.app v).hom.comp (Finsupp.lsingle i))
  let cycle_transport : ∀ (W : CycleWord Q)
      (A : LaurentSpace k)
      (_i : Fin W.length), A.space ≃ₗ[k] A.space :=
    fun W A i => if i.val + 1 = W.length then A.monodromy else LinearEquiv.refl k A.space
  let cycle_diagonal : ∀ (W : CycleWord Q)
      (A B : LaurentSpace k)
      (_F : Map (W.rep A)
      (W.rep B))
      (_i : Fin W.length), A.space →ₗ[k] B.space :=
    fun W A B F i => cycle_block W W A B F (W.vertex i) ⟨i, rfl⟩ ⟨i, rfl⟩
  ∀ (W : CycleWord Q) (A B : LaurentSpace k)
      (F : Map (W.rep A) (W.rep B)) (x : A.space),
    cycle_diagonal W A B F (@Fin.ofNat W.length ⟨Nat.ne_of_gt W.positive⟩ 0) (A.monodromy x) =
        B.monodromy (cycle_diagonal W A B F (@Fin.ofNat W.length ⟨Nat.ne_of_gt W.positive⟩ 0) x) := by
  intro cycle_block cycle_transport cycle_diagonal W A B F x
  have hconst (n : ℕ) (hn : n < W.length) : cycle_diagonal W A B F (@Fin.ofNat W.length ⟨Nat.ne_of_gt W.positive⟩ n) =
      cycle_diagonal W A B F (@Fin.ofNat W.length ⟨Nat.ne_of_gt W.positive⟩ 0) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [cycle_index_succ]
      refine Eq.trans (LinearMap.ext fun y => ?_) (ih (by omega))
      have hns : (@Fin.ofNat W.length ⟨Nat.ne_of_gt W.positive⟩ n).val + 1 ≠ W.length := by
        change n % W.length + 1 ≠ W.length
        rw [Nat.mod_eq_of_lt (show n < W.length by omega)]
        omega
      simpa only [cycle_transport, ite_eq_right hns, LinearEquiv.refl_apply] using
        cycle_diagonal_natural W A B F (@Fin.ofNat W.length ⟨Nat.ne_of_gt W.positive⟩ n) y
  let n := W.length - 1
  have hn : n < W.length := by have := W.positive; dsimp only [n]; omega
  have hs : (@Fin.ofNat W.length ⟨Nat.ne_of_gt W.positive⟩ n).val + 1 = W.length := by
    change n % W.length + 1 = W.length
    rw [Nat.mod_eq_of_lt hn]
    dsimp only [n]
    omega
  have hnext : W.next (@Fin.ofNat W.length ⟨Nat.ne_of_gt W.positive⟩ n) = @Fin.ofNat W.length ⟨Nat.ne_of_gt W.positive⟩ 0 := by
    rw [← cycle_index_succ, show n + 1 = 0 + W.length by dsimp only [n]; omega, cycle_index_add_period]
  have he := cycle_diagonal_natural W A B F (@Fin.ofNat W.length ⟨Nat.ne_of_gt W.positive⟩ n) x
  change cycle_diagonal W A B F (W.next (@Fin.ofNat W.length ⟨Nat.ne_of_gt W.positive⟩ n)) (cycle_transport W A (@Fin.ofNat W.length ⟨Nat.ne_of_gt W.positive⟩ n) x) =
    cycle_transport W B (@Fin.ofNat W.length ⟨Nat.ne_of_gt W.positive⟩ n) (cycle_diagonal W A B F (@Fin.ofNat W.length ⟨Nat.ne_of_gt W.positive⟩ n) x) at he
  rw [hnext, hconst n hn] at he
  simpa only [cycle_transport, ite_eq_left hs] using he

private theorem rep_indecomposable_of_idempotents (M : Q.Rep k) (hn : ¬ M.IsZero)
    (hM : ∀ F : Map M M, (∀ v, F.app v ≫ F.app v = F.app v) →
      (∀ v, F.app v = 0) ∨ (∀ v, F.app v = 𝟙 _)) : M.Indecomposable := by
  refine ⟨hn, ?_⟩
  intro A B he
  obtain ⟨e⟩ := he
  let D (i : Bool) := if i then A else B
  let N := sum D
  let J (v : Q.Vertex) (i : Bool) : (D i).obj v ⟶ N.obj v := Sigma.ι (fun j => (D j).obj v) i
  let P (v : Q.Vertex) : N.obj v ⟶ N.obj v := Sigma.desc fun i => if i then J v i else 0
  have hP (v : Q.Vertex) (i : Bool) : J v i ≫ P v = if i then J v i else 0 := Sigma.ι_comp_desc _ _
  have hN (a : Q.Arrow) (i : Bool) : J (Q.source a) i ≫ N.map a =
      (D i).map a ≫ J (Q.target a) i := Sigma.ι_comp_desc _ _
  have hp (v : Q.Vertex) : P v ≫ P v = P v := by
    apply Sigma.hom_ext
    intro i
    change J v i ≫ (P v ≫ P v) = J v i ≫ P v
    rw [← Category.assoc, hP v i]
    cases i
    · exact zero_comp
    · exact hP v true
  have hc (a : Q.Arrow) : N.map a ≫ P (Q.target a) = P (Q.source a) ≫ N.map a := by
    apply Sigma.hom_ext
    intro i
    change J (Q.source a) i ≫ (N.map a ≫ P (Q.target a)) =
      J (Q.source a) i ≫ (P (Q.source a) ≫ N.map a)
    calc
      _ = (J (Q.source a) i ≫ N.map a) ≫ P (Q.target a) := (Category.assoc _ _ _).symm
      _ = (D i).map a ≫ (J (Q.target a) i ≫ P (Q.target a)) := by rw [hN a i, Category.assoc]
      _ = (J (Q.source a) i ≫ P (Q.source a)) ≫ N.map a := by
        rw [hP (Q.target a) i, hP (Q.source a) i]
        cases i
        · exact comp_zero.trans zero_comp.symm
        · exact (hN a true).symm
      _ = _ := Category.assoc _ _ _
  let inst (v : Q.Vertex) : IsIso (e.toMap.app v) := e.isIso v
  have hg (a : Q.Arrow) : N.map a ≫ inv (e.toMap.app (Q.target a)) =
      inv (e.toMap.app (Q.source a)) ≫ M.map a := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun x => iso_inv_transfer M N e a x
  let F : Map M M := ⟨fun v => e.toMap.app v ≫ P v ≫ inv (e.toMap.app v), by
    intro a
    have he' : M.map a ≫ e.toMap.app (Q.target a) = e.toMap.app (Q.source a) ≫ N.map a := e.comm a
    calc
      _ = (M.map a ≫ e.toMap.app (Q.target a)) ≫ P (Q.target a) ≫ inv (e.toMap.app (Q.target a)) :=
        (Category.assoc _ _ _).symm
      _ = e.toMap.app (Q.source a) ≫ (N.map a ≫ P (Q.target a)) ≫ inv (e.toMap.app (Q.target a)) := by
        rw [he']; simp only [Category.assoc]
      _ = _ := by rw [hc]; simp only [Category.assoc, hg]⟩
  have hF (v : Q.Vertex) : F.app v ≫ F.app v = F.app v := by
    change (e.toMap.app v ≫ P v ≫ inv (e.toMap.app v)) ≫
      (e.toMap.app v ≫ P v ≫ inv (e.toMap.app v)) = e.toMap.app v ≫ P v ≫ inv (e.toMap.app v)
    simp only [Category.assoc, IsIso.inv_hom_id_assoc, ← Category.assoc (P v) (P v), hp]
  have heP (v : Q.Vertex) : inv (e.toMap.app v) ≫ F.app v ≫ e.toMap.app v = P v := by
    change inv (e.toMap.app v) ≫ (e.toMap.app v ≫ P v ≫ inv (e.toMap.app v)) ≫ e.toMap.app v = _
    simp only [Category.assoc, IsIso.inv_hom_id_assoc, IsIso.inv_hom_id, Category.comp_id]
  have hz (X : Q.Rep k) (v : Q.Vertex) (h : (𝟙 (X.obj v) : X.obj v ⟶ X.obj v) = 0) :
      Subsingleton (X.obj v) := by
    refine ⟨fun x y => ?_⟩
    have hx (x : X.obj v) : x = 0 := congrArg (fun f : X.obj v ⟶ X.obj v => f.hom x) h
    exact (hx x).trans (hx y).symm
  have hj (v : Q.Vertex) (i : Bool) (h : J v i = 0) : Subsingleton ((D i).obj v) := by
    let p : N.obj v ⟶ (D i).obj v := Sigma.desc fun j => if h : j = i then
      eqToHom (congrArg (fun l => (D l).obj v) h) else 0
    have hcomp : J v i ≫ p = 𝟙 _ := by
      change Sigma.ι _ i ≫ Sigma.desc _ = _
      rw [Sigma.ι_comp_desc]
      simp
    exact hz (D i) v (hcomp.symm.trans (by rw [h, zero_comp]))
  rcases hM F hF with h | h
  · left
    intro v
    have hzP : P v = 0 := (heP v).symm.trans (by rw [h, zero_comp, comp_zero])
    have hJ : J v true = 0 := (hP v true).symm.trans ((congrArg (J v true ≫ ·) hzP).trans comp_zero)
    exact hj v true hJ
  · right
    intro v
    have hiP : P v = 𝟙 _ := (heP v).symm.trans (by rw [h, Category.id_comp, IsIso.inv_hom_id])
    have hJ : J v false = 0 := (Category.comp_id _).symm.trans
      ((congrArg (J v false ≫ ·) hiP.symm).trans (hP v false))
    exact hj v false hJ

private theorem finite_relation_source {α : Type} (R : α → α → Prop)
    (ht : ∀ {i j l}, R i j → R j l → R i l) (ha : ∀ {i j}, R i j → R j i → i = j)
    (s : Finset α) (hs : s.Nonempty) : ∃ j ∈ s, ∀ i ∈ s, i ≠ j → ¬ R i j := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | insert a s has ih =>
    by_cases hns : s.Nonempty
    · obtain ⟨b, hb, hm⟩ := ih hns
      by_cases hab : R a b
      · refine ⟨a, Finset.mem_insert_self a s, ?_⟩
        intro i hi hne hia
        have his : i ∈ s := (Finset.mem_insert.mp hi).resolve_left hne
        by_cases hib : i = b
        · subst i
          exact has (ha hab hia ▸ hb)
        · exact hm i his hib (ht hia hab)
      · refine ⟨b, Finset.mem_insert_of_mem hb, ?_⟩
        intro i hi hne h
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact hab h
        · exact hm i hi hne h
    · refine ⟨a, Finset.mem_insert_self a s, ?_⟩
      intro i hi hne _
      exact hns ⟨i, (Finset.mem_insert.mp hi).resolve_left hne⟩

private theorem finsupp_diag_idempotent {ι V : Type} [AddCommGroup V] [Module k V]
    (L : (ι →₀ V) →ₗ[k] (ι →₀ V)) (hL : ∀ x, L (L x) = L x)
    (hanti : ∀ i j x y, (L (Finsupp.single i x)) j ≠ 0 → (L (Finsupp.single j y)) i ≠ 0 → i = j)
    (i : ι) (x : V) : (L (Finsupp.single i ((L (Finsupp.single i x)) i))) i = (L (Finsupp.single i x)) i := by
  let p := L (Finsupp.single i x)
  let g : (ι →₀ V) →ₗ[k] V := (Finsupp.lapply i).comp L
  change g (Finsupp.single i (p i)) = p i
  have hs (j : ι) (hj : j ≠ i) : g (Finsupp.single j (p j)) = 0 := by
    by_contra h
    have hp : p j ≠ 0 := by
      intro hz
      exact h (by rw [hz, Finsupp.single_zero, map_zero])
    exact hj (hanti i j x (p j) hp h).symm
  calc
    g (Finsupp.single i (p i)) = ∑ j ∈ p.support, g (Finsupp.single j (p j)) := by
      symm
      apply Finset.sum_eq_single i (fun j _ hj => hs j hj)
      intro hi
      have hz := Finsupp.notMem_support_iff.mp hi
      rw [hz, Finsupp.single_zero, map_zero]
    _ = g (∑ j ∈ p.support, Finsupp.single j (p j)) := (map_sum g _ _).symm
    _ = g p := congrArg g p.sum_single
    _ = p i := congrArg (fun y : ι →₀ V => y i) (hL (Finsupp.single i x))

private theorem finsupp_idempotent_of_diagonal {ι V : Type} [AddCommGroup V] [Module k V]
    (L : (ι →₀ V) →ₗ[k] (ι →₀ V)) (hL : ∀ x, L (L x) = L x)
    (R : ι → ι → Prop) (ht : ∀ {i j l}, R i j → R j l → R i l)
    (ha : ∀ {i j}, R i j → R j i → i = j)
    (hs : ∀ i j x, (L (Finsupp.single i x)) j ≠ 0 → R i j) :
    ((∀ i x, (L (Finsupp.single i x)) i = 0) → L = 0) ∧
    ((∀ i x, (L (Finsupp.single i x)) i = x) → L = LinearMap.id) := by
  have hp (x : ι →₀ V) (hx : x ≠ 0) : ∃ j, x j ≠ 0 ∧ (L x) j = (L (Finsupp.single j (x j))) j := by
    have hn : x.support.Nonempty := Finsupp.support_nonempty_iff.mpr hx
    obtain ⟨j, hj, hm⟩ := finite_relation_source R ht ha x.support hn
    let g : (ι →₀ V) →ₗ[k] V := (Finsupp.lapply j).comp L
    refine ⟨j, Finsupp.mem_support_iff.mp hj, ?_⟩
    change g x = g (Finsupp.single j (x j))
    calc
      g x = g (∑ i ∈ x.support, Finsupp.single i (x i)) := congrArg g x.sum_single.symm
      _ = ∑ i ∈ x.support, g (Finsupp.single i (x i)) := map_sum g _ _
      _ = g (Finsupp.single j (x j)) := by
        apply Finset.sum_eq_single_of_mem j hj
        intro i hi hne
        by_contra hz
        exact hm i hi hne (hs i j (x i) hz)
  constructor
  · intro hd
    apply LinearMap.ext
    intro x
    change L x = 0
    by_contra hx
    obtain ⟨j, hj, he⟩ := hp (L x) hx
    rw [hL, hd] at he
    exact hj he
  · intro hd
    apply LinearMap.ext
    intro x
    change L x = x
    by_contra hx
    have hne : x - L x ≠ 0 := fun h => hx (sub_eq_zero.mp h).symm
    obtain ⟨j, hj, he⟩ := hp (x - L x) hne
    rw [map_sub, hL, sub_self, hd] at he
    exact hj he.symm
private theorem occurrence_support_relation (O : Occurrences Q k)
    (L : ∀ v, (O.Fiber v →₀ O.space) →ₗ[k] (O.Fiber v →₀ O.space))
    (hcomm : ∀ a (x : O.Fiber (Q.source a) →₀ O.space),
      L (Q.target a) ((O.map a).hom x) = (O.map a).hom (L (Q.source a) x))
    (hv : ∀ a i j, O.directed a i j → O.vertex i = Q.source a ∧ O.vertex j = Q.target a)
    (hr : ∀ a i j l, O.directed a i j → O.directed a i l → j = l)
    (hl : ∀ a i j l, O.directed a i j → O.directed a l j → i = l)
    (hb : ∀ a i j, O.directed a i j → Function.Bijective (O.coefficient a i j)) :
    ∃ R : O.Position → O.Position → Prop,
      (∀ v (i j : O.Fiber v) x, (L v (Finsupp.single i x)) j ≠ 0 → R i.val j.val) ∧
      (∀ i j l, R i j → R j l → R i l) ∧ (∀ i j, R i j → O.vertex i = O.vertex j) ∧
      (∀ a i j i', R i j ∧ R j i → O.directed a i i' →
        ∃ j', O.directed a j j' ∧ R i' j' ∧ R j' i') ∧
      (∀ a i j i', R i j ∧ R j i → O.directed a i' i →
        ∃ j', O.directed a j' j ∧ R i' j' ∧ R j' i') := by
  let S (i j : O.Position) := ∃ h : O.vertex j = O.vertex i, ∃ x : O.space,
    (L (O.vertex i) (Finsupp.single ⟨i, rfl⟩ x)) ⟨j, h⟩ ≠ 0
  let R := Relation.ReflTransGen S
  have hS (v : Q.Vertex) (i j : O.Fiber v) : S i.val j.val ↔
      ∃ x : O.space, (L v (Finsupp.single i x)) j ≠ 0 := by
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    change O.vertex i = v at hi
    subst hi
    exact ⟨fun ⟨_, x, hx⟩ => ⟨x, hx⟩, fun ⟨x, hx⟩ => ⟨hj, x, hx⟩⟩
  have hsout (a : Q.Arrow) {i j q : O.Position} (hs : S i j) (hj : O.directed a j q) :
      ∃ p, O.directed a i p ∧ S p q := by
    obtain ⟨hjv, hqv⟩ := hv a j q hj
    let I : O.Fiber (Q.source a) := ⟨i, hs.choose.symm.trans hjv⟩
    let J : O.Fiber (Q.source a) := ⟨j, hjv⟩
    let K : O.Fiber (Q.target a) := ⟨q, hqv⟩
    obtain ⟨x, hx⟩ := (hS _ I J).mp hs
    have he := congrArg (fun z : O.Fiber (Q.target a) →₀ O.space => z K)
      (hcomm a (Finsupp.single I x))
    have hh := occurrences_eval_hit O a J K (L (Q.source a) (Finsupp.single I x)) hj
      (fun l h => Subtype.ext (hr a _ _ _ h hj)) (fun l h => Subtype.ext (hl a _ _ _ h hj))
    have hn : (L (Q.target a) ((O.map a).hom (Finsupp.single I x))) K ≠ 0 := by
      intro hz
      apply hx
      exact (hb a j q hj).1 (hh.symm.trans (he.symm.trans hz) |>.trans (map_zero _).symm)
    by_cases hex : ∃ P : O.Fiber (Q.target a), O.directed a I.val P.val
    · obtain ⟨P, hP⟩ := hex
      have hh' := occurrences_single_hit O a I P x hP (fun l h => Subtype.ext (hr a _ _ _ h hP))
      have hxx : (L (Q.target a) (Finsupp.single P (O.coefficient a i P.val x))) K ≠ 0 :=
        fun hz => hn ((congrArg (fun z => (L (Q.target a) z) K) hh').trans hz)
      exact ⟨P.val, hP, (hS _ P K).mpr ⟨_, hxx⟩⟩
    · exact (hn ((congrArg (fun z => (L (Q.target a) z) K)
        ((occurrences_map_single O a I x).trans (dite_eq_right hex))).trans (by rw [map_zero]; rfl))).elim
  have hsin (a : Q.Arrow) {i j p : O.Position} (hs : S i j) (hi : O.directed a p i) :
      ∃ q, O.directed a q j ∧ S p q := by
    obtain ⟨hpv, hiv⟩ := hv a p i hi
    let I : O.Fiber (Q.target a) := ⟨i, hiv⟩
    let J : O.Fiber (Q.target a) := ⟨j, hs.choose.trans hiv⟩
    let P : O.Fiber (Q.source a) := ⟨p, hpv⟩
    obtain ⟨x, hx⟩ := (hS _ I J).mp hs
    obtain ⟨y, hy⟩ := (hb a p i hi).2 x
    have hh := occurrences_single_hit O a P I y hi (fun l h => Subtype.ext (hr a _ _ _ h hi))
    have he := ((congrArg (fun z => (L (Q.target a) z) J) (hh.trans (congrArg (Finsupp.single I) hy))).symm.trans
      (congrArg (fun z : O.Fiber (Q.target a) →₀ O.space => z J) (hcomm a (Finsupp.single P y))))
    by_cases hex : ∃ T : O.Fiber (Q.source a), O.directed a T.val J.val
    · obtain ⟨T, hT⟩ := hex
      have hhit := occurrences_eval_hit O a T J (L (Q.source a) (Finsupp.single P y)) hT
        (fun l h => Subtype.ext (hr a _ _ _ h hT)) (fun l h => Subtype.ext (hl a _ _ _ h hT))
      refine ⟨T.val, hT, (hS _ P T).mpr ⟨y, ?_⟩⟩
      intro hz
      exact hx (he.trans (hhit.trans ((congrArg (O.coefficient a T.val j) hz).trans (map_zero _))))
    · exact (hx (he.trans (occurrences_eval_miss O a J _ (fun i hi => hex ⟨i, hi⟩)))).elim
  have hout (a : Q.Arrow) {i j : O.Position} (hs : R i j) : ∀ q, O.directed a j q →
      ∃ p, O.directed a i p ∧ R p q := by
    induction hs with
    | refl => exact fun q hq => ⟨q, hq, Relation.ReflTransGen.refl⟩
    | tail hI hJ ih =>
      intro q hq
      obtain ⟨t, ht, hTJ⟩ := hsout a hJ hq
      obtain ⟨p, hp, hPT⟩ := ih t ht
      exact ⟨p, hp, hPT.tail hTJ⟩
  have hin (a : Q.Arrow) {i j : O.Position} (hs : R i j) : ∀ p, O.directed a p i →
      ∃ q, O.directed a q j ∧ R p q := by
    induction hs with
    | refl => exact fun p hp => ⟨p, hp, Relation.ReflTransGen.refl⟩
    | tail hI hJ ih =>
      intro p hp
      obtain ⟨t, ht, hPT⟩ := ih p hp
      obtain ⟨q, hq, hTJ⟩ := hsin a hJ ht
      exact ⟨q, hq, hPT.tail hTJ⟩
  refine ⟨R, fun v i j x h => Relation.ReflTransGen.single ((hS v i j).mpr ⟨x, h⟩),
    fun _ _ _ h h' => h.trans h', ?_, ?_, ?_⟩
  · intro i j h
    induction h with
    | refl => rfl
    | tail _ hs ih => exact ih.trans hs.choose.symm
  · intro a i j p h hp
    obtain ⟨q, hq, hqp⟩ := hout a h.2 p hp
    obtain ⟨p', hp', hpq⟩ := hout a h.1 q hq
    exact ⟨q, hq, (hr a _ _ _ hp' hp) ▸ hpq, hqp⟩
  · intro a i j p h hp
    obtain ⟨q, hq, hpq⟩ := hin a h.1 p hp
    obtain ⟨p', hp', hqp⟩ := hin a h.2 q hq
    exact ⟨q, hq, hpq, (hl a _ _ _ hp' hp) ▸ hqp⟩
private theorem path_translation_trivial (W : PathWord Q) (hW : ¬ W.Periodic) (t : ℤ)
    (hv : ∀ i, W.vertexAt i = W.vertexAt (i + t)) (hl : ∀ i, W.letterAt i = W.letterAt (i + t)) : t = 0 := by
  have hp (s : ℤ) (hs : 0 < s) (hv : ∀ i, W.vertexAt i = W.vertexAt (i + s))
      (hl : ∀ i, W.letterAt i = W.letterAt (i + s)) : W.Periodic := by
    have hm (i : ℤ) : i ∈ W.positions ↔ i + s ∈ W.positions := by
      constructor
      · intro hi
        exact ((path_vertexAt_some W).mp ((hv i).symm.trans ((path_vertexAt_some W).mpr ⟨hi, rfl⟩))).choose
      · intro hi
        exact ((path_vertexAt_some W).mp ((hv i).trans ((path_vertexAt_some W).mpr ⟨hi, rfl⟩))).choose
    obtain ⟨r, hr⟩ := W.nonempty
    have hwide (n : ℕ) : ∃ a ∈ W.positions, ∃ b ∈ W.positions, a ≤ r - n ∧ r + n ≤ b := by
      induction n with
      | zero => exact ⟨r, hr, r, hr, by omega, by omega⟩
      | succ n ih =>
        obtain ⟨a, ha, b, hb, hl, hu⟩ := ih
        have ha' : a - s ∈ W.positions := (hm (a - s)).mpr (by simpa using ha)
        exact ⟨a - s, ha', b + s, (hm b).mp hb, by omega, by omega⟩
    refine ⟨Set.eq_univ_iff_forall.mpr ?_, s, hs, fun i => (hl i).symm⟩
    intro i
    obtain ⟨a, ha, b, hb, h₁, h₂⟩ := hwide (i - r).natAbs
    exact W.convex ha hb (by omega) (by omega)
  rcases lt_trichotomy t 0 with h | h | h
  · exact (hW (hp (-t) (by omega)
      (fun i => (congrArg W.vertexAt (show i = i + -t + t by omega)).trans (hv (i + -t)).symm)
      (fun i => (congrArg W.letterAt (show i = i + -t + t by omega)).trans (hl (i + -t)).symm))).elim
  · exact h
  · exact (hW (hp t h hv hl)).elim

private theorem path_reflection_fixes (W : PathWord Q) (t r : ℤ) (hr : r ∈ W.positions)
    (hu : t - r ∈ W.positions)
    (hl : ∀ i, (W.letterAt i).map Letter.reverse = W.letterAt (t - i - 1)) : t - r = r := by
  by_contra hn
  let m := t / 2
  have hm : t = 2 * m ∨ t = 2 * m + 1 := by dsimp [m]; omega
  have hc (i : ℤ) (h₁ : min r (t - r) ≤ i) (h₂ : i ≤ max r (t - r)) : i ∈ W.positions := by
    by_cases h : r ≤ t - r
    · exact W.convex hr hu (by simpa only [min_eq_left h] using h₁) (by simpa only [max_eq_right h] using h₂)
    · have h' : t - r ≤ r := by omega
      exact W.convex hu hr (by simpa only [min_eq_right h'] using h₁) (by simpa only [max_eq_left h'] using h₂)
  rcases hm with he | he
  · have h₁ : m - 1 ∈ W.positions := hc _ (by omega) (by omega)
    have h₂ : (m - 1) + 1 ∈ W.positions := hc _ (by omega) (by omega)
    have h₃ : (m - 1) + 1 + 1 ∈ W.positions := hc _ (by omega) (by omega)
    let c := W.letter ⟨m - 1, h₁⟩ h₂
    let d := W.letter ⟨(m - 1) + 1, h₂⟩ h₃
    have hce : W.letterAt (m - 1) = some c := (path_letterAt_valid W).mpr ⟨h₁, h₂, rfl⟩
    have hde : W.letterAt ((m - 1) + 1) = some d := (path_letterAt_valid W).mpr ⟨h₂, h₃, rfl⟩
    have h := hl (m - 1)
    rw [hce, Option.map_some, show t - (m - 1) - 1 = (m - 1) + 1 by omega, hde] at h
    exact (W.follows ⟨m - 1, h₁⟩ h₂ h₃).2.1 (Option.some.inj h).symm
  · have h₁ : m ∈ W.positions := hc _ (by omega) (by omega)
    have h₂ : m + 1 ∈ W.positions := hc _ (by omega) (by omega)
    let c := W.letter ⟨m, h₁⟩ h₂
    have hce : W.letterAt m = some c := (path_letterAt_valid W).mpr ⟨h₁, h₂, rfl⟩
    have h := hl m
    rw [hce, Option.map_some, show t - m - 1 = m by omega, hce] at h
    exact letter_ne_reverse c (Option.some.inj h)

private theorem path_relation_rigid (W : PathWord Q) (hW : ¬ W.Periodic)
    (R : W.positions → W.positions → Prop)
    (hv : ∀ i j, R i j → W.vertex i = W.vertex j)
    (ho : ∀ a i j i', R i j ∧ R j i → (W.occurrences k).directed a i i' →
      ∃ j', (W.occurrences k).directed a j j' ∧ R i' j' ∧ R j' i')
    (hi : ∀ a i j i', R i j ∧ R j i → (W.occurrences k).directed a i' i →
      ∃ j', (W.occurrences k).directed a j' j ∧ R i' j' ∧ R j' i')
    (i j : W.positions) (hij : R i j) (hji : R j i) : i = j := by
  let S (i j : W.positions) := R i j ∧ R j i
  let T (i j : ℤ) : Prop := ∃ (h₁ : i ∈ W.positions) (h₂ : j ∈ W.positions), S ⟨i, h₁⟩ ⟨j, h₂⟩
  obtain ⟨hT, hstep, hstep'⟩ := path_raw_relation W W S
    (fun i j h => hv i j h.1) ho hi
    (fun a i j j' h he => by obtain ⟨i', h₁, h₂, h₃⟩ := ho a j i j' h.symm he; exact ⟨i', h₁, h₃, h₂⟩)
    (fun a i j j' h he => by obtain ⟨i', h₁, h₂, h₃⟩ := hi a j i j' h.symm he; exact ⟨i', h₁, h₃, h₂⟩)
  change (∀ {a b}, T a b → _) at hT
  apply Subtype.ext
  by_contra hn
  obtain ⟨n, hnW, hna⟩ := path_neighbor_of_two W i.property j.property (Ne.symm hn)
  obtain ⟨c, he⟩ := path_usable_edge W i.property hnW hna
  have hbase : T i.val j.val := ⟨i.property, j.property, hij, hji⟩
  obtain ⟨v, hv, hvE⟩ := hstep hbase he
  rcases he with ⟨he, hletter⟩ | ⟨he, hletter⟩
  · subst n
    rcases path_affine_cover W W k T i.val j.val v c hbase hv hletter hvE hT hstep hstep' with
      ⟨t, hu, _, hvert, hl⟩ | ⟨t, hu, _, _, hl⟩
    · exact hn (by rw [path_translation_trivial W hW t hvert hl, add_zero] at hu; exact hu.symm)
    · exact hn (hu.trans (path_reflection_fixes W t i.val i.property (hu ▸ j.property) hl)).symm
  · have hu : T (n + 1) j.val := he ▸ hbase
    have hve := path_signed_reverse W hvE
    have hve' : (j.val = v + 1 ∧ W.letterAt v = some c.reverse) ∨
        (v = j.val + 1 ∧ W.letterAt j.val = some c.reverse.reverse) := hve
    rcases path_affine_cover W W k T n v j.val c.reverse hv hu hletter hve' hT hstep hstep' with
      ⟨t, _, hq, hvert, hl⟩ | ⟨t, _, hq, _, hl⟩
    · rw [path_translation_trivial W hW t hvert hl, add_zero, ← he] at hq
      exact hn hq.symm
    · rw [← he] at hq
      exact hn (hq.trans (path_reflection_fixes W t i.val i.property (hq ▸ j.property) hl)).symm

private theorem cycle_relation_rigid (W : CycleWord Q) (A : LaurentSpace k) (hW : W.Primitive)
    (R : Fin W.length → Fin W.length → Prop)
    (ho : ∀ a i j i', R i j → (W.occurrences A).directed a i i' →
      ∃ j', (W.occurrences A).directed a j j' ∧ R i' j')
    (hi : ∀ a i j i', R i j → (W.occurrences A).directed a i' i →
      ∃ j', (W.occurrences A).directed a j' j ∧ R i' j')
    (i j : Fin W.length) (hij : R i j) : i = j := by
  letI : NeZero W.length := ⟨Nat.ne_of_gt W.positive⟩
  let hstep := cycle_signed_step W W A A R ho hi
  rcases hstep _ _ hij with ⟨he, _⟩ | ⟨s, hs, he, _⟩
  · have hscan (n : ℕ) : R (i + Fin.ofNat W.length n) (j + Fin.ofNat W.length n) ∧
        W.letter (i + Fin.ofNat W.length n) = W.letter (j + Fin.ofNat W.length n) := by
      induction n with
      | zero => simpa only [show Fin.ofNat W.length 0 = 0 by rfl, add_zero] using And.intro hij he
      | succ n ih =>
        rw [cycle_index_succ W n]
        simpa only [CycleWord.next, add_assoc] using cycle_forward_trace W W R hstep _ _ ih.1 ih.2
    have hz : (j - i).val = 0 := hW (j - i) (fun l => by
      have h := (hscan (l - i).val).2
      rw [cycle_index_val, add_comm i, sub_add_cancel] at h
      rw [show j + (l - i) = l + (j - i) by abel] at h
      exact h.symm)
    have he : j - i = 0 := Fin.ext hz
    exact (sub_eq_zero.mp he).symm
  · subst j
    have hscan (n : ℕ) : R (i + Fin.ofNat W.length n) (W.next (s - Fin.ofNat W.length n)) ∧
        (W.letter (i + Fin.ofNat W.length n)).reverse = W.letter (s - Fin.ofNat W.length n) := by
      induction n with
      | zero => simpa only [show Fin.ofNat W.length 0 = 0 by rfl, add_zero, sub_zero] using And.intro hij he
      | succ n ih =>
        have hq : s - Fin.ofNat W.length n = W.next (s - Fin.ofNat W.length (n + 1)) := by
          rw [cycle_index_succ W n]
          change s - Fin.ofNat W.length n = s - (Fin.ofNat W.length n + Fin.ofNat W.length 1) + Fin.ofNat W.length 1
          rw [sub_add_eq_sub_sub, sub_add_cancel]
        have hh := cycle_reverse_trace W W R hstep _ _ _ ih.1 ih.2 hq
        have hs : i + Fin.ofNat W.length (n + 1) = W.next (i + Fin.ofNat W.length n) := by
          rw [cycle_index_succ W n]
          exact (add_assoc _ _ _).symm
        have hr := hh.1
        rw [hq, ← hs] at hr
        exact ⟨hr, (congrArg (Letter.reverse ∘ W.letter) hs).trans hh.2⟩
    apply (cycle_no_reflection W (s + i) fun l => ?_).elim
    have h := (hscan (l - i).val).2
    rw [cycle_index_val, add_comm i, sub_add_cancel] at h
    rw [show s - (l - i) = s + i - l by abel] at h
    exact h
private theorem occurrence_diagonal_idempotent (O : Occurrences Q k)
    (L : ∀ v, (O.Fiber v →₀ O.space) →ₗ[k] (O.Fiber v →₀ O.space))
    (R : O.Position → O.Position → Prop)
    (hs : ∀ v (i j : O.Fiber v) x, (L v (Finsupp.single i x)) j ≠ 0 → R i.val j.val)
    (hr : ∀ i j, R i j → R j i → i = j)
    (hL : ∀ v x, L v (L v x) = L v x) (v : Q.Vertex) (i : O.Fiber v) (x : O.space) :
    (L v (Finsupp.single i ((L v (Finsupp.single i x)) i))) i = (L v (Finsupp.single i x)) i := by
  let p := L v (Finsupp.single i x)
  let g : (O.Fiber v →₀ O.space) →ₗ[k] O.space := (Finsupp.lapply i).comp (L v)
  have hz (j : O.Fiber v) (hne : j ≠ i) : g (Finsupp.single j (p j)) = 0 := by
    by_contra hn
    have hh : p j ≠ 0 := by
      intro h0
      exact hn (by rw [h0, Finsupp.single_zero, map_zero])
    apply hne
    exact Subtype.ext (hr _ _ (hs v j i _ hn) (hs v i j x hh))
  change g (Finsupp.single i (p i)) = p i
  calc
    _ = ∑ j ∈ p.support, g (Finsupp.single j (p j)) := by
      symm
      apply Finset.sum_eq_single i (fun j _ hj => hz j hj)
      intro hi
      rw [Finsupp.notMem_support_iff.mp hi, Finsupp.single_zero, map_zero]
    _ = g (∑ j ∈ p.support, Finsupp.single j (p j)) := (map_sum g _ _).symm
    _ = g p := congrArg g p.sum_single
    _ = p i := congrArg (fun z : O.Fiber v →₀ O.space => z i) (hL v (Finsupp.single i x))

private theorem finite_relation_minimal {α : Type} (R : α → α → Prop)
    (ht : ∀ i j l, R i j → R j l → R i l) (ha : ∀ i j, R i j → R j i → i = j)
    (s : Finset α) (hs : s.Nonempty) : ∃ i ∈ s, ∀ j ∈ s, R j i → j = i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | insert a s h ih =>
    by_cases hne : s.Nonempty
    · obtain ⟨i, hi, hmin⟩ := ih hne
      by_cases hRi : R a i
      · refine ⟨a, Finset.mem_insert_self _ _, ?_⟩
        intro j hj hjR
        rcases Finset.mem_insert.mp hj with rfl | hj
        · rfl
        · have hji : j = i := hmin j hj (ht j a i hjR hRi)
          exact ha j a hjR (hji ▸ hRi)
      · refine ⟨i, Finset.mem_insert_of_mem hi, ?_⟩
        intro j hj hjR
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact (hRi hjR).elim
        · exact hmin j hj hjR
    · refine ⟨a, Finset.mem_insert_self _ _, ?_⟩
      intro j hj _
      exact (Finset.mem_insert.mp hj).elim id fun hj => (hne ⟨j, hj⟩).elim

private theorem occurrence_idempotent_zero (O : Occurrences Q k)
    (L : ∀ v, (O.Fiber v →₀ O.space) →ₗ[k] (O.Fiber v →₀ O.space))
    (R : O.Position → O.Position → Prop)
    (hs : ∀ v (i j : O.Fiber v) x, (L v (Finsupp.single i x)) j ≠ 0 → R i.val j.val)
    (ht : ∀ i j l, R i j → R j l → R i l) (hr : ∀ i j, R i j → R j i → i = j)
    (hL : ∀ v x, L v (L v x) = L v x)
    (h0 : ∀ v (i : O.Fiber v) x, (L v (Finsupp.single i x)) i = 0) : ∀ v, L v = 0 := by
  intro v
  apply LinearMap.ext
  intro x
  apply Finsupp.ext
  intro i
  let p := L v x
  by_contra hn
  change p i ≠ 0 at hn
  obtain ⟨j, hj, hmin⟩ := finite_relation_minimal (fun a b : O.Fiber v => R a.val b.val)
    (fun _ _ _ => ht _ _ _) (fun _ _ h₁ h₂ => Subtype.ext (hr _ _ h₁ h₂)) p.support
    ⟨i, Finsupp.mem_support_iff.mpr hn⟩
  let g : (O.Fiber v →₀ O.space) →ₗ[k] O.space := (Finsupp.lapply j).comp (L v)
  have hg (l : O.Fiber v) (hl : l ∈ p.support) : g (Finsupp.single l (p l)) = 0 := by
    by_contra hne
    have he := hmin l hl (hs v l j (p l) hne)
    subst l
    exact hne (h0 v j (p j))
  apply Finsupp.mem_support_iff.mp hj
  calc
    p j = g p := (congrArg (fun z : O.Fiber v →₀ O.space => z j) (hL v x)).symm
    _ = g (∑ l ∈ p.support, Finsupp.single l (p l)) := congrArg g p.sum_single.symm
    _ = 0 := (map_sum g _ _).trans (Finset.sum_eq_zero hg)

private theorem occurrence_idempotent_trivial (O : Occurrences Q k)
    (L : ∀ v, (O.Fiber v →₀ O.space) →ₗ[k] (O.Fiber v →₀ O.space))
    (R : O.Position → O.Position → Prop)
    (hs : ∀ v (i j : O.Fiber v) x, (L v (Finsupp.single i x)) j ≠ 0 → R i.val j.val)
    (ht : ∀ i j l, R i j → R j l → R i l) (hr : ∀ i j, R i j → R j i → i = j)
    (hL : ∀ v x, L v (L v x) = L v x)
    (hD : (∀ v (i : O.Fiber v) x, (L v (Finsupp.single i x)) i = 0) ∨
      (∀ v (i : O.Fiber v) x, (L v (Finsupp.single i x)) i = x)) :
    (∀ v, L v = 0) ∨ ∀ v, L v = LinearMap.id := by
  rcases hD with h0 | h1
  · exact Or.inl (occurrence_idempotent_zero O L R hs ht hr hL h0)
  · let G (v : Q.Vertex) : (O.Fiber v →₀ O.space) →ₗ[k] (O.Fiber v →₀ O.space) := LinearMap.id - L v
    have hG (v : Q.Vertex) (x : O.Fiber v →₀ O.space) : G v (G v x) = G v x := by
      change (x - L v x) - L v (x - L v x) = x - L v x
      rw [map_sub, hL, sub_self, sub_zero]
    have hg (v : Q.Vertex) (i j : O.Fiber v) (x : O.space) (h : (G v (Finsupp.single i x)) j ≠ 0) :
        R i.val j.val := by
      change (Finsupp.single i x) j - (L v (Finsupp.single i x)) j ≠ 0 at h
      by_cases heq : i = j
      · subst j
        exact (h (by rw [Finsupp.single_eq_same, h1, sub_self])).elim
      · apply hs v i j x
        intro hz
        rw [Finsupp.single_eq_of_ne (Ne.symm heq), hz, sub_zero] at h
        exact h rfl
    have hz := occurrence_idempotent_zero O G R hg ht hr hG (fun v i x => by
      change (Finsupp.single i x) i - (L v (Finsupp.single i x)) i = 0
      rw [Finsupp.single_eq_same, h1, sub_self])
    exact Or.inr fun v => (sub_eq_zero.mp (hz v)).symm
private theorem path_diagonal_constant (W : PathWord Q) (F : Map (W.rep k) (W.rep k))
    (r : W.positions) (x : k) :
    ∀ i : W.positions,
      Finsupp.toFun ((F.app (W.vertex i)).hom (Finsupp.single ⟨i, rfl⟩ x)) ⟨i, rfl⟩ =
        Finsupp.toFun ((F.app (W.vertex r)).hom (Finsupp.single ⟨r, rfl⟩ x)) ⟨r, rfl⟩ := by
  let O := W.occurrences k
  let d (i : W.positions) : k := (F.app (W.vertex i)).hom (Finsupp.single ⟨i, rfl⟩ x) |>.toFun ⟨i, rfl⟩
  have hD (v : Q.Vertex) (i : O.Fiber v) : d i.val = Finsupp.toFun ((F.app v).hom (Finsupp.single i x)) i := by
    rcases i with ⟨i, hi⟩
    change W.vertex i = v at hi
    subst hi
    rfl
  have hEdge (a : Q.Arrow) (i j : W.positions) (h : O.directed a i j) : d j = d i := by
    obtain ⟨hi, hj⟩ := path_directed_vertices W k h
    let I : O.Fiber (Q.source a) := ⟨i, hi⟩
    let J : O.Fiber (Q.target a) := ⟨j, hj⟩
    have he := congrArg (fun f : O.obj (Q.source a) ⟶ O.obj (Q.target a) => Finsupp.toFun (f.hom (Finsupp.single I x)) J) (F.comm a)
    change Finsupp.toFun ((F.app (Q.target a)).hom ((O.map a).hom (Finsupp.single I x))) J =
      Finsupp.toFun ((O.map a).hom ((F.app (Q.source a)).hom (Finsupp.single I x))) J at he
    have h₁ := occurrences_single_hit O a I J x h (fun l hl => Subtype.ext (path_directed_unique W k hl h))
    have h₂ := occurrences_eval_hit O a I J ((F.app (Q.source a)).hom (Finsupp.single I x)) h
      (fun l hl => Subtype.ext (path_directed_unique W k hl h))
      (fun l hl => Subtype.ext (path_directed_left_unique W k hl h))
    exact (hD _ J).trans ((congrArg (fun p : O.Fiber (Q.target a) →₀ O.space =>
      Finsupp.toFun ((F.app (Q.target a)).hom p) J) h₁).symm.trans
      (he.trans (h₂.trans (hD _ I).symm)))
  have hstep (i j : W.positions) (h : j.val = i.val + 1) : d j = d i := by
    have hj : i.val + 1 ∈ W.positions := h ▸ j.property
    let c := W.letter i hj
    rcases hb : c.forward with _ | _
    · exact (hEdge c.arrow j i (Or.inr ⟨hj, congrArg (Letter.mk c.arrow) hb, h⟩)).symm
    · exact hEdge c.arrow i j (Or.inl ⟨hj, congrArg (Letter.mk c.arrow) hb, h⟩)
  have haux (p : W.positions) (n : ℕ) (j : W.positions) (hj : j.val = p.val + n) : d j = d p := by
    induction n generalizing j with
    | zero => have he : j = p := Subtype.ext (by omega); exact congrArg d he
    | succ n ih =>
      let i : W.positions := ⟨p.val + n, W.convex p.property j.property (by omega) (by omega)⟩
      exact (hstep i j (by change j.val = p.val + ↑n + 1; omega)).trans (ih i rfl)
  intro i
  change d i = d r
  by_cases hri : r.val ≤ i.val
  · exact haux r (i.val - r.val).toNat i (by omega)
  · exact (haux i (r.val - i.val).toNat r (by omega)).symm

private theorem path_idempotent_trivial (W : PathWord Q) (hW : ¬ W.Periodic)
    (F : Map (W.rep k) (W.rep k)) (hF : ∀ v, F.app v ≫ F.app v = F.app v) :
    (∀ v, F.app v = 0) ∨ ∀ v, F.app v = 𝟙 _ := by
  let O := W.occurrences k
  let L (v : Q.Vertex) : (O.Fiber v →₀ O.space) →ₗ[k] (O.Fiber v →₀ O.space) := (F.app v).hom
  have hL (v : Q.Vertex) (x : O.Fiber v →₀ O.space) : L v (L v x) = L v x :=
    congrArg (fun f : O.obj v ⟶ O.obj v => f.hom x) (hF v)
  obtain ⟨R, hs, ht, hv, ho, hi⟩ := occurrence_support_relation O L
    (fun a x => congrArg (fun f : O.obj (Q.source a) ⟶ O.obj (Q.target a) => f.hom x) (F.comm a))
    (fun _ _ _ => path_directed_vertices W k) (fun _ _ _ _ => path_directed_unique W k)
    (fun _ _ _ _ => path_directed_left_unique W k) (fun _ _ _ _ => Function.bijective_id)
  have hr (i j : O.Position) : R i j → R j i → i = j := path_relation_rigid (k := k) W hW R hv ho hi i j
  obtain ⟨r, hrW⟩ := W.nonempty
  let p : W.positions := ⟨r, hrW⟩
  let v := W.vertex p
  let I : O.Fiber v := ⟨p, rfl⟩
  let e : k := (L v (Finsupp.single I (1 : k))) I
  have he (x : k) : (L v (Finsupp.single I x)) I = x * e := by
    let H : (O.Fiber v →₀ k) →ₗ[k] (O.Fiber v →₀ k) := L v
    change (H (Finsupp.single I x)) I = x • (H (Finsupp.single I (1 : k))) I
    exact (congrArg (fun z => (H z) I) (Finsupp.smul_single_one I x).symm).trans
      ((congrArg (fun z : O.Fiber v →₀ k => z I) (map_smul H x (Finsupp.single I (1 : k)))).trans rfl)
  have hE : e * e = e := (he e).symm.trans (occurrence_diagonal_idempotent O L R hs hr hL v I (1 : k))
  have hz : e = 0 ∨ e = 1 := by
    have h : e * (e - 1) = 0 := by rw [mul_sub, hE, mul_one, sub_self]
    exact (mul_eq_zero.mp h).imp_right sub_eq_zero.mp
  have hc (u : Q.Vertex) (i : O.Fiber u) (x : k) : (L u (Finsupp.single i x)) i = x * e := by
    rcases i with ⟨i, hi⟩
    change W.vertex i = u at hi
    subst hi
    exact (path_diagonal_constant W F p x i).trans (he x)
  rcases occurrence_idempotent_trivial O L R hs ht hr hL
    (hz.imp (fun h u i (x : k) => (hc u i x).trans ((congrArg (x * ·) h).trans (mul_zero x)))
      (fun h u i (x : k) => (hc u i x).trans ((congrArg (x * ·) h).trans (mul_one x)))) with h | h
  · exact Or.inl fun v => ModuleCat.hom_ext (h v)
  · exact Or.inr fun v => ModuleCat.hom_ext (h v)

private theorem laurent_projection_trivial (A : LaurentSpace k) (hA : A.Indecomposable)
    (d : A.space →ₗ[k] A.space) (hd : ∀ x, d (d x) = d x)
    (hc : ∀ x, d (A.monodromy x) = A.monodromy (d x)) : d = 0 ∨ d = LinearMap.id := by
  have hcs (x : A.space) : d (A.monodromy.symm x) = A.monodromy.symm (d x) := by
    apply A.monodromy.injective
    rw [LinearEquiv.apply_symm_apply, ← hc, LinearEquiv.apply_symm_apply]
  have hfix : ∀ x : A.space, x ∈ d.range ↔ d x = x := by
    intro x
    constructor
    · rintro ⟨y, rfl⟩
      exact hd y
    · intro h
      exact ⟨x, h⟩
  have hCompl : IsCompl d.range d.ker := by
    constructor
    · rw [disjoint_iff_inf_le]
      intro x hx
      have h1 := (hfix x).mp hx.1
      have h2 := LinearMap.mem_ker.mp hx.2
      exact (Submodule.mem_bot (R := k)).mpr (h1.symm.trans h2)
    · rw [codisjoint_iff_le_sup]
      intro x _
      exact Submodule.mem_sup.mpr ⟨d x, ⟨x, rfl⟩, x - d x, LinearMap.mem_ker.mpr (by rw [map_sub, hd, sub_self]),
        by abel⟩
  have hInv (U : Submodule k A.space) (hf : ∀ x ∈ U, A.monodromy x ∈ U)
      (hg : ∀ x ∈ U, A.monodromy.symm x ∈ U) : U.map A.monodromy.toLinearMap = U := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hf y hy
    · intro hx
      exact ⟨A.monodromy.symm x, hg x hx, A.monodromy.apply_symm_apply x⟩
  have hU : d.range.map A.monodromy.toLinearMap = d.range := hInv d.range
    (fun x hx => (hfix _).mpr ((hc x).trans (congrArg A.monodromy ((hfix x).mp hx))))
    (fun x hx => (hfix _).mpr ((hcs x).trans (congrArg A.monodromy.symm ((hfix x).mp hx))))
  have hV : d.ker.map A.monodromy.toLinearMap = d.ker := hInv d.ker
    (fun x hx => LinearMap.mem_ker.mpr ((hc x).trans ((congrArg A.monodromy (LinearMap.mem_ker.mp hx)).trans (map_zero _))))
    (fun x hx => LinearMap.mem_ker.mpr ((hcs x).trans ((congrArg A.monodromy.symm (LinearMap.mem_ker.mp hx)).trans (map_zero _))))
  rcases hA.2 _ _ hCompl hU hV with h | h
  · exact Or.inl (LinearMap.range_eq_bot.mp h)
  · right
    apply LinearMap.ext
    intro x
    have hx : d x - x ∈ d.ker := LinearMap.mem_ker.mpr (by rw [map_sub, hd, sub_self])
    exact sub_eq_zero.mp ((Submodule.mem_bot (R := k)).mp (h ▸ hx))

private theorem cycle_idempotent_trivial (W : CycleWord Q) (hW : W.Primitive)
    (A : LaurentSpace k) (hA : A.Indecomposable) (F : Map (W.rep A) (W.rep A))
    (hF : ∀ v, F.app v ≫ F.app v = F.app v) :
    (∀ v, F.app v = 0) ∨ ∀ v, F.app v = 𝟙 _ := by
  letI : NeZero W.length := ⟨Nat.ne_of_gt W.positive⟩
  let O := W.occurrences A
  let L (v : Q.Vertex) : (O.Fiber v →₀ O.space) →ₗ[k] (O.Fiber v →₀ O.space) := (F.app v).hom
  let D (i : Fin W.length) : A.space →ₗ[k] A.space :=
    (Finsupp.lapply (⟨i, rfl⟩ : O.Fiber (W.vertex i))).comp
      ((L (W.vertex i)).comp (Finsupp.lsingle (⟨i, rfl⟩ : O.Fiber (W.vertex i))))
  have hL (v : Q.Vertex) (x : O.Fiber v →₀ O.space) : L v (L v x) = L v x :=
    congrArg (fun f : O.obj v ⟶ O.obj v => f.hom x) (hF v)
  obtain ⟨R, hs, ht, _, ho, hi⟩ := occurrence_support_relation O L
    (fun a x => congrArg (fun f : O.obj (Q.source a) ⟶ O.obj (Q.target a) => f.hom x) (F.comm a))
    (fun _ _ _ => cycle_directed_vertices W A) (fun a _ _ _ => cycle_directed_right W A a)
    (fun a _ _ _ => cycle_directed_left W A a) (fun a i j _ => cycle_coefficient_bijective W A a i j)
  have hr (i j : O.Position) (h : R i j) (h' : R j i) : i = j :=
    cycle_relation_rigid W A hW (fun i j => R i j ∧ R j i) ho hi i j ⟨h, h'⟩
  have hD (i : Fin W.length) (x : A.space) : D i (D i x) = D i x :=
    occurrence_diagonal_idempotent O L R hs hr hL (W.vertex i) ⟨i, rfl⟩ x
  have hc (n : ℕ) (hn : n < W.length) : D (Fin.ofNat W.length n) = D (Fin.ofNat W.length 0) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [cycle_index_succ]
      refine Eq.trans (LinearMap.ext fun y => ?_) (ih (by omega))
      have hns : (Fin.ofNat W.length n).val + 1 ≠ W.length := by
        change n % W.length + 1 ≠ W.length
        rw [Nat.mod_eq_of_lt (show n < W.length by omega)]
        omega
      have h := cycle_diagonal_natural W A A F (Fin.ofNat W.length n) y
      change D (W.next (Fin.ofNat W.length n)) ((if (Fin.ofNat W.length n).val + 1 = W.length then A.monodromy else LinearEquiv.refl k A.space) y) =
        (if (Fin.ofNat W.length n).val + 1 = W.length then A.monodromy else LinearEquiv.refl k A.space) (D (Fin.ofNat W.length n) y) at h
      simpa only [ite_eq_right hns, LinearEquiv.refl_apply] using h
  have ha := laurent_projection_trivial A hA (D (Fin.ofNat W.length 0)) (hD _)
    (cycle_diagonal_intertwines W A A F)
  have hconst (v : Q.Vertex) (i : O.Fiber v) (x : O.space) :
      (L v (Finsupp.single i x)) i = D (Fin.ofNat W.length 0) x := by
    rcases i with ⟨i, hi⟩
    change W.vertex i = v at hi
    subst hi
    have h := (congrArg D (cycle_index_val W i).symm).trans (hc i.val i.isLt)
    exact congrArg (fun f : A.space →ₗ[k] A.space => f x) h
  rcases occurrence_idempotent_trivial O L R hs ht hr hL
    (ha.imp (fun h v i x => (hconst v i x).trans (congrArg (fun f : A.space →ₗ[k] A.space => f x) h))
      (fun h v i x => (hconst v i x).trans (congrArg (fun f : A.space →ₗ[k] A.space => f x) h))) with h | h
  · exact Or.inl fun v => ModuleCat.hom_ext (h v)
  · exact Or.inr fun v => ModuleCat.hom_ext (h v)

private theorem pfd_endo_dichotomy (M : Q.Rep k) (hM : M.PFD)
    (htriv : ∀ F : Map M M, (∀ v, F.app v ≫ F.app v = F.app v) →
      (∀ v, F.app v = 0) ∨ ∀ v, F.app v = 𝟙 _)
    (F : Map M M) : (∀ v, IsIso (F.app v)) ∨ (∀ v, IsNilpotent (F.app v).hom) := by
  let inst (v : Q.Vertex) : Module.Finite k (M.obj v) := hM v
  let E (v : Q.Vertex) : Module.End k (M.obj v) := (F.app v).hom
  let U (v : Q.Vertex) : Submodule k (M.obj v) := ⨆ n : ℕ, LinearMap.ker (E v ^ n)
  let V (v : Q.Vertex) : Submodule k (M.obj v) := ⨅ n : ℕ, LinearMap.range (E v ^ n)
  have hc (v : Q.Vertex) : IsCompl (U v) (V v) := LinearMap.isCompl_iSup_ker_pow_iInf_range_pow (E v)
  have hs (v : Q.Vertex) : ∃ n : ℕ, ∀ m ≥ n, U v = LinearMap.ker (E v ^ m) ∧ V v = LinearMap.range (E v ^ m) :=
    Filter.eventually_atTop.mp ((E v).eventually_iSup_ker_pow_eq.and (E v).eventually_iInf_range_pow_eq)
  have hn (a : Q.Arrow) (x : M.obj (Q.source a)) (n : ℕ) :
      (E (Q.target a) ^ n) ((M.map a).hom x) = (M.map a).hom ((E (Q.source a) ^ n) x) := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp]
      exact (congrArg (E (Q.target a) ^ n) (congrArg (fun f : M.obj (Q.source a) ⟶ M.obj (Q.target a) => f.hom x)
        (F.comm a))).trans (ih _)
  have hU (a : Q.Arrow) (x : M.obj (Q.source a)) (hx : x ∈ U (Q.source a)) :
      (M.map a).hom x ∈ U (Q.target a) := by
    let n := (hs (Q.source a)).choose + (hs (Q.target a)).choose
    rw [((hs (Q.source a)).choose_spec n (Nat.le_add_right _ _)).1] at hx
    rw [((hs (Q.target a)).choose_spec n (Nat.le_add_left _ _)).1]
    exact LinearMap.mem_ker.mpr ((hn a x n).trans ((congrArg (M.map a).hom (LinearMap.mem_ker.mp hx)).trans (map_zero _)))
  have hV (a : Q.Arrow) (x : M.obj (Q.source a)) (hx : x ∈ V (Q.source a)) :
      (M.map a).hom x ∈ V (Q.target a) := by
    let n := (hs (Q.source a)).choose + (hs (Q.target a)).choose
    rw [((hs (Q.source a)).choose_spec n (Nat.le_add_right _ _)).2] at hx
    rw [((hs (Q.target a)).choose_spec n (Nat.le_add_left _ _)).2]
    obtain ⟨y, rfl⟩ := hx
    exact ⟨(M.map a).hom y, hn a y n⟩
  let P (v : Q.Vertex) : Module.End k (M.obj v) := (U v).projection (V v) (hc v)
  have hP (a : Q.Arrow) (x : M.obj (Q.source a)) :
      P (Q.target a) ((M.map a).hom x) = (M.map a).hom (P (Q.source a) x) := by
    have hx : x = P (Q.source a) x + (x - P (Q.source a) x) := by abel
    conv_lhs => rw [hx]
    rw [map_add, map_add]
    have hu := hU a _ (Submodule.projection_apply_mem (hc (Q.source a)) x)
    have hv := hV a _ (Submodule.sub_projection_mem (hc (Q.source a)) x)
    rw [Submodule.projection_apply_of_mem_left (hc (Q.target a)) hu,
      Submodule.projection_apply_of_mem_right (hc (Q.target a)) hv, add_zero]
  let H : Map M M := ⟨fun v => ModuleCat.ofHom (P v), fun a => ModuleCat.hom_ext (LinearMap.ext (hP a))⟩
  have hH (v : Q.Vertex) : H.app v ≫ H.app v = H.app v := ModuleCat.hom_ext (LinearMap.ext fun x =>
    Submodule.projection_apply_of_mem_left (hc v) (Submodule.projection_apply_mem (hc v) x))
  rcases htriv H hH with hh | hh
  · left
    intro v
    have hz (x : M.obj v) : P v x = 0 := congrArg (fun f : M.obj v ⟶ M.obj v => f.hom x) (hh v)
    have hi : Function.Injective (E v) := LinearMap.ker_eq_bot.mp (by
      apply le_antisymm _ bot_le
      intro x hx
      have hu : x ∈ U v := (le_iSup (fun n : ℕ => LinearMap.ker (E v ^ n)) 1) (by simpa only [pow_one] using hx)
      exact (Submodule.mem_bot (R := k)).mpr ((Submodule.projection_apply_of_mem_left (hc v) hu).symm.trans (hz x)))
    have hb : Function.Bijective (E v) := ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
    let T := (LinearEquiv.ofBijective (E v) hb).toModuleIso
    exact T.isIso_hom
  · right
    intro v
    have hz (x : M.obj v) : P v x = x := congrArg (fun f : M.obj v ⟶ M.obj v => f.hom x) (hh v)
    let n := (hs v).choose
    refine ⟨n, LinearMap.ext fun x => ?_⟩
    have hu : x ∈ U v := hz x ▸ Submodule.projection_apply_mem (hc v) x
    rw [((hs v).choose_spec n le_rfl).1] at hu
    exact LinearMap.mem_ker.mp hu

private theorem finite_dfinsupp_active {ι : Type} (M : ι → ModuleCat k)
    (h : Module.Finite k (Π₀ i, M i)) : ∃ s : Finset ι, ∀ i ∉ s, Subsingleton (M i) := by
  obtain ⟨u, hu⟩ := h.1
  let s := u.biUnion fun f => f.support
  refine ⟨s, fun i hi => ⟨fun x y => ?_⟩⟩
  have hzero (f : Π₀ i, M i) : f i = 0 := by
    have hf : f ∈ Submodule.span k (u : Set (Π₀ i, M i)) := by rw [hu]; exact Submodule.mem_top
    induction hf using Submodule.span_induction with
    | mem f hf =>
      exact DFinsupp.notMem_support_iff.mp (fun hh => hi (Finset.mem_biUnion.mpr ⟨f, hf, hh⟩))
    | zero => rfl
    | add a b _ _ ha hb => change a i + b i = 0; rw [ha, hb, add_zero]
    | smul r a _ ha => change r • a i = 0; rw [ha, smul_zero]
  exact (DFinsupp.single_eq_same.symm.trans (hzero (DFinsupp.single i x))).trans
    (DFinsupp.single_eq_same.symm.trans (hzero (DFinsupp.single i y))).symm

private theorem sum_finite_resolution {ι : Type} (M : ι → Q.Rep k) (hM : (sum M).PFD) (v : Q.Vertex) :
    let Z := fun i => (M i).obj v;
    let X := (sum M).obj v;
    let ι' (i : ι) : Z i ⟶ X := Sigma.ι Z i;
    let π (i : ι) : X ⟶ Z i := Sigma.desc fun j => if h : j = i then eqToHom (congrArg Z h) else 0;
    ∃ s : Finset ι, (∀ i ∉ s, Subsingleton (Z i)) ∧ (∑ i ∈ s, π i ≫ ι' i) = 𝟙 X := by
  classical
  let Z := fun i => (M i).obj v
  let X := (sum M).obj v
  let ι' (i : ι) : Z i ⟶ X := Sigma.ι Z i
  let π (i : ι) : X ⟶ Z i := Sigma.desc fun j => if h : j = i then eqToHom (congrArg Z h) else 0
  change ∃ s : Finset ι, (∀ i ∉ s, Subsingleton (Z i)) ∧ (∑ i ∈ s, π i ≫ ι' i) = 𝟙 X
  let inst : Module.Finite k (∐ Z : ModuleCat k) := hM v
  have hf : Module.Finite k (Π₀ i, Z i) := Module.Finite.equiv (ModuleCat.coprodIsoDirectSum Z).toLinearEquiv
  obtain ⟨s, hs⟩ := finite_dfinsupp_active Z hf
  refine ⟨s, hs, ?_⟩
  apply Sigma.hom_ext
  intro j
  change ι' j ≫ (∑ i ∈ s, π i ≫ ι' i) = ι' j ≫ 𝟙 X
  rw [Preadditive.comp_sum, Category.comp_id]
  have hdiag : ι' j ≫ (π j ≫ ι' j) = ι' j := by
    rw [← Category.assoc]
    have he : ι' j ≫ π j = 𝟙 (Z j) := (Sigma.ι_comp_desc _ _).trans (by
      rw [dite_eq_left rfl]
      rfl)
    rw [he, Category.id_comp]
  have hoff (i : ι) (h : i ≠ j) : ι' j ≫ (π i ≫ ι' i) = 0 := by
    rw [← Category.assoc]
    have he : ι' j ≫ π i = 0 := (Sigma.ι_comp_desc _ _).trans (dite_eq_right h.symm)
    rw [he, zero_comp]
  rw [Finset.sum_eq_single j (fun i _ hi => hoff i hi), hdiag]
  · intro hj
    rw [hdiag]
    let inst : Subsingleton (Z j) := hs j hj
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun x => (congrArg (ι' j).hom (Subsingleton.elim x 0)).trans (map_zero _)

private theorem sum_component_maps {ι : Type} (M : ι → Q.Rep k) (i : ι) :
    ∃ u : Map (M i) (sum M), ∃ p : Map (sum M) (M i),
      (∀ v, u.app v = Sigma.ι (fun j => (M j).obj v) i) ∧
      (∀ v, p.app v = Sigma.desc fun j => if h : j = i then
        eqToHom (congrArg (fun j => (M j).obj v) h) else 0) ∧
      ∀ v, u.app v ≫ p.app v = 𝟙 _ := by
  let Z (v : Q.Vertex) (j : ι) := (M j).obj v
  let U (v : Q.Vertex) (j : ι) : Z v j ⟶ (sum M).obj v := Sigma.ι (Z v) j
  let P (v : Q.Vertex) : (sum M).obj v ⟶ Z v i := Sigma.desc fun j => if h : j = i then
    eqToHom (congrArg (Z v) h) else 0
  have hp (v : Q.Vertex) (j : ι) : U v j ≫ P v = if h : j = i then eqToHom (congrArg (Z v) h) else 0 :=
    Sigma.ι_comp_desc _ _
  have hU (a : Q.Arrow) (j : ι) : U (Q.source a) j ≫ (sum M).map a = (M j).map a ≫ U (Q.target a) j :=
    Sigma.ι_comp_desc _ _
  have hP (a : Q.Arrow) : (sum M).map a ≫ P (Q.target a) = P (Q.source a) ≫ (M i).map a := by
    apply Sigma.hom_ext
    intro j
    change U (Q.source a) j ≫ ((sum M).map a ≫ P (Q.target a)) =
      U (Q.source a) j ≫ (P (Q.source a) ≫ (M i).map a)
    rw [← Category.assoc, hU, Category.assoc, hp, ← Category.assoc (U (Q.source a) j), hp]
    by_cases h : j = i
    · subst j
      simp only [dite_eq_left rfl, eqToHom_refl, Category.id_comp]
      exact Category.comp_id ((M i).map a)
    · rw [dite_eq_right h, dite_eq_right h, comp_zero, zero_comp]
  exact ⟨⟨fun v => U v i, fun a => (hU a i).symm⟩, ⟨P, hP⟩, fun _ => rfl, fun _ => rfl,
    fun v => (hp v i).trans (by rw [dite_eq_left rfl]; rfl)⟩

private theorem sum_summand_pfd {ι : Type} (M : ι → Q.Rep k) (hM : (sum M).PFD) (i : ι) : (M i).PFD := by
  obtain ⟨u, p, _, _, hp⟩ := sum_component_maps M i
  intro v
  let inst : Module.Finite k ((sum M).obj v) := hM v
  apply Module.Finite.of_surjective (p.app v).hom
  intro x
  exact ⟨(u.app v).hom x, congrArg (fun f : (M i).obj v ⟶ (M i).obj v => f.hom x) (hp v)⟩

private theorem rep_comp_map {L M N : Q.Rep k} (F : Map L M) (G : Map M N) :
    ∃ H : Map L N, ∀ v, H.app v = F.app v ≫ G.app v := by
  refine ⟨⟨fun v => F.app v ≫ G.app v, ?_⟩, fun _ => rfl⟩
  intro a
  rw [← Category.assoc, F.comm, Category.assoc, G.comm, Category.assoc]

private theorem rep_inverse_map {M N : Q.Rep k} (e : Iso M N) :
    ∃ G : Map N M, (∀ v, e.toMap.app v ≫ G.app v = 𝟙 _) ∧ (∀ v, G.app v ≫ e.toMap.app v = 𝟙 _) := by
  let inst (v : Q.Vertex) : IsIso (e.toMap.app v) := e.isIso v
  refine ⟨⟨fun v => inv (e.toMap.app v), ?_⟩, fun v => IsIso.hom_inv_id _, fun v => IsIso.inv_hom_id _⟩
  intro a
  apply ModuleCat.hom_ext
  exact LinearMap.ext (iso_inv_transfer M N e a)

private theorem rep_section_iso {M N : Q.Rep k} (F : Map M N) (G : Map N M)
    (hn : ¬M.IsZero) (hc : ∀ v, IsIso (F.app v ≫ G.app v))
    (htriv : ∀ H : Map N N, (∀ v, H.app v ≫ H.app v = H.app v) →
      (∀ v, H.app v = 0) ∨ ∀ v, H.app v = 𝟙 _) : ∀ v, IsIso (F.app v) := by
  obtain ⟨C, hh⟩ := rep_comp_map F G
  let e : Iso M M := ⟨C, fun v => hh v ▸ hc v⟩
  obtain ⟨D, hd, _⟩ := rep_inverse_map e
  obtain ⟨G', hg⟩ := rep_comp_map G D
  have hfg (v : Q.Vertex) : F.app v ≫ G'.app v = 𝟙 _ := by
    rw [hg, ← Category.assoc, ← hh]
    exact hd v
  obtain ⟨E, he⟩ := rep_comp_map G' F
  have hE (v : Q.Vertex) : E.app v ≫ E.app v = E.app v := by
    rw [he, Category.assoc, ← Category.assoc (F.app v), hfg, Category.id_comp]
  rcases htriv E hE with hz | hi
  · exfalso
    apply hn
    intro v
    have hz' : G'.app v ≫ F.app v = 0 := (he v).symm.trans (hz v)
    have hF : F.app v = 0 := by
      have h := congrArg (F.app v ≫ ·) hz'
      rwa [← Category.assoc, hfg, Category.id_comp, comp_zero] at h
    have hi0 : (𝟙 (M.obj v) : M.obj v ⟶ M.obj v) = 0 := by rw [← hfg, hF, zero_comp]
    have hz0 (x : M.obj v) : x = 0 := congrArg (fun f : M.obj v ⟶ M.obj v => f.hom x) hi0
    exact ⟨fun x y => (hz0 x).trans (hz0 y).symm⟩
  · intro v
    let e' : M.obj v ≅ N.obj v := ⟨F.app v, G'.app v, hfg v, (he v).symm.trans (hi v)⟩
    exact e'.isIso_hom

private theorem moduleCat_isIso_of_end_isUnit (M : ModuleCat k) (f : Module.End k M) (h : IsUnit f) :
    IsIso (ModuleCat.ofHom f) := by
  rcases h with ⟨u, rfl⟩
  let e : M ≃ₗ[k] M := LinearEquiv.ofLinearMap (↑u : Module.End k M) (↑u⁻¹ : Module.End k M)
    (show (↑u : Module.End k M) * (↑u⁻¹ : Module.End k M) = 1 from u.mul_inv)
    (show (↑u⁻¹ : Module.End k M) * (↑u : Module.End k M) = 1 from u.inv_mul)
  exact e.toModuleIso.isIso_hom

private theorem pfd_endo_sum_has_iso {ι : Type} (M : Q.Rep k) (hM : M.PFD) (hzero : ¬M.IsZero)
    (htriv : ∀ F : Map M M, (∀ v, F.app v ≫ F.app v = F.app v) →
      (∀ v, F.app v = 0) ∨ ∀ v, F.app v = 𝟙 _)
    (F : ι → Map M M) (s : Finset ι) (hs : ∀ v, IsIso (∑ i ∈ s, (F i).app v)) :
    ∃ i ∈ s, ∀ v, IsIso ((F i).app v) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exfalso
    apply hzero
    intro v
    have h : IsIso (0 : M.obj v ⟶ M.obj v) := by simpa only [Finset.sum_empty] using hs v
    letI := h
    have hz : (𝟙 (M.obj v) : M.obj v ⟶ M.obj v) = 0 := (IsIso.hom_inv_id (0 : M.obj v ⟶ M.obj v)).symm.trans zero_comp
    have hx (x : M.obj v) : x = 0 := congrArg (fun f : M.obj v ⟶ M.obj v => f.hom x) hz
    exact ⟨fun x y => (hx x).trans (hx y).symm⟩
  | insert i s hi ih =>
    by_cases H : ∀ v, IsIso ((F i).app v)
    · exact ⟨i, Finset.mem_insert_self i s, H⟩
    let T : Map M M := ⟨fun v => ∑ j ∈ insert i s, (F j).app v, fun a => by
      rw [Preadditive.comp_sum, Preadditive.sum_comp]
      exact Finset.sum_congr rfl fun j _ => (F j).comm a⟩
    let instT (v : Q.Vertex) : IsIso (T.app v) := hs v
    let e : Iso M M := ⟨T, instT⟩
    have hinv (a : Q.Arrow) : M.map a ≫ inv (T.app (Q.target a)) = inv (T.app (Q.source a)) ≫ M.map a := by
      apply ModuleCat.hom_ext
      exact LinearMap.ext fun x => iso_inv_transfer M M e a x
    let R : Map M M := ⟨fun v => (F i).app v ≫ inv (T.app v), fun a => by
      rw [← Category.assoc, (F i).comm a, Category.assoc, hinv, Category.assoc]⟩
    have hR : ¬ (∀ v, IsIso (R.app v)) := by
      intro h
      apply H
      intro v
      let instR : IsIso (R.app v) := h v
      have he : (F i).app v = R.app v ≫ T.app v := (Category.comp_id _).symm.trans (by
        change _ = ((F i).app v ≫ inv (T.app v)) ≫ T.app v
        rw [Category.assoc, IsIso.inv_hom_id])
      rw [he]
      infer_instance
    have hn := (pfd_endo_dichotomy M hM htriv R).resolve_left hR
    have hrest (v : Q.Vertex) : IsIso (∑ j ∈ s, (F j).app v) := by
      have h1 : IsIso (𝟙 (M.obj v) - R.app v) := moduleCat_isIso_of_end_isUnit (M.obj v)
        (1 - (R.app v).hom) (hn v).isUnit_one_sub
      let inst1 : IsIso (𝟙 (M.obj v) - R.app v) := h1
      have he : ∑ j ∈ s, (F j).app v = (𝟙 (M.obj v) - R.app v) ≫ T.app v := by
        rw [Preadditive.sub_comp, Category.id_comp]
        change _ = T.app v - (((F i).app v ≫ inv (T.app v)) ≫ T.app v)
        rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
        change _ = (∑ j ∈ insert i s, (F j).app v) - (F i).app v
        rw [Finset.sum_insert hi, add_sub_cancel_left]
      rw [he]
      infer_instance
    obtain ⟨j, hj, h⟩ := ih hrest
    exact ⟨j, Finset.mem_insert_of_mem hj, h⟩

private theorem pfd_sum_match {I J : Type} (A : I → Q.Rep k) (B : J → Q.Rep k)
    (hA : (sum A).PFD) (hB : (sum B).PFD) (e : Iso (sum A) (sum B))
    (i : I) (hn : ¬ (A i).IsZero)
    (htA : ∀ F : Map (A i) (A i), (∀ v, F.app v ≫ F.app v = F.app v) →
      (∀ v, F.app v = 0) ∨ ∀ v, F.app v = 𝟙 _)
    (htB : ∀ j, ∀ F : Map (B j) (B j), (∀ v, F.app v ≫ F.app v = F.app v) →
      (∀ v, F.app v = 0) ∨ ∀ v, F.app v = 𝟙 _) :
    ∃ j, ∃ F : Map (A i) (B j), ∃ G : Map (B j) (A i),
      (∀ v, F.app v = Sigma.ι (fun l => (A l).obj v) i ≫ e.toMap.app v ≫
        Sigma.desc (fun l => if h : l = j then eqToHom (congrArg (fun l => (B l).obj v) h) else 0)) ∧
      (∀ v, IsIso (F.app v)) ∧ ∀ v, IsIso (F.app v ≫ G.app v) := by
  classical
  obtain ⟨v, hv⟩ := not_forall.mp hn
  obtain ⟨s, hs, hr⟩ := sum_finite_resolution B hB v
  obtain ⟨U, P, hU, _, hUP⟩ := sum_component_maps A i
  obtain ⟨G', hGG', _⟩ := rep_inverse_map e
  choose V S hV hS hVS using sum_component_maps B
  obtain ⟨X, hX⟩ := rep_comp_map U e.toMap
  obtain ⟨Y, hY⟩ := rep_comp_map G' P
  choose F hF using fun j => rep_comp_map X (S j)
  choose G hG using fun j => rep_comp_map (V j) Y
  choose E hE using fun j => rep_comp_map (F j) (G j)
  let T : Map (A i) (A i) := ⟨fun w => ∑ j ∈ s, (E j).app w, fun a => by
    rw [Preadditive.comp_sum, Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun j _ => (E j).comm a⟩
  have hTv : T.app v = 𝟙 _ := by
    change ∑ j ∈ s, (E j).app v = _
    calc
      _ = X.app v ≫ (∑ j ∈ s, (S j).app v ≫ (V j).app v) ≫ Y.app v := by
        rw [Preadditive.sum_comp, Preadditive.comp_sum]
        exact Finset.sum_congr rfl (fun j _ => by rw [hE, hF, hG]; simp only [Category.assoc])
      _ = X.app v ≫ Y.app v := by
        have hh : ∑ j ∈ s, (S j).app v ≫ (V j).app v = 𝟙 _ := (Finset.sum_congr rfl fun j _ => by rw [hS, hV]).trans hr
        rw [hh, Category.id_comp]
      _ = 𝟙 _ := by rw [hX, hY, Category.assoc, ← Category.assoc (e.toMap.app v), hGG', Category.id_comp, hUP]
  have hTv' : ¬ IsNilpotent (T.app v).hom := by
    intro h
    apply hv
    have h0 : IsNilpotent (1 : Module.End k ((A i).obj v)) := by
      have he : (T.app v).hom = (1 : Module.End k ((A i).obj v)) := congrArg (fun f : (A i).obj v ⟶ (A i).obj v => f.hom) hTv
      exact he ▸ h
    obtain ⟨n, hh⟩ := h0
    rw [one_pow] at hh
    have hh' (x : (A i).obj v) : x = 0 := congrArg (fun f : Module.End k ((A i).obj v) => f x) hh
    exact ⟨fun x y => (hh' x).trans (hh' y).symm⟩
  have hPFD := sum_summand_pfd A hA i
  have hT := (pfd_endo_dichotomy (A i) hPFD htA T).resolve_right (fun h => hTv' (h v))
  obtain ⟨j, _, hj⟩ := pfd_endo_sum_has_iso (A i) hPFD hn htA E s hT
  have hc (w : Q.Vertex) : IsIso ((F j).app w ≫ (G j).app w) := (hE j w) ▸ hj w
  refine ⟨j, F j, G j, ?_, rep_section_iso (F j) (G j) hn hc (htB j), hc⟩
  intro w
  rw [hF, hX, Category.assoc, hU, hS]
  rfl

private theorem sum_component_complement {I : Type} (A : I → Q.Rep k) (i : I) :
    let A' := fun l : {l : I // l ≠ i} => A l.val;
    ∃ U : Map (A i) (sum A), ∃ P : Map (sum A) (A i),
    ∃ V : Map (sum A') (sum A), ∃ S : Map (sum A) (sum A'),
      (∀ v, U.app v = Sigma.ι (fun l => (A l).obj v) i) ∧
      (∀ v, P.app v = Sigma.desc (fun l => if h : l = i then
        eqToHom (congrArg (fun l => (A l).obj v) h) else 0)) ∧
      (∀ v, U.app v ≫ P.app v = 𝟙 _) ∧
      (∀ v, V.app v ≫ S.app v = 𝟙 _) ∧
      (∀ v, U.app v ≫ S.app v = 0) ∧
      (∀ v, V.app v ≫ P.app v = 0) ∧
      (∀ v, P.app v ≫ U.app v + S.app v ≫ V.app v = 𝟙 _) := by
  classical
  let I' := {l : I // l ≠ i}
  let A' (l : I') := A l.val
  let Z (v : Q.Vertex) (j : I) := (A j).obj v
  let Z' (v : Q.Vertex) (j : I') := (A' j).obj v
  let ι (v : Q.Vertex) (j : I) : Z v j ⟶ (sum A).obj v := Sigma.ι (Z v) j
  let ι' (v : Q.Vertex) (j : I') : Z' v j ⟶ (sum A').obj v := Sigma.ι (Z' v) j
  let V (v : Q.Vertex) : (sum A').obj v ⟶ (sum A).obj v := Sigma.desc fun j : I' => ι v j.val
  let S (v : Q.Vertex) : (sum A).obj v ⟶ (sum A').obj v :=
    Sigma.desc fun j : I => if h : j ≠ i then ι' v ⟨j, h⟩ else 0
  obtain ⟨U, P, hU, hP, hUP⟩ := sum_component_maps A i
  have hv (v : Q.Vertex) (j : I') : ι' v j ≫ V v = ι v j.val := Sigma.ι_comp_desc _ _
  have hs (v : Q.Vertex) (j : I) : ι v j ≫ S v = if h : j ≠ i then ι' v ⟨j, h⟩ else 0 :=
    Sigma.ι_comp_desc _ _
  have hp (v : Q.Vertex) (j : I) : ι v j ≫ P.app v = if h : j = i then
      eqToHom (congrArg (Z v) h) else 0 := by rw [hP]; exact Sigma.ι_comp_desc _ _
  have hm (a : Q.Arrow) (j : I) : ι (Q.source a) j ≫ (sum A).map a =
      (A j).map a ≫ ι (Q.target a) j := Sigma.ι_comp_desc _ _
  have hm' (a : Q.Arrow) (j : I') : ι' (Q.source a) j ≫ (sum A').map a =
      (A j.val).map a ≫ ι' (Q.target a) j := Sigma.ι_comp_desc _ _
  have hV (a : Q.Arrow) : (sum A').map a ≫ V (Q.target a) = V (Q.source a) ≫ (sum A).map a := by
    apply Sigma.hom_ext
    intro j
    change ι' (Q.source a) j ≫ ((sum A').map a ≫ V (Q.target a)) =
      ι' (Q.source a) j ≫ (V (Q.source a) ≫ (sum A).map a)
    rw [← Category.assoc, hm', Category.assoc, hv, ← Category.assoc (ι' (Q.source a) j), hv, hm]
  have hS (a : Q.Arrow) : (sum A).map a ≫ S (Q.target a) = S (Q.source a) ≫ (sum A').map a := by
    apply Sigma.hom_ext
    intro j
    change ι (Q.source a) j ≫ ((sum A).map a ≫ S (Q.target a)) =
      ι (Q.source a) j ≫ (S (Q.source a) ≫ (sum A').map a)
    rw [← Category.assoc, hm, Category.assoc, hs, ← Category.assoc (ι (Q.source a) j), hs]
    by_cases h : j = i
    · rw [dite_eq_right (not_not_intro h), dite_eq_right (not_not_intro h), comp_zero, zero_comp]
    · rw [dite_eq_left h, dite_eq_left h, hm']
  refine ⟨U, P, ⟨V, hV⟩, ⟨S, hS⟩, hU, hP, hUP, ?_, ?_, ?_, ?_⟩
  · intro v
    apply Sigma.hom_ext
    intro j
    change ι' v j ≫ (V v ≫ S v) = ι' v j ≫ 𝟙 _
    rw [← Category.assoc, hv, hs, dite_eq_left j.property, Category.comp_id]
  · intro v
    change U.app v ≫ S v = 0
    exact (congrArg (· ≫ S v) (hU v)).trans ((hs v i).trans (dite_eq_right (not_not_intro rfl)))
  · intro v
    change V v ≫ P.app v = 0
    apply Sigma.hom_ext
    intro j
    change ι' v j ≫ (V v ≫ P.app v) = ι' v j ≫ 0
    rw [← Category.assoc, hv, hp, dite_eq_right j.property, comp_zero]
  · intro v
    change P.app v ≫ U.app v + S v ≫ V v = 𝟙 _
    apply Sigma.hom_ext
    intro j
    change ι v j ≫ (P.app v ≫ U.app v + S v ≫ V v) = ι v j ≫ 𝟙 _
    rw [Preadditive.comp_add, ← Category.assoc, hp, ← Category.assoc, hs, Category.comp_id]
    by_cases h : j = i
    · subst j
      rw [dite_eq_left rfl, dite_eq_right (not_not_intro rfl), zero_comp, add_zero, eqToHom_refl, Category.id_comp]
      exact hU v
    · rw [dite_eq_right h, dite_eq_left h, zero_comp, zero_add, hv]

private theorem rep_pfd_of_retract {M N : Q.Rep k} (hM : M.PFD) (F : Map N M) (G : Map M N)
    (h : ∀ v, F.app v ≫ G.app v = 𝟙 _) : N.PFD := by
  intro v
  let inst : Module.Finite k (M.obj v) := hM v
  apply Module.Finite.of_surjective (G.app v).hom
  intro x
  exact ⟨(F.app v).hom x, congrArg (fun f : N.obj v ⟶ N.obj v => f.hom x) (h v)⟩

private theorem pfd_sum_cancel {I J : Type} (A : I → Q.Rep k) (B : J → Q.Rep k)
    (e : Iso (sum A) (sum B)) (i : I) (j : J) (F : Map (A i) (B j))
    (hF : ∀ v, F.app v = Sigma.ι (fun l => (A l).obj v) i ≫ e.toMap.app v ≫
      Sigma.desc (fun l => if h : l = j then eqToHom (congrArg (fun l => (B l).obj v) h) else 0))
    (hI : ∀ v, IsIso (F.app v)) :
    Nonempty (Iso (sum fun l : {l : I // l ≠ i} => A l.val) (sum fun l : {l : J // l ≠ j} => B l.val)) := by
  let A' (l : {l : I // l ≠ i}) := A l.val
  let B' (l : {l : J // l ≠ j}) := B l.val
  obtain ⟨U, P, V, S, hU, hP, hUP, hVS, hUS, hVP, hA⟩ := sum_component_complement A i
  obtain ⟨U', P', V', S', hU', hP', hUP', hVS', hUS', hVP', hB⟩ := sum_component_complement B j
  obtain ⟨G, hFG, hGF⟩ := rep_inverse_map (⟨F, hI⟩ : Iso (A i) (B j))
  obtain ⟨D, hED, hDE⟩ := rep_inverse_map e
  let E := e.toMap
  change (∀ v, F.app v ≫ G.app v = 𝟙 _) at hFG
  change (∀ v, G.app v ≫ F.app v = 𝟙 _) at hGF
  change (∀ v, E.app v ≫ D.app v = 𝟙 _) at hED
  change (∀ v, D.app v ≫ E.app v = 𝟙 _) at hDE
  have hPivot (v : Q.Vertex) : U.app v ≫ E.app v ≫ P'.app v = F.app v := by
    rw [hF, hU, hP']
    rfl
  obtain ⟨EP, hEP⟩ := rep_comp_map E P'
  obtain ⟨EPG, hEPG⟩ := rep_comp_map EP G
  obtain ⟨EPGU, hEPGU⟩ := rep_comp_map EPG U
  obtain ⟨T, hT⟩ := rep_comp_map EPGU E
  let H : Map (sum A) (sum B) := ⟨fun v => E.app v - T.app v, fun a => by
    rw [Preadditive.comp_sub, Preadditive.sub_comp, E.comm, T.comm]⟩
  have hHdef (v : Q.Vertex) : H.app v =
      E.app v - E.app v ≫ P'.app v ≫ G.app v ≫ U.app v ≫ E.app v := by
    change E.app v - T.app v = _
    rw [hT, hEPGU, hEPG, hEP]
    simp only [Category.assoc]
  have hHp (v : Q.Vertex) : H.app v ≫ P'.app v = 0 := by
    rw [hHdef, Preadditive.sub_comp]
    simp only [Category.assoc, hPivot]
    rw [hGF, Category.comp_id, sub_self]
  have hUh (v : Q.Vertex) : U.app v ≫ H.app v = 0 := by
    rw [hHdef, Preadditive.comp_sub]
    have hr := congrArg (· ≫ G.app v ≫ U.app v ≫ E.app v) (hPivot v)
    simp only [Category.assoc] at hr
    rw [hr, ← Category.assoc (F.app v), hFG, Category.id_comp, sub_self]
  have hH' (v : Q.Vertex) : H.app v ≫ S'.app v ≫ V'.app v = H.app v := by
    have he := congrArg (H.app v ≫ ·) (hB v)
    rw [Preadditive.comp_add, ← Category.assoc (H.app v) (P'.app v), hHp, zero_comp, zero_add,
      Category.comp_id] at he
    exact he
  have hH (v : Q.Vertex) : S.app v ≫ V.app v ≫ H.app v = H.app v := by
    have he := congrArg (· ≫ H.app v) (hA v)
    simpa only [Preadditive.add_comp, Category.assoc, hUh, comp_zero, zero_add, Category.id_comp] using he
  have hH'a (v : Q.Vertex) {C : ModuleCat k} (f : (sum B).obj v ⟶ C) :
      H.app v ≫ S'.app v ≫ V'.app v ≫ f = H.app v ≫ f := by
    simpa only [Category.assoc] using congrArg (· ≫ f) (hH' v)
  have hHa (v : Q.Vertex) {C : ModuleCat k} (f : (sum B).obj v ⟶ C) :
      S.app v ≫ V.app v ≫ H.app v ≫ f = H.app v ≫ f := by
    simpa only [Category.assoc] using congrArg (· ≫ f) (hH v)
  obtain ⟨X, hX⟩ := rep_comp_map V H
  obtain ⟨Y, hY⟩ := rep_comp_map V' D
  obtain ⟨K, hK⟩ := rep_comp_map X S'
  obtain ⟨L, hL⟩ := rep_comp_map Y S
  refine ⟨⟨K, fun v => ?_⟩⟩
  have hKL : K.app v ≫ L.app v = 𝟙 _ := by
    rw [hK, hL, hX, hY]
    simp only [Category.assoc, hH'a]
    rw [hHdef, Preadditive.sub_comp, Preadditive.comp_sub]
    simp only [Category.assoc]
    have hEDS : E.app v ≫ D.app v ≫ S.app v = S.app v := by
      rw [← Category.assoc, hED, Category.id_comp]
    simp only [hEDS, hUS, comp_zero, sub_zero, hVS]
  have hLK : L.app v ≫ K.app v = 𝟙 _ := by
    rw [hK, hL, hX, hY]
    simp only [Category.assoc, hHa]
    rw [hHdef, Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.comp_sub]
    simp only [Category.assoc]
    have hDEa {C : ModuleCat k} (f : (sum B).obj v ⟶ C) : D.app v ≫ E.app v ≫ f = f := by
      rw [← Category.assoc, hDE, Category.id_comp]
    have hVPa {C : ModuleCat k} (f : (B j).obj v ⟶ C) : V'.app v ≫ P'.app v ≫ f = 0 := by
      rw [← Category.assoc, hVP', zero_comp]
    simp only [hDEa, hVS', hVPa, sub_zero]
  exact (⟨K.app v, L.app v, hKL, hLK⟩ : (sum A').obj v ≅ (sum B').obj v).isIso_hom

private theorem rep_iso_reverse {M N : Q.Rep k} (e : Iso M N) : Nonempty (Iso N M) := by
  obtain ⟨G, hf, hg⟩ := rep_inverse_map e
  exact ⟨⟨G, fun v => (⟨G.app v, e.toMap.app v, hg v, hf v⟩ : N.obj v ≅ M.obj v).isIso_hom⟩⟩

private theorem rep_iso_trans {L M N : Q.Rep k} (e : Iso L M) (f : Iso M N) : Nonempty (Iso L N) := by
  obtain ⟨F, hF⟩ := rep_comp_map e.toMap f.toMap
  refine ⟨⟨F, fun v => ?_⟩⟩
  let instE : IsIso (e.toMap.app v) := e.isIso v
  let instF : IsIso (f.toMap.app v) := f.isIso v
  rw [hF]
  infer_instance

private theorem rep_iso_subsingleton_iff {M N : Q.Rep k} (e : Iso M N) (v : Q.Vertex) :
    Subsingleton (M.obj v) ↔ Subsingleton (N.obj v) := by
  let instE : IsIso (e.toMap.app v) := e.isIso v
  let E := (asIso (e.toMap.app v)).toLinearEquiv
  exact ⟨fun h => E.surjective.subsingleton, fun h => E.injective.subsingleton⟩

private theorem sum_class_finite {I : Type} (A : I → Q.Rep k) (hA : (sum A).PFD) (R : Q.Rep k)
    (v : Q.Vertex) (hv : ¬ Subsingleton (R.obj v)) : Finite {i : I // Nonempty (Iso (A i) R)} := by
  obtain ⟨s, hs, _⟩ := sum_finite_resolution A hA v
  have hm (i : {i : I // Nonempty (Iso (A i) R)}) : i.val ∈ s := by
    by_contra hn
    obtain ⟨e⟩ := i.property
    exact hv ((rep_iso_subsingleton_iff e v).mp (hs i.val hn))
  exact Finite.of_injective (fun i => (⟨i.val, hm i⟩ : ↥s))
    (fun _ _ h => Subtype.ext (congrArg (fun j : ↥s => j.val) h))

private theorem class_card_remove {I : Type} (p : I → Prop) (i : I) (hi : p i) [Finite {j // p j}] :
    Nat.card {j // p j} = 1 + Nat.card {j : {j : I // j ≠ i} // p j.val} := by
  classical
  let C := {j // p j}
  let D := {j : {j : I // j ≠ i} // p j.val}
  let q (j : C) := j.val = i
  let g : {j : C // q j} ≃ PUnit := ⟨fun _ => PUnit.unit, fun _ => ⟨⟨i, hi⟩, rfl⟩,
    fun j => Subtype.ext (Subtype.ext j.property.symm), fun _ => rfl⟩
  let E : {j : C // ¬ q j} ≃ D := ⟨fun j => ⟨⟨j.val.val, j.property⟩, j.val.property⟩,
    fun j => ⟨⟨j.val.val, j.property⟩, j.val.property⟩, fun _ => rfl, fun _ => rfl⟩
  let inst : Finite D := Finite.of_equiv _ E
  rw [← Nat.card_congr (Equiv.sumCompl q), Nat.card_sum, Nat.card_congr g, Nat.card_congr E]
  exact congrArg (· + Nat.card D) (Nat.card_unique (α := PUnit))

private theorem pfd_class_card {I J : Type} (A : I → Q.Rep k) (B : J → Q.Rep k)
    (hA : (sum A).PFD) (hB : (sum B).PFD) (e : Iso (sum A) (sum B)) (R : Q.Rep k)
    (v : Q.Vertex) (hv : ¬ Subsingleton (R.obj v))
    (htA : ∀ i, ∀ F : Map (A i) (A i), (∀ w, F.app w ≫ F.app w = F.app w) →
      (∀ w, F.app w = 0) ∨ ∀ w, F.app w = 𝟙 _)
    (htB : ∀ j, ∀ F : Map (B j) (B j), (∀ w, F.app w ≫ F.app w = F.app w) →
      (∀ w, F.app w = 0) ∨ ∀ w, F.app w = 𝟙 _) :
    Nat.card {i : I // Nonempty (Iso (A i) R)} = Nat.card {j : J // Nonempty (Iso (B j) R)} := by
  classical
  let pA (i : I) := Nonempty (Iso (A i) R)
  let pB (j : J) := Nonempty (Iso (B j) R)
  change Nat.card {i : I // pA i} = Nat.card {j : J // pB j}
  generalize hn : Nat.card {i : I // pA i} = n
  induction n using Nat.strong_induction_on generalizing I J with
  | ind n ih =>
    let instA := sum_class_finite A hA R v hv
    let instB := sum_class_finite B hB R v hv
    by_cases ha : Nonempty {i : I // pA i}
    · obtain ⟨⟨i, ⟨eI⟩⟩⟩ := ha
      have hni : ¬ (A i).IsZero := fun h => hv ((rep_iso_subsingleton_iff eI v).mp (h v))
      obtain ⟨j, F, _, hF, hIso, _⟩ := pfd_sum_match A B hA hB e i hni (htA i) htB
      obtain ⟨eJI⟩ := rep_iso_reverse (⟨F, hIso⟩ : Iso (A i) (B j))
      have hJ : pB j := rep_iso_trans eJI eI
      obtain ⟨e'⟩ := pfd_sum_cancel A B e i j F hF hIso
      obtain ⟨_, _, VA, SA, _, _, _, hVA, _, _, _⟩ := sum_component_complement A i
      obtain ⟨_, _, VB, SB, _, _, _, hVB, _, _, _⟩ := sum_component_complement B j
      have hA' := rep_pfd_of_retract hA VA SA hVA
      have hB' := rep_pfd_of_retract hB VB SB hVB
      have hca := class_card_remove pA i ⟨eI⟩
      have hcb := class_card_remove pB j hJ
      have hlt : Nat.card {l : {l : I // l ≠ i} // pA l.val} < n := by omega
      have hcr := ih _ hlt (fun l : {l : I // l ≠ i} => A l.val) (fun l : {l : J // l ≠ j} => B l.val)
        hA' hB' e' (fun l => htA l.val) (fun l => htB l.val) rfl
      exact hn.symm.trans (hca.trans ((congrArg (1 + ·) hcr).trans hcb.symm))
    · have hb : ¬ Nonempty {j : J // pB j} := by
        rintro ⟨⟨j, ⟨eJ⟩⟩⟩
        have hnj : ¬ (B j).IsZero := fun h => hv ((rep_iso_subsingleton_iff eJ v).mp (h v))
        obtain ⟨e'⟩ := rep_iso_reverse e
        obtain ⟨i, F, _, _, hI, _⟩ := pfd_sum_match B A hB hA e' j hnj (htB j) htA
        obtain ⟨eIJ⟩ := rep_iso_reverse (⟨F, hI⟩ : Iso (B j) (A i))
        exact ha ⟨⟨i, rep_iso_trans eIJ eJ⟩⟩
      exact hn.symm.trans (((Nat.card_eq_zero).mpr (Or.inl (not_nonempty_iff.mp ha))).trans
        ((Nat.card_eq_zero).mpr (Or.inl (not_nonempty_iff.mp hb))).symm)

private theorem pfd_sum_unique {I J : Type} (A : I → Q.Rep k) (B : J → Q.Rep k)
    (hA : (sum A).PFD) (hB : (sum B).PFD) (e : Iso (sum A) (sum B))
    (hnA : ∀ i, ¬ (A i).IsZero) (hnB : ∀ j, ¬ (B j).IsZero)
    (htA : ∀ i, ∀ F : Map (A i) (A i), (∀ w, F.app w ≫ F.app w = F.app w) →
      (∀ w, F.app w = 0) ∨ ∀ w, F.app w = 𝟙 _)
    (htB : ∀ j, ∀ F : Map (B j) (B j), (∀ w, F.app w ≫ F.app w = F.app w) →
      (∀ w, F.app w = 0) ∨ ∀ w, F.app w = 𝟙 _) :
    ∃ E : I ≃ J, ∀ i, Nonempty (Iso (A i) (B (E i))) := by
  classical
  let D := Sum.elim A B
  let S : Setoid (I ⊕ J) := ⟨fun l m => Nonempty (Iso (D l) (D m)),
    fun l => ⟨⟨⟨fun _ => 𝟙 _, fun _ => by rw [Category.comp_id, Category.id_comp]⟩, fun _ => inferInstance⟩⟩,
    fun ⟨e⟩ => rep_iso_reverse e, fun ⟨e⟩ ⟨f⟩ => rep_iso_trans e f⟩
  let f (i : I) : Quotient S := Quotient.mk S (Sum.inl i)
  let g (j : J) : Quotient S := Quotient.mk S (Sum.inr j)
  have h (c : Quotient S) : Nonempty ({i : I // f i = c} ≃ {j : J // g j = c}) := by
    induction c using Quotient.inductionOn with
    | _ l =>
      have hn : ¬ (D l).IsZero := Sum.recOn l hnA hnB
      obtain ⟨v, hv⟩ := not_forall.mp hn
      have hl (i : I) : f i = Quotient.mk S l ↔ Nonempty (Iso (A i) (D l)) := by
        change Quotient.mk S (Sum.inl i) = Quotient.mk S l ↔ S.r (Sum.inl i) l
        exact ⟨@Quotient.exact _ S _ _, @Quotient.sound _ S _ _⟩
      have hr (j : J) : g j = Quotient.mk S l ↔ Nonempty (Iso (B j) (D l)) := by
        change Quotient.mk S (Sum.inr j) = Quotient.mk S l ↔ S.r (Sum.inr j) l
        exact ⟨@Quotient.exact _ S _ _, @Quotient.sound _ S _ _⟩
      let instA := sum_class_finite A hA (D l) v hv
      let instB := sum_class_finite B hB (D l) v hv
      let instAF := Fintype.ofFinite {i : I // Nonempty (Iso (A i) (D l))}
      let instBF := Fintype.ofFinite {j : J // Nonempty (Iso (B j) (D l))}
      have he := pfd_class_card A B hA hB e (D l) v hv htA htB
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at he
      exact ⟨(Equiv.subtypeEquivRight hl).trans ((Fintype.equivOfCardEq he).trans (Equiv.subtypeEquivRight hr).symm)⟩
  let H (c : Quotient S) := Classical.choice (h c)
  refine ⟨Equiv.ofFiberEquiv H, fun i => ?_⟩
  change S.r (Sum.inl i) (Sum.inr (Equiv.ofFiberEquiv H i))
  exact @Quotient.exact _ S _ _ (Equiv.ofFiberEquiv_map H i).symm

/-- Crawley-Boevey, arXiv:1308.6410v2, Theorem 1.4. Pointwise finite atomic decompositions agree up to isomorphism and reindexing. -/
theorem string_classification_unique (hQ : Q.IsString) {I J : Type}
    (A : I → AtomicRep Q k) (B : J → AtomicRep Q k) (hA : (sum fun i => (A i).rep).PFD)
    (hB : (sum fun j => (B j).rep).PFD)
    (h : Nonempty (Iso (sum fun i => (A i).rep) (sum fun j => (B j).rep))) :
    ∃ e : I ≃ J, ∀ i, Nonempty (Iso (A i).rep (B (e i)).rep) := by
  obtain ⟨e⟩ := h
  have ht (D : AtomicRep Q k) (F : Map D.rep D.rep) (hF : ∀ v, F.app v ≫ F.app v = F.app v) :
      (∀ v, F.app v = 0) ∨ ∀ v, F.app v = 𝟙 _ := by
    cases D with
    | string W hW => exact path_idempotent_trivial W hW F hF
    | band W hW C hC => exact cycle_idempotent_trivial W hW C hC F hF
  exact pfd_sum_unique (fun i => (A i).rep) (fun j => (B j).rep) hA hB e
    (fun i => atomic_rep_nonzero (A i)) (fun j => atomic_rep_nonzero (B j))
    (fun i => ht (A i)) (fun j => ht (B j))

/-- Crawley-Boevey, arXiv:1308.6410v2, Theorem 1.1. Strings and primitive finite bands are indecomposable. -/
theorem atomic_indecomposable (hQ : Q.IsString) (A : AtomicRep Q k) : A.rep.Indecomposable := by
  refine rep_indecomposable_of_idempotents A.rep (atomic_rep_nonzero A) ?_
  cases A with
  | string W hW => exact path_idempotent_trivial W hW
  | band W hW B hB => exact cycle_idempotent_trivial W hW B hB

private theorem path_single_hit (W : PathWord Q) (a : Q.Arrow)
    (i : (W.occurrences k).Fiber (Q.source a)) (j : (W.occurrences k).Fiber (Q.target a)) (x : k)
    (h : (W.occurrences k).directed a i.val j.val) :
    (W.occurrences k |>.map a).hom (Finsupp.single i x) = Finsupp.single j x := by
  exact occurrences_single_hit (W.occurrences k) a i j x h
    (fun l hl => Subtype.ext (path_directed_unique W k hl h))

private theorem path_eval_hit (W : PathWord Q) (a : Q.Arrow)
    (i : (W.occurrences k).Fiber (Q.source a)) (j : (W.occurrences k).Fiber (Q.target a))
    (x : (W.occurrences k).Fiber (Q.source a) →₀ k)
    (h : (W.occurrences k).directed a i.val j.val) :
    Finsupp.toFun ((W.occurrences k |>.map a).hom x) j = x i := by
  exact occurrences_eval_hit (W.occurrences k) a i j x h
    (fun l hl => Subtype.ext (path_directed_unique W k hl h))
    (fun l hl => Subtype.ext (path_directed_left_unique W k hl h))

private theorem path_entry_natural (W Z : PathWord Q) (F : Map (W.rep k) (Z.rep k)) (a : Q.Arrow)
    (i : (W.occurrences k).Fiber (Q.source a)) (j : (W.occurrences k).Fiber (Q.target a))
    (p : (Z.occurrences k).Fiber (Q.source a)) (q : (Z.occurrences k).Fiber (Q.target a))
    (hij : (W.occurrences k).directed a i.val j.val) (hpq : (Z.occurrences k).directed a p.val q.val) :
    Finsupp.toFun ((F.app (Q.target a)).hom (Finsupp.single j (1 : k))) q =
      Finsupp.toFun ((F.app (Q.source a)).hom (Finsupp.single i (1 : k))) p := by
  have h := congrArg (fun f : (W.rep k).obj (Q.source a) ⟶ (Z.rep k).obj (Q.target a) =>
    Finsupp.toFun (f.hom (Finsupp.single i (1 : k))) q) (F.comm a)
  change Finsupp.toFun ((F.app (Q.target a)).hom
    ((W.occurrences k |>.map a).hom (Finsupp.single i (1 : k)))) q =
    Finsupp.toFun ((Z.occurrences k |>.map a).hom
      ((F.app (Q.source a)).hom (Finsupp.single i (1 : k)))) q at h
  exact ((congrArg (fun x => Finsupp.toFun ((F.app (Q.target a)).hom x) q)
    (path_single_hit W a i j (1 : k) hij)).symm.trans h).trans
      (path_eval_hit Z a p q _ hpq)

private theorem path_entry_column (W Z : PathWord Q) (F : Map (W.rep k) (Z.rep k)) (a : Q.Arrow)
    (i : (W.occurrences k).Fiber (Q.source a)) (p : (Z.occurrences k).Fiber (Q.source a))
    (q : (Z.occurrences k).Fiber (Q.target a)) (hpq : (Z.occurrences k).directed a p.val q.val)
    (hne : Finsupp.toFun ((F.app (Q.source a)).hom (Finsupp.single i (1 : k))) p ≠ 0) :
    ∃ j : (W.occurrences k).Fiber (Q.target a), (W.occurrences k).directed a i.val j.val := by
  by_contra hmiss
  have hz := (occurrences_map_single (W.occurrences k) a i (1 : k)).trans (dite_eq_right hmiss)
  have h := congrArg (fun f : (W.rep k).obj (Q.source a) ⟶ (Z.rep k).obj (Q.target a) =>
    Finsupp.toFun (f.hom (Finsupp.single i (1 : k))) q) (F.comm a)
  change Finsupp.toFun ((F.app (Q.target a)).hom
    ((W.occurrences k |>.map a).hom (Finsupp.single i (1 : k)))) q =
    Finsupp.toFun ((Z.occurrences k |>.map a).hom
      ((F.app (Q.source a)).hom (Finsupp.single i (1 : k)))) q at h
  apply hne
  exact ((path_eval_hit Z a p q _ hpq).symm.trans h.symm).trans
    (congrArg (fun x : (Z.occurrences k).Fiber (Q.target a) →₀ k => x q)
      ((congrArg (F.app (Q.target a)).hom hz).trans (map_zero _)))

private theorem path_entry_row (W Z : PathWord Q) (F : Map (W.rep k) (Z.rep k)) (a : Q.Arrow)
    (i : (W.occurrences k).Fiber (Q.source a)) (j : (W.occurrences k).Fiber (Q.target a))
    (q : (Z.occurrences k).Fiber (Q.target a)) (hij : (W.occurrences k).directed a i.val j.val)
    (hne : Finsupp.toFun ((F.app (Q.target a)).hom (Finsupp.single j (1 : k))) q ≠ 0) :
    ∃ p : (Z.occurrences k).Fiber (Q.source a), (Z.occurrences k).directed a p.val q.val := by
  by_contra hmiss
  have h := congrArg (fun f : (W.rep k).obj (Q.source a) ⟶ (Z.rep k).obj (Q.target a) =>
    Finsupp.toFun (f.hom (Finsupp.single i (1 : k))) q) (F.comm a)
  change Finsupp.toFun ((F.app (Q.target a)).hom
    ((W.occurrences k |>.map a).hom (Finsupp.single i (1 : k)))) q =
    Finsupp.toFun ((Z.occurrences k |>.map a).hom
      ((F.app (Q.source a)).hom (Finsupp.single i (1 : k)))) q at h
  apply hne
  exact ((congrArg (fun x => Finsupp.toFun ((F.app (Q.target a)).hom x) q)
    (path_single_hit W a i j (1 : k) hij)).symm.trans h).trans
      (occurrences_eval_miss (Z.occurrences k) a q _ (fun p hp => hmiss ⟨p, hp⟩))

private theorem path_inverse_map (W Z : PathWord Q) (e : Iso (W.rep k) (Z.rep k)) :
    ∃ G : Map (Z.rep k) (W.rep k), ∀ v, e.toMap.app v ≫ G.app v = 𝟙 _ := by
  let inst (v : Q.Vertex) : IsIso (e.toMap.app v) := e.isIso v
  refine ⟨⟨fun v => inv (e.toMap.app v), ?_⟩, fun v => IsIso.hom_inv_id _⟩
  intro a
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun x => iso_inv_transfer (W.rep k) (Z.rep k) e a x

private theorem path_pair_at (W Z : PathWord Q) (F : Map (W.rep k) (Z.rep k))
    (G : Map (Z.rep k) (W.rep k)) (hfg : ∀ v, F.app v ≫ G.app v = 𝟙 _)
    (v : Q.Vertex) (i : (W.occurrences k).Fiber v) :
    ∃ j : (Z.occurrences k).Fiber v,
      Finsupp.toFun ((F.app v).hom (Finsupp.single i (1 : k))) j ≠ 0 ∧
      Finsupp.toFun ((G.app v).hom (Finsupp.single j (1 : k))) i ≠ 0 := by
  let p : (Z.occurrences k).Fiber v →₀ k := (F.app v).hom (Finsupp.single i (1 : k))
  let g : ((Z.occurrences k).Fiber v →₀ k) →ₗ[k] k := (Finsupp.lapply i).comp (G.app v).hom
  have hgp : g p = 1 := by
    exact (congrArg (fun f : (W.rep k).obj v ⟶ (W.rep k).obj v =>
      Finsupp.toFun (f.hom (Finsupp.single i (1 : k))) i) (hfg v)).trans Finsupp.single_eq_same
  have hex : ∃ j : (Z.occurrences k).Fiber v, g (Finsupp.single j (p j)) ≠ 0 := by
    by_contra hn
    simp only [not_exists, not_ne_iff] at hn
    apply (one_ne_zero : (1 : k) ≠ 0)
    calc
      (1 : k) = g p := hgp.symm
      _ = g (∑ j ∈ p.support, Finsupp.single j (p j)) := congrArg g p.sum_single.symm
      _ = 0 := by rw [map_sum]; exact Finset.sum_eq_zero fun j _ => hn j
  obtain ⟨j, hj⟩ := hex
  refine ⟨j, ?_, ?_⟩
  · change p j ≠ 0
    intro h0
    apply hj
    rw [h0, Finsupp.single_zero, map_zero]
  · change g (Finsupp.single j (1 : k)) ≠ 0
    intro h0
    apply hj
    have hscale : Finsupp.single j (p j) = (p j) • Finsupp.single j (1 : k) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hscale, map_smul, h0, smul_zero]

private theorem path_mutual_support (W Z : PathWord Q) (e : Iso (W.rep k) (Z.rep k)) :
    ∃ R : W.positions → Z.positions → Prop,
      (∀ i, ∃ j, R i j) ∧ (∀ i j, R i j → W.vertex i = Z.vertex j) ∧
      (∀ a i j i', R i j → (W.occurrences k).directed a i i' →
        ∃ j', (Z.occurrences k).directed a j j' ∧ R i' j') ∧
      (∀ a i j i', R i j → (W.occurrences k).directed a i' i →
        ∃ j', (Z.occurrences k).directed a j' j ∧ R i' j') ∧
      (∀ a i j j', R i j → (Z.occurrences k).directed a j j' →
        ∃ i', (W.occurrences k).directed a i i' ∧ R i' j') ∧
      (∀ a i j j', R i j → (Z.occurrences k).directed a j' j →
        ∃ i', (W.occurrences k).directed a i' i ∧ R i' j') := by
  obtain ⟨G, hfg⟩ := path_inverse_map W Z e
  let F := e.toMap
  let O := W.occurrences k
  let P := Z.occurrences k
  let S (v : Q.Vertex) (i : O.Fiber v) (j : P.Fiber v) : Prop :=
    Finsupp.toFun ((F.app v).hom (Finsupp.single i (1 : k))) j ≠ 0 ∧
    Finsupp.toFun ((G.app v).hom (Finsupp.single j (1 : k))) i ≠ 0
  let R (i : W.positions) (j : Z.positions) : Prop :=
    ∃ h : Z.vertex j = W.vertex i, S (W.vertex i) ⟨i, rfl⟩ ⟨j, h⟩
  have hR (v : Q.Vertex) (i : O.Fiber v) (j : P.Fiber v) : R i.val j.val ↔ S v i j := by
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    change W.vertex i = v at hi
    change Z.vertex j = v at hj
    subst v
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hj, h⟩⟩
  have hv (i : W.positions) (j : Z.positions) (h : R i j) : W.vertex i = Z.vertex j := h.choose.symm
  have hstep (a : Q.Arrow) (i : O.Fiber (Q.source a)) (j : O.Fiber (Q.target a))
      (p : P.Fiber (Q.source a)) (q : P.Fiber (Q.target a))
      (hij : O.directed a i.val j.val) (hpq : P.directed a p.val q.val) :
      S (Q.source a) i p ↔ S (Q.target a) j q := by
    change (_ ≠ 0 ∧ _ ≠ 0) ↔ (_ ≠ 0 ∧ _ ≠ 0)
    rw [path_entry_natural W Z F a i j p q hij hpq, path_entry_natural Z W G a p q i j hpq hij]
  refine ⟨R, ?_, hv, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨j, hj⟩ := path_pair_at W Z F G hfg (W.vertex i) ⟨i, rfl⟩
    exact ⟨j.val, ⟨j.property, hj⟩⟩
  · intro a i p j hr hij
    obtain ⟨hi, hj⟩ := path_directed_vertices W k hij
    let I : O.Fiber (Q.source a) := ⟨i, hi⟩
    let J : O.Fiber (Q.target a) := ⟨j, hj⟩
    let A : P.Fiber (Q.source a) := ⟨p, (hv i p hr).symm.trans hi⟩
    have h := (hR _ I A).mp hr
    obtain ⟨B, hB⟩ := path_entry_column Z W G a A I J hij h.2
    exact ⟨B.val, hB, (hR _ J B).mpr ((hstep a I J A B hij hB).mp h)⟩
  · intro a j q i hr hij
    obtain ⟨hi, hj⟩ := path_directed_vertices W k hij
    let I : O.Fiber (Q.source a) := ⟨i, hi⟩
    let J : O.Fiber (Q.target a) := ⟨j, hj⟩
    let B : P.Fiber (Q.target a) := ⟨q, (hv j q hr).symm.trans hj⟩
    have h := (hR _ J B).mp hr
    obtain ⟨A, hA⟩ := path_entry_row W Z F a I J B hij h.1
    exact ⟨A.val, hA, (hR _ I A).mpr ((hstep a I J A B hij hA).mpr h)⟩
  · intro a i p q hr hpq
    obtain ⟨hp, hq⟩ := path_directed_vertices Z k hpq
    let I : O.Fiber (Q.source a) := ⟨i, (hv i p hr).trans hp⟩
    let A : P.Fiber (Q.source a) := ⟨p, hp⟩
    let B : P.Fiber (Q.target a) := ⟨q, hq⟩
    have h := (hR _ I A).mp hr
    obtain ⟨J, hJ⟩ := path_entry_column W Z F a I A B hpq h.1
    exact ⟨J.val, hJ, (hR _ J B).mpr ((hstep a I J A B hJ hpq).mp h)⟩
  · intro a j q p hr hpq
    obtain ⟨hp, hq⟩ := path_directed_vertices Z k hpq
    let J : O.Fiber (Q.target a) := ⟨j, (hv j q hr).trans hq⟩
    let A : P.Fiber (Q.source a) := ⟨p, hp⟩
    let B : P.Fiber (Q.target a) := ⟨q, hq⟩
    have h := (hR _ J B).mp hr
    obtain ⟨I, hI⟩ := path_entry_row Z W G a A B J hpq h.2
    exact ⟨I.val, hI, (hR _ I A).mpr ((hstep a I J A B hI hpq).mpr h)⟩

private theorem path_raw_bisim (W Z : PathWord Q) (e : Iso (W.rep k) (Z.rep k)) :
    ∃ R : ℤ → ℤ → Prop,
      (∀ i ∈ W.positions, ∃ j, R i j) ∧
      (∀ {i j}, R i j → i ∈ W.positions ∧ j ∈ Z.positions ∧ W.vertexAt i = Z.vertexAt j) ∧
      (∀ {i j i' c}, R i j →
        ((i' = i + 1 ∧ W.letterAt i = some c) ∨ (i = i' + 1 ∧ W.letterAt i' = some c.reverse)) →
        ∃ j', R i' j' ∧
          ((j' = j + 1 ∧ Z.letterAt j = some c) ∨ (j = j' + 1 ∧ Z.letterAt j' = some c.reverse))) ∧
      (∀ {i j j' c}, R i j →
        ((j' = j + 1 ∧ Z.letterAt j = some c) ∨ (j = j' + 1 ∧ Z.letterAt j' = some c.reverse)) →
        ∃ i', R i' j' ∧
          ((i' = i + 1 ∧ W.letterAt i = some c) ∨ (i = i' + 1 ∧ W.letterAt i' = some c.reverse))) := by
  obtain ⟨S, ht, hv, hwo, hwi, hzo, hzi⟩ := path_mutual_support W Z e
  refine ⟨fun i j => ∃ (hi : i ∈ W.positions) (hj : j ∈ Z.positions), S ⟨i, hi⟩ ⟨j, hj⟩, ?_,
    path_raw_relation W Z S hv hwo hwi hzo hzi⟩
  intro i hi
  obtain ⟨j, hj⟩ := ht ⟨i, hi⟩
  exact ⟨j.val, hi, j.property, hj⟩

private theorem path_affine_bisim (W Z : PathWord Q) (e : Iso (W.rep k) (Z.rep k)) : W.Equivalent Z := by
  obtain ⟨R, htotal, hR, hWZ, hZW⟩ := path_raw_bisim W Z e
  let E (X : PathWord Q) (i j : ℤ) (c : Letter Q) : Prop :=
    (j = i + 1 ∧ X.letterAt i = some c) ∨ (i = j + 1 ∧ X.letterAt j = some c.reverse)
  have hEpos (X : PathWord Q) {i j c} (h : E X i j c) : i ∈ X.positions ∧ j ∈ X.positions := by
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · obtain ⟨hi, hj, _⟩ := (path_letterAt_valid X).mp h
      exact ⟨hi, hj⟩
    · obtain ⟨hj, hi, _⟩ := (path_letterAt_valid X).mp h
      exact ⟨hi, hj⟩
  by_cases hex : ∃ r c, E W r (r + 1) c
  · obtain ⟨r, c, hrc⟩ := hex
    obtain ⟨u, hru⟩ := htotal r (hEpos W hrc).1
    obtain ⟨v, hrv, huv⟩ := hWZ hru hrc
    have hrc' : W.letterAt r = some c := by
      rcases hrc with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · omega
    rcases path_affine_cover W Z k R r u v c hru hrv hrc' huv hR hWZ hZW with
      ⟨t, _, _, hv, hl⟩ | ⟨t, _, _, hv, hl⟩
    · exact Or.inl ⟨t, hv, hl⟩
    · exact Or.inr ⟨t, hv, hl⟩
  · obtain ⟨r, hr⟩ := W.nonempty
    obtain ⟨u, hru⟩ := htotal r hr
    have noEdge {i j c} (h : E W i j c) : False := by
      rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact hex ⟨i, c, Or.inl ⟨rfl, h⟩⟩
      · exact hex ⟨j, c.reverse, Or.inl ⟨rfl, h⟩⟩
    have hW (i) (hi : i ∈ W.positions) : i = r := by
      by_contra h
      obtain ⟨n, hn, ha⟩ := path_neighbor_of_two W hr hi h
      obtain ⟨c, hc⟩ := path_usable_edge W hr hn ha
      exact noEdge hc
    have hu := (hR hru).2.1
    have hZ (i) (hi : i ∈ Z.positions) : i = u := by
      by_contra h
      obtain ⟨n, hn, ha⟩ := path_neighbor_of_two Z hu hi h
      obtain ⟨c, hc⟩ := path_usable_edge Z hu hn ha
      obtain ⟨_, _, h⟩ := hZW hru hc
      exact noEdge h
    have hz (X : PathWord Q) (r : ℤ) (hX : ∀ i ∈ X.positions, i = r) (i : ℤ) : X.letterAt i = none := by
      cases e : X.letterAt i with
      | none => rfl
      | some c =>
          obtain ⟨hi, hj, _⟩ := (path_letterAt_valid X).mp e
          have := (hX i hi).trans (hX (i + 1) hj).symm
          omega
    left
    refine ⟨u - r, ?_, fun i => (hz W r hW i).trans (hz Z u hZ _).symm⟩
    intro i
    by_cases h : i = r
    · subst i
      rw [show r + (u - r) = u by omega]
      exact (hR hru).2.2
    · have h₁ : i ∉ W.positions := fun hm => h (hW i hm)
      have h₂ : i + (u - r) ∉ Z.positions := fun hm => h (by have := hZ _ hm; omega)
      simp [PathWord.vertexAt, h₁, h₂]

/-- Crawley-Boevey, arXiv:1308.6410v2, Theorem 1.1. Strings are classified by their words up to translation and reversal. -/
theorem string_iso_iff (hQ : Q.IsString) (W Z : PathWord Q) (hW : ¬ W.Periodic) (hZ : ¬ Z.Periodic) :
    Nonempty (Iso (W.rep k) (Z.rep k)) ↔ W.Equivalent Z := by
  exact ⟨fun ⟨e⟩ => path_affine_bisim W Z e, path_equivalent_iso W Z⟩

private theorem transfer_outgoing_to_path (W : PathWord Q) (Z : CycleWord Q) (B : LaurentSpace k)
    (e : Iso (W.rep k) (Z.rep B)) {a : Q.Arrow}
    (i : (W.occurrences k).Fiber (Q.source a)) (j : (Z.occurrences B).Fiber (Q.source a))
    (l : (Z.occurrences B).Fiber (Q.target a))
    (hj : Finsupp.toFun ((e.toMap.app (Q.source a)).hom (Finsupp.single i (1 : k))) j ≠ 0)
    (hl : (Z.occurrences B).directed a j.val l.val) :
    ∃ u : (W.occurrences k).Fiber (Q.target a), (W.occurrences k).directed a i.val u.val := by
  let O := W.occurrences k
  let P := Z.occurrences B
  by_contra hn
  have h0 : (O.map a).hom (Finsupp.single i (1 : k)) = 0 :=
    (occurrences_map_single O a i (1 : k)).trans (dite_eq_right hn)
  have he := congrArg (fun f : O.obj (Q.source a) ⟶ P.obj (Q.target a) =>
    Finsupp.toFun (f.hom (Finsupp.single i (1 : k))) l) (e.comm a)
  change Finsupp.toFun ((e.toMap.app (Q.target a)).hom ((O.map a).hom (Finsupp.single i (1 : k)))) l =
    Finsupp.toFun ((P.map a).hom ((e.toMap.app (Q.source a)).hom (Finsupp.single i (1 : k)))) l at he
  have he0 : Finsupp.toFun ((P.map a).hom
      ((e.toMap.app (Q.source a)).hom (Finsupp.single i (1 : k)))) l = 0 := he.symm.trans (by
    exact congrArg (fun f : P.Fiber (Q.target a) →₀ B.space => f l)
      ((congrArg (e.toMap.app (Q.target a)).hom h0).trans (map_zero _)))
  have hh := occurrences_eval_hit P a j l
    ((e.toMap.app (Q.source a)).hom (Finsupp.single i (1 : k))) hl
    (fun u hu => Subtype.ext (cycle_directed_right Z B a hu hl))
    (fun u hu => Subtype.ext (cycle_directed_left Z B a hu hl))
  apply hj
  exact (cycle_coefficient_bijective Z B a j.val l.val).1 (hh.symm.trans (he0.trans (map_zero _).symm))

private theorem transfer_incoming_to_path (W : PathWord Q) (Z : CycleWord Q) (B : LaurentSpace k)
    (e : Iso (W.rep k) (Z.rep B)) {a : Q.Arrow}
    (i : (W.occurrences k).Fiber (Q.target a)) (j : (Z.occurrences B).Fiber (Q.target a))
    (l : (Z.occurrences B).Fiber (Q.source a)) (y : B.space)
    (hj : ∀ [IsIso (e.toMap.app (Q.target a))],
      Finsupp.toFun ((inv (e.toMap.app (Q.target a))).hom (Finsupp.single j y)) i ≠ 0)
    (hl : (Z.occurrences B).directed a l.val j.val) :
    ∃ u : (W.occurrences k).Fiber (Q.source a), (W.occurrences k).directed a u.val i.val := by
  let inst (v : Q.Vertex) : IsIso (e.toMap.app v) := e.isIso v
  let O := W.occurrences k
  let P := Z.occurrences B
  by_contra hn
  obtain ⟨x, hx⟩ := (cycle_coefficient_bijective Z B a l.val j.val).2 y
  have h1 : (P.map a).hom (Finsupp.single l x) = Finsupp.single j y :=
    (occurrences_single_hit P a l j x hl
      (fun u hu => Subtype.ext (cycle_directed_right Z B a hu hl))).trans (congrArg _ hx)
  have he := iso_inv_transfer (W.rep k) (Z.rep B) e a (Finsupp.single l x)
  change (inv (e.toMap.app (Q.target a))).hom ((P.map a).hom (Finsupp.single l x)) =
    (O.map a).hom ((inv (e.toMap.app (Q.source a))).hom (Finsupp.single l x)) at he
  apply hj
  exact (congrArg (fun f : O.Fiber (Q.target a) →₀ k => f i)
    ((congrArg (inv (e.toMap.app (Q.target a))).hom h1.symm).trans he)).trans
      (occurrences_eval_miss O a i _ (fun u hu => hn ⟨u, hu⟩))

private theorem pair_at_position (W : PathWord Q) (Z : CycleWord Q) (B : LaurentSpace k)
    (e : Iso (W.rep k) (Z.rep B)) (v : Q.Vertex) (i : (W.occurrences k).Fiber v) :
    ∃ j : (Z.occurrences B).Fiber v, ∃ y : B.space,
      y = Finsupp.toFun ((e.toMap.app v).hom (Finsupp.single i (1 : k))) j ∧
      y ≠ 0 ∧ ∀ [IsIso (e.toMap.app v)],
        Finsupp.toFun ((inv (e.toMap.app v)).hom (Finsupp.single j y)) i ≠ 0 := by
  let inst : IsIso (e.toMap.app v) := e.isIso v
  let p : (Z.occurrences B).Fiber v →₀ B.space := (e.toMap.app v).hom (Finsupp.single i (1 : k))
  let g : ((Z.occurrences B).Fiber v →₀ B.space) →ₗ[k] k :=
    (Finsupp.lapply i).comp (inv (e.toMap.app v)).hom
  have hgp : g p = 1 := by
    change Finsupp.toFun ((inv (e.toMap.app v)).hom ((e.toMap.app v).hom (Finsupp.single i (1 : k)))) i = (1 : k)
    exact (congrArg (fun f : (W.occurrences k).obj v ⟶ (W.occurrences k).obj v =>
      Finsupp.toFun (f.hom (Finsupp.single i (1 : k))) i)
      (IsIso.hom_inv_id (e.toMap.app v))).trans Finsupp.single_eq_same
  have hex : ∃ j : (Z.occurrences B).Fiber v, g (Finsupp.single j (p j)) ≠ 0 := by
    by_contra hn
    simp only [not_exists, not_ne_iff] at hn
    apply (one_ne_zero : (1 : k) ≠ 0)
    calc
      (1 : k) = g p := hgp.symm
      _ = g (∑ j ∈ p.support, Finsupp.single j (p j)) := congrArg g p.sum_single.symm
      _ = 0 := by rw [map_sum]; exact Finset.sum_eq_zero fun j _ => hn j
  obtain ⟨j, hj⟩ := hex
  refine ⟨j, p j, rfl, ?_, ?_⟩
  · intro h0
    apply hj
    rw [h0, Finsupp.single_zero, map_zero]
  · intro _
    exact hj

private theorem path_positions_finite_of_band (W : PathWord Q) (Z : CycleWord Q) (B : LaurentSpace k)
    (e : Iso (W.rep k) (Z.rep B)) : Finite W.positions := by
  let O := W.occurrences k
  let P := Z.occurrences B
  have instB : Module.Finite k B.space := B.finite
  have hf (v : Q.Vertex) : Finite (O.Fiber v) := by
    let inst : IsIso (e.toMap.app v) := e.isIso v
    have instP : Finite (P.Fiber v) := inferInstanceAs (Finite {i : Fin Z.length // Z.vertex i = v})
    have instF : Module.Finite k (P.Fiber v →₀ B.space) := Module.Finite.finsupp
    let E : (P.Fiber v →₀ B.space) ≃ₗ[k] (O.Fiber v →₀ k) :=
      (CategoryTheory.Iso.toLinearEquiv (asIso (e.toMap.app v))).symm
    have hf' : Module.Finite k (O.Fiber v →₀ k) := Module.Finite.equiv E
    obtain ⟨S, hS, hspan⟩ := Submodule.fg_def.mp hf'.fg_top
    let T := hS.toFinset.biUnion (fun x => x.support)
    have hi (i : O.Fiber v) : i ∈ T := by
      by_contra hnot
      have hgen : S ⊆ LinearMap.ker (Finsupp.lapply i : (O.Fiber v →₀ k) →ₗ[k] k) := by
        intro x hx
        change x i = 0
        apply Finsupp.notMem_support_iff.mp
        intro hsupp
        exact hnot (Finset.mem_biUnion.mpr ⟨x, hS.mem_toFinset.mpr hx, hsupp⟩)
      have hle := Submodule.span_le.mpr hgen
      have hsingle : Finsupp.single i (1 : k) ∈ LinearMap.ker (Finsupp.lapply i) :=
        hle (hspan ▸ Submodule.mem_top)
      change (Finsupp.single i (1 : k)) i = 0 at hsingle
      exact one_ne_zero (Finsupp.single_eq_same.symm.trans hsingle)
    exact Finite.of_injective (fun i => (⟨i, hi i⟩ : T)) fun _ _ h => congrArg Subtype.val h
  have hv (i : W.positions) : W.vertex i ∈ Set.range Z.vertex := by
    obtain ⟨j, _⟩ := pair_at_position W Z B e (W.vertex i) ⟨i, rfl⟩
    exact ⟨j.val, j.property⟩
  let instV : Finite (Set.range Z.vertex) := (Set.finite_range Z.vertex).to_subtype
  have instO (v : Set.range Z.vertex) : Finite (O.Fiber v.val) := hf v.val
  let f (i : W.positions) : Σ v : Set.range Z.vertex, O.Fiber v.val :=
    ⟨⟨W.vertex i, hv i⟩, ⟨i, rfl⟩⟩
  exact Finite.of_injective f fun _ _ h => congrArg (fun s : Σ v : Set.range Z.vertex,
    O.Fiber v.val => s.2.val) h

private theorem path_endpoint_label (W : PathWord Q) (k : Type) [Field k]
    (i : W.positions) (hmin : ∀ j : W.positions, i.val ≤ j.val)
    (a : Q.Arrow) (b : Bool) (l : W.positions)
    (h : if b then (W.occurrences k).directed a i l else (W.occurrences k).directed a l i) :
    W.letterAt i.val = some ⟨a, b⟩ := by
  cases b
  · change (W.occurrences k).directed a l i at h
    rcases (path_directed_at W k a l i).mp h with he | he
    · have := hmin l
      omega
    · exact he.1
  · change (W.occurrences k).directed a i l at h
    rcases (path_directed_at W k a i l).mp h with he | he
    · exact he.1
    · have := hmin l
      omega

private theorem cycle_edge_matches_endpoint (W : PathWord Q) (Z : CycleWord Q) (B : LaurentSpace k)
    (e : Iso (W.rep k) (Z.rep B)) (i : W.positions) (j : Fin Z.length)
    (hv : Z.vertex j = W.vertex i) (hmin : ∀ l : W.positions, i.val ≤ l.val)
    (y : B.space)
    (hy : y = Finsupp.toFun ((e.toMap.app (W.vertex i)).hom (Finsupp.single ⟨i, rfl⟩ (1 : k))) ⟨j, hv⟩)
    (hy0 : y ≠ 0) (hg : ∀ [IsIso (e.toMap.app (W.vertex i))],
      Finsupp.toFun ((inv (e.toMap.app (W.vertex i))).hom (Finsupp.single ⟨j, hv⟩ y)) ⟨i, rfl⟩ ≠ 0)
    (a : Q.Arrow) (b : Bool) (l : Fin Z.length)
    (hl : if b then (Z.occurrences B).directed a j l else (Z.occurrences B).directed a l j)
    (hvj : Z.vertex j = if b then Q.source a else Q.target a)
    (hvl : Z.vertex l = if b then Q.target a else Q.source a) :
    W.letterAt i.val = some ⟨a, b⟩ := by
  have hfwd (he : W.vertex i = Q.source a) (hz : Z.vertex l = Q.target a)
      (hd : (Z.occurrences B).directed a j l) : W.letterAt i.val = some ⟨a, true⟩ := by
    have hh' : Finsupp.toFun ((e.toMap.app (Q.source a)).hom (Finsupp.single ⟨i, he⟩ (1 : k)))
        ⟨j, hv.trans he⟩ ≠ 0 := by
      generalize Q.source a = v' at he ⊢
      subst v'
      exact hy ▸ hy0
    obtain ⟨u, hu⟩ := transfer_outgoing_to_path W Z B e ⟨i, he⟩ ⟨j, hv.trans he⟩ ⟨l, hz⟩ hh' hd
    exact path_endpoint_label W k i hmin a true u.val hu
  cases b
  · change Z.vertex j = Q.target a at hvj
    change Z.vertex l = Q.source a at hvl
    have he := hv.symm.trans hvj
    have hg' : ∀ [IsIso (e.toMap.app (Q.target a))],
        Finsupp.toFun ((inv (e.toMap.app (Q.target a))).hom (Finsupp.single ⟨j, hvj⟩ y)) ⟨i, he⟩ ≠ 0 := by
      generalize Q.target a = v' at he hvj ⊢
      subst v'
      exact hg
    obtain ⟨u, hu⟩ := transfer_incoming_to_path W Z B e ⟨i, he⟩ ⟨j, hvj⟩ ⟨l, hvl⟩ y hg' hl
    exact path_endpoint_label W k i hmin a false u.val hu
  · exact hfwd (hv.symm.trans hvj) hvl hl

/-- Crawley-Boevey, arXiv:1308.6410v2, Theorem 1.1. No string is a finite band. -/
theorem string_not_band (hQ : Q.IsString) (W : PathWord Q) (hW : ¬ W.Periodic)
    (Z : CycleWord Q) (hZ : Z.Primitive) (B : LaurentSpace k) (hB : B.Indecomposable) :
    ¬ Nonempty (Iso (W.rep k) (Z.rep B)) := by
  rintro ⟨e⟩
  have instW : Finite W.positions := path_positions_finite_of_band W Z B e
  let S := (Set.toFinite W.positions).toFinset
  have hS : S.Nonempty := by simpa [S] using W.nonempty
  let i : W.positions := ⟨S.min' hS, by simpa [S] using S.min'_mem hS⟩
  have hmin (l : W.positions) : i.val ≤ l.val := S.min'_le _ (by simp [S, l.property])
  obtain ⟨j, y, hy, hy0, hg⟩ := pair_at_position W Z B e (W.vertex i) ⟨i, rfl⟩
  have hs : Function.Surjective Z.next := Finite.injective_iff_surjective.mp
    (fun _ _ h => add_right_cancel h)
  obtain ⟨p, hp⟩ := hs j.val
  have f₁ : W.letterAt i.val = some (Z.letter j.val) := by
    cases hj : (Z.letter j.val).forward
    · have hh : Z.letter j.val = ⟨(Z.letter j.val).arrow, false⟩ := congrArg (Letter.mk (Z.letter j.val).arrow) hj
      rw [hh]
      apply cycle_edge_matches_endpoint W Z B e i j.val j.property hmin y hy hy0 hg _ _ (Z.next j.val)
      · exact Or.inr ⟨hh, rfl⟩
      · simpa [Letter.start, hj] using (Z.start_eq j.val).symm
      · simpa [Letter.finish, hj, CycleWord.next] using (Z.finish_eq j.val).symm
    · have hh : Z.letter j.val = ⟨(Z.letter j.val).arrow, true⟩ := congrArg (Letter.mk (Z.letter j.val).arrow) hj
      rw [hh]
      apply cycle_edge_matches_endpoint W Z B e i j.val j.property hmin y hy hy0 hg _ _ (Z.next j.val)
      · exact Or.inl ⟨hh, rfl⟩
      · simpa [Letter.start, hj] using (Z.start_eq j.val).symm
      · simpa [Letter.finish, hj, CycleWord.next] using (Z.finish_eq j.val).symm
  have f₂ : W.letterAt i.val = some (Z.letter p).reverse := by
    have hs := Z.start_eq p
    have ht : (Z.letter p).finish = Z.vertex j.val := (Z.finish_eq p).trans (congrArg Z.vertex hp)
    cases hj : (Z.letter p).forward
    · have hh : Z.letter p = ⟨(Z.letter p).arrow, false⟩ := congrArg (Letter.mk (Z.letter p).arrow) hj
      have hrev : (Z.letter p).reverse = ⟨(Z.letter p).arrow, true⟩ := by simp [Letter.reverse, hj]
      rw [hrev]
      apply cycle_edge_matches_endpoint W Z B e i j.val j.property hmin y hy hy0 hg _ _ p
      · exact Or.inr ⟨hh, hp.symm⟩
      · simpa [Letter.finish, hj] using ht.symm
      · simpa [Letter.start, hj] using hs.symm
    · have hh : Z.letter p = ⟨(Z.letter p).arrow, true⟩ := congrArg (Letter.mk (Z.letter p).arrow) hj
      have hrev : (Z.letter p).reverse = ⟨(Z.letter p).arrow, false⟩ := by simp [Letter.reverse, hj]
      rw [hrev]
      apply cycle_edge_matches_endpoint W Z B e i j.val j.property hmin y hy hy0 hg _ _ p
      · exact Or.inl ⟨hh, hp.symm⟩
      · simpa [Letter.finish, hj] using ht.symm
      · simpa [Letter.start, hj] using hs.symm
  have hf : (Z.letter p).Follows (Z.letter j.val) := hp ▸ Z.follows p
  exact hf.2.1 (Option.some.inj (f₁.symm.trans f₂))

def CycleWord.Rotate (W Z : CycleWord Q) : Prop :=
  ∃ (h : W.length = Z.length) (s : Fin Z.length),
    ∀ i, W.letter i = Z.letter (Fin.cast h i + s)

def CycleWord.ReverseRotate (W Z : CycleWord Q) : Prop :=
  ∃ (h : W.length = Z.length) (s : Fin Z.length),
    ∀ i, (W.letter i).reverse = Z.letter (s - Fin.cast h i)

private theorem cycle_block_column :
  let cycle_block : ∀ (W Z : CycleWord Q)
      (A B : LaurentSpace k)
      (_F : Map (W.rep A)
      (Z.rep B))
      (v : Q.Vertex)
      (_i : (W.occurrences A).Fiber v)
      (_j : (Z.occurrences B).Fiber v), A.space →ₗ[k] B.space :=
    fun _W _Z _A _B F v i j => (Finsupp.lapply j).comp ((F.app v).hom.comp (Finsupp.lsingle i))
  ∀ (W Z : CycleWord Q) (A B : LaurentSpace k)
      (F : Map (W.rep A) (Z.rep B)) (a : Q.Arrow)
      (i : (W.occurrences A).Fiber (Q.source a)) (p : (Z.occurrences B).Fiber (Q.source a))
      (q : (Z.occurrences B).Fiber (Q.target a)) (hpq : (Z.occurrences B).directed a p.val q.val)
      (hne : cycle_block W Z A B F (Q.source a) i p ≠ 0),
    ∃ j : (W.occurrences A).Fiber (Q.target a), (W.occurrences A).directed a i.val j.val := by
  intro cycle_block W Z A B F a i p q hpq hne
  let O := W.occurrences A
  let P := Z.occurrences B
  by_contra hmiss
  apply hne
  apply LinearMap.ext
  intro x
  have hz := (occurrences_map_single O a i x).trans (dite_eq_right hmiss)
  have h := congrArg (fun f : O.obj (Q.source a) ⟶ P.obj (Q.target a) =>
    Finsupp.toFun (f.hom (Finsupp.single i x)) q) (F.comm a)
  change Finsupp.toFun ((F.app (Q.target a)).hom ((O.map a).hom (Finsupp.single i x))) q =
    Finsupp.toFun ((P.map a).hom ((F.app (Q.source a)).hom (Finsupp.single i x))) q at h
  apply (cycle_coefficient_bijective Z B a p.val q.val).1
  refine ((occurrences_eval_hit P a p q _ hpq
    (fun l hl => Subtype.ext (cycle_directed_right Z B a hl hpq))
    (fun l hl => Subtype.ext (cycle_directed_left Z B a hl hpq))).symm.trans h.symm).trans ?_
  exact (congrArg (fun y : P.Fiber (Q.target a) →₀ B.space => y q)
    ((congrArg (F.app (Q.target a)).hom hz).trans (map_zero _))).trans (map_zero _).symm

private theorem cycle_block_row :
  let cycle_block : ∀ (W Z : CycleWord Q)
      (A B : LaurentSpace k)
      (_F : Map (W.rep A)
      (Z.rep B))
      (v : Q.Vertex)
      (_i : (W.occurrences A).Fiber v)
      (_j : (Z.occurrences B).Fiber v), A.space →ₗ[k] B.space :=
    fun _W _Z _A _B F v i j => (Finsupp.lapply j).comp ((F.app v).hom.comp (Finsupp.lsingle i))
  ∀ (W Z : CycleWord Q) (A B : LaurentSpace k)
      (F : Map (W.rep A) (Z.rep B)) (a : Q.Arrow)
      (i : (W.occurrences A).Fiber (Q.source a)) (j : (W.occurrences A).Fiber (Q.target a))
      (q : (Z.occurrences B).Fiber (Q.target a)) (hij : (W.occurrences A).directed a i.val j.val)
      (hne : cycle_block W Z A B F (Q.target a) j q ≠ 0),
    ∃ p : (Z.occurrences B).Fiber (Q.source a), (Z.occurrences B).directed a p.val q.val := by
  intro cycle_block W Z A B F a i j q hij hne
  let O := W.occurrences A
  let P := Z.occurrences B
  by_contra hmiss
  apply hne
  apply LinearMap.ext
  intro y
  obtain ⟨x, hx⟩ := (cycle_coefficient_bijective W A a i.val j.val).2 y
  subst y
  have h := congrArg (fun f : O.obj (Q.source a) ⟶ P.obj (Q.target a) =>
    Finsupp.toFun (f.hom (Finsupp.single i x)) q) (F.comm a)
  change Finsupp.toFun ((F.app (Q.target a)).hom ((O.map a).hom (Finsupp.single i x))) q =
    Finsupp.toFun ((P.map a).hom ((F.app (Q.source a)).hom (Finsupp.single i x))) q at h
  exact ((congrArg (fun y => Finsupp.toFun ((F.app (Q.target a)).hom y) q)
    (occurrences_single_hit O a i j x hij (fun l hl => Subtype.ext (cycle_directed_right W A a hl hij)))).symm.trans h).trans
    (occurrences_eval_miss P a q _ (fun p hp => hmiss ⟨p, hp⟩))

private theorem cycle_block_pair_at :
  let cycle_block : ∀ (W Z : CycleWord Q)
      (A B : LaurentSpace k)
      (_F : Map (W.rep A)
      (Z.rep B))
      (v : Q.Vertex)
      (_i : (W.occurrences A).Fiber v)
      (_j : (Z.occurrences B).Fiber v), A.space →ₗ[k] B.space :=
    fun _W _Z _A _B F v i j => (Finsupp.lapply j).comp ((F.app v).hom.comp (Finsupp.lsingle i))
  ∀ (W Z : CycleWord Q) (A B : LaurentSpace k)
      (F : Map (W.rep A) (Z.rep B)) (G : Map (Z.rep B) (W.rep A))
      (hfg : ∀ v, F.app v ≫ G.app v = 𝟙 _) (hA : ¬ Subsingleton A.space)
      (v : Q.Vertex) (i : (W.occurrences A).Fiber v),
    ∃ j : (Z.occurrences B).Fiber v,
        (cycle_block Z W B A G v j i).comp (cycle_block W Z A B F v i j) ≠ 0 := by
  intro cycle_block W Z A B F G hfg hA v i
  have hx : ∃ x : A.space, x ≠ 0 := by
    by_contra hn
    simp only [not_exists, not_ne_iff] at hn
    exact hA ⟨fun x y => (hn x).trans (hn y).symm⟩
  obtain ⟨x, hx⟩ := hx
  let p : (Z.occurrences B).Fiber v →₀ B.space := (F.app v).hom (Finsupp.single i x)
  let g : ((Z.occurrences B).Fiber v →₀ B.space) →ₗ[k] A.space := (Finsupp.lapply i).comp (G.app v).hom
  have hgp : g p = x := by
    exact (congrArg (fun f : (W.rep A).obj v ⟶ (W.rep A).obj v =>
      Finsupp.toFun (f.hom (Finsupp.single i x)) i) (hfg v)).trans Finsupp.single_eq_same
  by_contra h
  simp only [not_exists, not_ne_iff] at h
  apply hx
  calc
    x = g p := hgp.symm
    _ = g (∑ j ∈ p.support, Finsupp.single j (p j)) := congrArg g p.sum_single.symm
    _ = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero fun j _ => congrArg (fun f : A.space →ₗ[k] A.space => f x) (h j)

private theorem cycle_inverse_map (W Z : CycleWord Q) (A B : LaurentSpace k) (e : Iso (W.rep A) (Z.rep B)) :
    ∃ G : Map (Z.rep B) (W.rep A), ∀ v, e.toMap.app v ≫ G.app v = 𝟙 _ := by
  let inst (v : Q.Vertex) : IsIso (e.toMap.app v) := e.isIso v
  refine ⟨⟨fun v => inv (e.toMap.app v), ?_⟩, fun v => IsIso.hom_inv_id _⟩
  intro a
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun x => iso_inv_transfer (W.rep A) (Z.rep B) e a x

private theorem cycle_mutual_step :
  let cycle_block : ∀ (W Z : CycleWord Q)
      (A B : LaurentSpace k)
      (_F : Map (W.rep A)
      (Z.rep B))
      (v : Q.Vertex)
      (_i : (W.occurrences A).Fiber v)
      (_j : (Z.occurrences B).Fiber v), A.space →ₗ[k] B.space :=
    fun _W _Z _A _B F v i j => (Finsupp.lapply j).comp ((F.app v).hom.comp (Finsupp.lsingle i))
  ∀ (W Z : CycleWord Q) (A B : LaurentSpace k)
      (F : Map (W.rep A) (Z.rep B)) (G : Map (Z.rep B) (W.rep A)) (a : Q.Arrow)
      (i : (W.occurrences A).Fiber (Q.source a)) (j : (W.occurrences A).Fiber (Q.target a))
      (p : (Z.occurrences B).Fiber (Q.source a)) (q : (Z.occurrences B).Fiber (Q.target a))
      (hij : (W.occurrences A).directed a i.val j.val) (hpq : (Z.occurrences B).directed a p.val q.val),
    (cycle_block W Z A B F (Q.source a) i p ≠ 0 ∧ cycle_block Z W B A G (Q.source a) p i ≠ 0) ↔
      (cycle_block W Z A B F (Q.target a) j q ≠ 0 ∧ cycle_block Z W B A G (Q.target a) q j ≠ 0) := by
  intro cycle_block W Z A B F G a i j p q hij hpq
  have hn (W Z : CycleWord Q) (A B : LaurentSpace k) (F : Map (W.rep A) (Z.rep B))
      (i : (W.occurrences A).Fiber (Q.source a)) (j : (W.occurrences A).Fiber (Q.target a))
      (p : (Z.occurrences B).Fiber (Q.source a)) (q : (Z.occurrences B).Fiber (Q.target a))
      (hij : (W.occurrences A).directed a i.val j.val) (hpq : (Z.occurrences B).directed a p.val q.val) :
      cycle_block W Z A B F (Q.source a) i p = 0 ↔ cycle_block W Z A B F (Q.target a) j q = 0 := by
    have H := cycle_block_natural W Z A B F a i j p q hij hpq
    constructor
    · intro h
      apply LinearMap.ext
      intro y
      obtain ⟨x, rfl⟩ := (cycle_coefficient_bijective W A a i.val j.val).2 y
      exact (H x).trans ((congrArg (fun l : A.space →ₗ[k] B.space =>
        (Z.occurrences B).coefficient a p.val q.val (l x)) h).trans (map_zero _))
    · intro h
      apply LinearMap.ext
      intro x
      apply (cycle_coefficient_bijective Z B a p.val q.val).1
      exact ((H x).symm.trans (congrArg (fun l : A.space →ₗ[k] B.space =>
        l ((W.occurrences A).coefficient a i.val j.val x)) h)).trans (map_zero _).symm
  exact and_congr (not_congr (hn W Z A B F i j p q hij hpq))
    (not_congr (hn Z W B A G p q i j hpq hij))

private theorem cycle_pair_at_vertex :
  let cycle_block : ∀ (W Z : CycleWord Q)
      (A B : LaurentSpace k)
      (_F : Map (W.rep A)
      (Z.rep B))
      (v : Q.Vertex)
      (_i : (W.occurrences A).Fiber v)
      (_j : (Z.occurrences B).Fiber v), A.space →ₗ[k] B.space :=
    fun _W _Z _A _B F v i j => (Finsupp.lapply j).comp ((F.app v).hom.comp (Finsupp.lsingle i))
  let cycle_pair : ∀ (W Z : CycleWord Q)
      (A B : LaurentSpace k)
      (_F : Map (W.rep A)
      (Z.rep B))
      (_G : Map (Z.rep B)
      (W.rep A))
      (_i : Fin W.length)
      (_j : Fin Z.length), Prop :=
    fun W Z A B F G i j => ∃ h : Z.vertex j = W.vertex i,
      cycle_block W Z A B F (W.vertex i) ⟨i, rfl⟩ ⟨j, h⟩ ≠ 0 ∧
      cycle_block Z W B A G (W.vertex i) ⟨j, h⟩ ⟨i, rfl⟩ ≠ 0
  ∀ (W Z : CycleWord Q) (A B : LaurentSpace k)
      (F : Map (W.rep A) (Z.rep B)) (G : Map (Z.rep B) (W.rep A)) (v : Q.Vertex)
      (i : (W.occurrences A).Fiber v) (j : (Z.occurrences B).Fiber v),
    cycle_pair W Z A B F G i.val j.val ↔ cycle_block W Z A B F v i j ≠ 0 ∧ cycle_block Z W B A G v j i ≠ 0 := by
  intro cycle_block cycle_pair W Z A B F G v i j
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  change W.vertex i = v at hi
  change Z.vertex j = v at hj
  subst v
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hj, h⟩⟩

private theorem cycle_pair_steps :
  let cycle_block : ∀ (W Z : CycleWord Q)
      (A B : LaurentSpace k)
      (_F : Map (W.rep A)
      (Z.rep B))
      (v : Q.Vertex)
      (_i : (W.occurrences A).Fiber v)
      (_j : (Z.occurrences B).Fiber v), A.space →ₗ[k] B.space :=
    fun _W _Z _A _B F v i j => (Finsupp.lapply j).comp ((F.app v).hom.comp (Finsupp.lsingle i))
  let cycle_pair : ∀ (W Z : CycleWord Q)
      (A B : LaurentSpace k)
      (_F : Map (W.rep A)
      (Z.rep B))
      (_G : Map (Z.rep B)
      (W.rep A))
      (_i : Fin W.length)
      (_j : Fin Z.length), Prop :=
    fun W Z A B F G i j => ∃ h : Z.vertex j = W.vertex i,
      cycle_block W Z A B F (W.vertex i) ⟨i, rfl⟩ ⟨j, h⟩ ≠ 0 ∧
      cycle_block Z W B A G (W.vertex i) ⟨j, h⟩ ⟨i, rfl⟩ ≠ 0
  ∀ (W Z : CycleWord Q) (A B : LaurentSpace k)
      (F : Map (W.rep A) (Z.rep B)) (G : Map (Z.rep B) (W.rep A)),
    (∀ a i j i', cycle_pair W Z A B F G i j → (W.occurrences A).directed a i i' →
        ∃ j', (Z.occurrences B).directed a j j' ∧ cycle_pair W Z A B F G i' j') ∧
      (∀ a i j i', cycle_pair W Z A B F G i j → (W.occurrences A).directed a i' i →
        ∃ j', (Z.occurrences B).directed a j' j ∧ cycle_pair W Z A B F G i' j') := by
  intro cycle_block cycle_pair W Z A B F G
  let O := W.occurrences A
  let P := Z.occurrences B
  constructor
  · intro a i p j hr hij
    obtain ⟨hi, hj⟩ := cycle_directed_vertices W A hij
    let I : O.Fiber (Q.source a) := ⟨i, hi⟩
    let J : O.Fiber (Q.target a) := ⟨j, hj⟩
    let P' : P.Fiber (Q.source a) := ⟨p, hr.choose.trans hi⟩
    have h := (cycle_pair_at_vertex W Z A B F G _ I P').mp hr
    obtain ⟨q, hq⟩ := cycle_block_column Z W B A G a P' I J hij h.2
    exact ⟨q.val, hq, (cycle_pair_at_vertex W Z A B F G _ J q).mpr
      ((cycle_mutual_step W Z A B F G a I J P' q hij hq).mp h)⟩
  · intro a j q i hr hij
    obtain ⟨hi, hj⟩ := cycle_directed_vertices W A hij
    let I : O.Fiber (Q.source a) := ⟨i, hi⟩
    let J : O.Fiber (Q.target a) := ⟨j, hj⟩
    let Q' : P.Fiber (Q.target a) := ⟨q, hr.choose.trans hj⟩
    have h := (cycle_pair_at_vertex W Z A B F G _ J Q').mp hr
    obtain ⟨p, hp⟩ := cycle_block_row W Z A B F a I J Q' hij h.1
    exact ⟨p.val, hp, (cycle_pair_at_vertex W Z A B F G _ I p).mpr
      ((cycle_mutual_step W Z A B F G a I J p Q' hij hp).mpr h)⟩

private theorem cycle_mutual_support (W Z : CycleWord Q) (A B : LaurentSpace k)
    (e : Iso (W.rep A) (Z.rep B)) (hA : ¬ Subsingleton A.space) :
    ∃ R : Fin W.length → Fin Z.length → Prop,
      (∀ i, ∃ j, R i j) ∧ (∀ i j, R i j → W.vertex i = Z.vertex j) ∧
      (∀ a i j i', R i j → (W.occurrences A).directed a i i' →
        ∃ j', (Z.occurrences B).directed a j j' ∧ R i' j') ∧
      (∀ a i j i', R i j → (W.occurrences A).directed a i' i →
        ∃ j', (Z.occurrences B).directed a j' j ∧ R i' j') := by
  let cycle_block : ∀ (W Z : CycleWord Q)
      (A B : LaurentSpace k)
      (_F : Map (W.rep A)
      (Z.rep B))
      (v : Q.Vertex)
      (_i : (W.occurrences A).Fiber v)
      (_j : (Z.occurrences B).Fiber v), A.space →ₗ[k] B.space :=
    fun _W _Z _A _B F v i j => (Finsupp.lapply j).comp ((F.app v).hom.comp (Finsupp.lsingle i))
  let cycle_pair : ∀ (W Z : CycleWord Q)
      (A B : LaurentSpace k)
      (_F : Map (W.rep A)
      (Z.rep B))
      (_G : Map (Z.rep B)
      (W.rep A))
      (_i : Fin W.length)
      (_j : Fin Z.length), Prop :=
    fun W Z A B F G i j => ∃ h : Z.vertex j = W.vertex i,
      cycle_block W Z A B F (W.vertex i) ⟨i, rfl⟩ ⟨j, h⟩ ≠ 0 ∧
      cycle_block Z W B A G (W.vertex i) ⟨j, h⟩ ⟨i, rfl⟩ ≠ 0
  obtain ⟨G, hfg⟩ := cycle_inverse_map W Z A B e
  let F := e.toMap
  let O := W.occurrences A
  let P := Z.occurrences B
  let S (v : Q.Vertex) (i : O.Fiber v) (j : P.Fiber v) : Prop :=
    cycle_block W Z A B F v i j ≠ 0 ∧ cycle_block Z W B A G v j i ≠ 0
  obtain ⟨h₁, h₂⟩ := cycle_pair_steps W Z A B e.toMap G
  refine ⟨cycle_pair W Z A B e.toMap G, ?_, fun _ _ h => h.choose.symm, h₁, h₂⟩
  intro i
  obtain ⟨j, hj⟩ := cycle_block_pair_at W Z A B e.toMap G hfg hA (W.vertex i) ⟨i, rfl⟩
  refine ⟨j.val, (cycle_pair_at_vertex W Z A B e.toMap G _ ⟨i, rfl⟩ j).mpr ⟨?_, ?_⟩⟩
  · intro h
    exact hj ((congrArg ((cycle_block Z W B A G (W.vertex i) j ⟨i, rfl⟩).comp) h).trans
      (LinearMap.comp_zero _))
  · intro h
    exact hj ((congrArg (fun g : B.space →ₗ[k] A.space =>
      g.comp (cycle_block W Z A B e.toMap (W.vertex i) ⟨i, rfl⟩ j)) h).trans (LinearMap.zero_comp _))

private theorem letter_reverse_injective : Function.Injective (Letter.reverse : Letter Q → Letter Q) := by
  intro a b h
  simpa only [letter_reverse_reverse] using congrArg Letter.reverse h

private theorem cycle_shape_lengths (W Z : CycleWord Q)
    (hW : W.Primitive) (hZ : Z.Primitive) (s : Fin Z.length)
    (h : (∀ n, W.letter (@Fin.ofNat W.length ⟨Nat.ne_of_gt W.positive⟩ n) = Z.letter (s + @Fin.ofNat Z.length ⟨Nat.ne_of_gt Z.positive⟩ n)) ∨
      (∀ n, (W.letter (@Fin.ofNat W.length ⟨Nat.ne_of_gt W.positive⟩ n)).reverse = Z.letter (s - @Fin.ofNat Z.length ⟨Nat.ne_of_gt Z.positive⟩ n))) :
    W.length = Z.length := by
  let inst : NeZero Z.length := ⟨Nat.ne_of_gt Z.positive⟩
  have h₁ : W.length ∣ Z.length := by
    apply Nat.dvd_of_mod_eq_zero
    change (@Fin.ofNat W.length ⟨Nat.ne_of_gt W.positive⟩ Z.length).val = 0
    apply hW
    intro i
    have hh := cycle_index_add W i.val Z.length
    rw [cycle_index_val] at hh
    have hz := cycle_index_add_period Z i.val
    rcases h with h | h
    · rw [← hh, h, hz, ← h, cycle_index_val]
    · apply letter_reverse_injective
      rw [← hh, h, hz, ← h, cycle_index_val]
  have h₂ : Z.length ∣ W.length := by
    apply Nat.dvd_of_mod_eq_zero
    change (@Fin.ofNat Z.length ⟨Nat.ne_of_gt Z.positive⟩ W.length).val = 0
    rcases h with h | h
    · apply hZ
      intro i
      let n := (i - s).val
      have hi : s + @Fin.ofNat Z.length ⟨Nat.ne_of_gt Z.positive⟩ n = i := by
        dsimp only [n]
        rw [cycle_index_val]
        exact (add_comm s (i - s)).trans (sub_add_cancel i s)
      have hz := cycle_index_add Z n W.length
      have hw := cycle_index_add_period W n
      calc
        Z.letter (i + @Fin.ofNat Z.length ⟨Nat.ne_of_gt Z.positive⟩ W.length) = Z.letter (s + @Fin.ofNat Z.length ⟨Nat.ne_of_gt Z.positive⟩ (n + W.length)) := by
          rw [hz, ← add_assoc, hi]
        _ = W.letter (@Fin.ofNat W.length ⟨Nat.ne_of_gt W.positive⟩ (n + W.length)) := (h _).symm
        _ = W.letter (@Fin.ofNat W.length ⟨Nat.ne_of_gt W.positive⟩ n) := congrArg W.letter hw
        _ = Z.letter i := (h n).trans (congrArg Z.letter hi)
    · have hh : (-@Fin.ofNat Z.length ⟨Nat.ne_of_gt Z.positive⟩ W.length).val = 0 := by
        apply hZ
        intro i
        let n := (s - i).val
        have hi : s - @Fin.ofNat Z.length ⟨Nat.ne_of_gt Z.positive⟩ n = i := by
          dsimp only [n]
          rw [cycle_index_val, sub_sub_cancel]
        have hz := cycle_index_add Z n W.length
        have hw := cycle_index_add_period W n
        calc
          Z.letter (i + -@Fin.ofNat Z.length ⟨Nat.ne_of_gt Z.positive⟩ W.length) = Z.letter (s - @Fin.ofNat Z.length ⟨Nat.ne_of_gt Z.positive⟩ (n + W.length)) := by
            rw [hz, sub_add_eq_sub_sub, hi, sub_eq_add_neg]
          _ = (W.letter (@Fin.ofNat W.length ⟨Nat.ne_of_gt W.positive⟩ (n + W.length))).reverse := (h _).symm
          _ = (W.letter (@Fin.ofNat W.length ⟨Nat.ne_of_gt W.positive⟩ n)).reverse := congrArg (Letter.reverse ∘ W.letter) hw
          _ = Z.letter i := (h n).trans (congrArg Z.letter hi)
      have hn : -@Fin.ofNat Z.length ⟨Nat.ne_of_gt Z.positive⟩ W.length = (0 : Fin Z.length) := Fin.ext hh
      have hz := neg_eq_zero.mp hn
      exact congrArg Fin.val hz
  exact Nat.dvd_antisymm h₁ h₂

private theorem cycle_shape_of_iso (W Z : CycleWord Q) (A B : LaurentSpace k)
    (hW : W.Primitive) (hZ : Z.Primitive) (hA : ¬ Subsingleton A.space)
    (e : Iso (W.rep A) (Z.rep B)) : W.Rotate Z ∨ W.ReverseRotate Z := by
  let inst : NeZero Z.length := ⟨Nat.ne_of_gt Z.positive⟩
  obtain ⟨R, ht, _, ho, hi⟩ := cycle_mutual_support W Z A B e hA
  let hstep := cycle_signed_step W Z A B R ho hi
  obtain ⟨j, hj⟩ := ht (@Fin.ofNat W.length ⟨Nat.ne_of_gt W.positive⟩ 0)
  rcases hstep _ _ hj with ⟨he, _⟩ | ⟨s, hs, he, _⟩
  · have hscan (n : ℕ) : R (@Fin.ofNat W.length ⟨Nat.ne_of_gt W.positive⟩ n) (j + @Fin.ofNat Z.length ⟨Nat.ne_of_gt Z.positive⟩ n) ∧
        W.letter (@Fin.ofNat W.length ⟨Nat.ne_of_gt W.positive⟩ n) = Z.letter (j + @Fin.ofNat Z.length ⟨Nat.ne_of_gt Z.positive⟩ n) := by
      induction n with
      | zero =>
        have hz : @Fin.ofNat Z.length ⟨Nat.ne_of_gt Z.positive⟩ 0 = (0 : Fin Z.length) := rfl
        simpa only [hz, add_zero] using And.intro hj he
      | succ n ih =>
        rw [cycle_index_succ W n, cycle_index_succ Z n]
        have hh := cycle_forward_trace W Z R hstep _ _ ih.1 ih.2
        simpa only [CycleWord.next, add_assoc] using hh
    have h := cycle_shape_lengths W Z hW hZ j (Or.inl fun n => (hscan n).2)
    left
    refine ⟨h, j, fun i => ?_⟩
    have hw := cycle_index_val W i
    have hz : @Fin.ofNat Z.length ⟨Nat.ne_of_gt Z.positive⟩ i.val = Fin.cast h i := cycle_index_val Z (Fin.cast h i)
    simpa only [hw, hz, add_comm j] using (hscan i.val).2
  · subst j
    have hscan (n : ℕ) : R (@Fin.ofNat W.length ⟨Nat.ne_of_gt W.positive⟩ n) (Z.next (s - @Fin.ofNat Z.length ⟨Nat.ne_of_gt Z.positive⟩ n)) ∧
        (W.letter (@Fin.ofNat W.length ⟨Nat.ne_of_gt W.positive⟩ n)).reverse = Z.letter (s - @Fin.ofNat Z.length ⟨Nat.ne_of_gt Z.positive⟩ n) := by
      induction n with
      | zero =>
        have hz : @Fin.ofNat Z.length ⟨Nat.ne_of_gt Z.positive⟩ 0 = (0 : Fin Z.length) := rfl
        simpa only [hz, sub_zero] using And.intro hj he
      | succ n ih =>
        have hq : s - @Fin.ofNat Z.length ⟨Nat.ne_of_gt Z.positive⟩ n = Z.next (s - @Fin.ofNat Z.length ⟨Nat.ne_of_gt Z.positive⟩ (n + 1)) := by
          rw [cycle_index_succ Z n]
          change s - @Fin.ofNat Z.length ⟨Nat.ne_of_gt Z.positive⟩ n = s - (@Fin.ofNat Z.length ⟨Nat.ne_of_gt Z.positive⟩ n + @Fin.ofNat Z.length ⟨Nat.ne_of_gt Z.positive⟩ 1) + @Fin.ofNat Z.length ⟨Nat.ne_of_gt Z.positive⟩ 1
          rw [sub_add_eq_sub_sub, sub_add_cancel]
        have hh := cycle_reverse_trace W Z R hstep _ _ _ ih.1 ih.2 hq
        rw [cycle_index_succ W n, ← hq]
        exact hh
    have h := cycle_shape_lengths W Z hW hZ s (Or.inr fun n => (hscan n).2)
    right
    refine ⟨h, s, fun i => ?_⟩
    have hw := cycle_index_val W i
    have hz : @Fin.ofNat Z.length ⟨Nat.ne_of_gt Z.positive⟩ i.val = Fin.cast h i := cycle_index_val Z (Fin.cast h i)
    simpa only [hw, hz] using (hscan i.val).2

private theorem occurrence_relabel_apply_single :
  let occurrence_fiber_equiv : ∀ (O P : Occurrences Q k)
      (e : O.Position ≃ P.Position)
      (_hv : ∀ i, O.vertex i = P.vertex (e i))
      (v : Q.Vertex), O.Fiber v ≃ P.Fiber v :=
    fun _O _P e hv _v => e.subtypeEquiv fun i => (hv i) ▸ Iff.rfl
  let occurrence_relabel_map : ∀ (O P : Occurrences Q k)
      (e : O.Position ≃ P.Position)
      (_hv : ∀ i, O.vertex i = P.vertex (e i))
      (_g : ∀ i : O.Position, O.space ≃ₗ[k] P.space)
      (v : Q.Vertex), (O.Fiber v →₀ O.space) →ₗ[k] (P.Fiber v →₀ P.space) :=
    fun O P e hv g v => Finsupp.lsum k fun i => (Finsupp.lsingle (occurrence_fiber_equiv O P e hv v i)).comp (g i.val).toLinearMap
  ∀ (O P : Occurrences Q k) (e : O.Position ≃ P.Position)
      (hv : ∀ i, O.vertex i = P.vertex (e i)) (g : ∀ i : O.Position, O.space ≃ₗ[k] P.space)
      (v : Q.Vertex) (i : O.Fiber v) (x : O.space),
    occurrence_relabel_map O P e hv g v (Finsupp.single i x) =
        Finsupp.single (occurrence_fiber_equiv O P e hv v i) (g i.val x) := by
  intro occurrence_fiber_equiv occurrence_relabel_map O P e hv g v i x
  exact Finsupp.lsum_single k _ i x

private theorem occurrence_relabel_isIso :
  let occurrence_fiber_equiv : ∀ (O P : Occurrences Q k)
      (e : O.Position ≃ P.Position)
      (_hv : ∀ i, O.vertex i = P.vertex (e i))
      (v : Q.Vertex), O.Fiber v ≃ P.Fiber v :=
    fun _O _P e hv _v => e.subtypeEquiv fun i => (hv i) ▸ Iff.rfl
  let occurrence_relabel_map : ∀ (O P : Occurrences Q k)
      (e : O.Position ≃ P.Position)
      (_hv : ∀ i, O.vertex i = P.vertex (e i))
      (_g : ∀ i : O.Position, O.space ≃ₗ[k] P.space)
      (v : Q.Vertex), (O.Fiber v →₀ O.space) →ₗ[k] (P.Fiber v →₀ P.space) :=
    fun O P e hv g v => Finsupp.lsum k fun i => (Finsupp.lsingle (occurrence_fiber_equiv O P e hv v i)).comp (g i.val).toLinearMap
  ∀ (O P : Occurrences Q k) (e : O.Position ≃ P.Position)
      (hv : ∀ i, O.vertex i = P.vertex (e i)) (g : ∀ i : O.Position, O.space ≃ₗ[k] P.space)
      (v : Q.Vertex),
    IsIso (ModuleCat.ofHom (occurrence_relabel_map O P e hv g v)) := by
  intro occurrence_fiber_equiv occurrence_relabel_map O P e hv g v
  let E := occurrence_fiber_equiv O P e hv v
  let F := occurrence_relabel_map O P e hv g v
  let G : (P.Fiber v →₀ P.space) →ₗ[k] (O.Fiber v →₀ O.space) :=
    Finsupp.lsum k fun j => (Finsupp.lsingle (E.symm j)).comp (g (E.symm j).val).symm.toLinearMap
  have hg (j : P.Fiber v) (x : P.space) : G (Finsupp.single j x) =
      Finsupp.single (E.symm j) ((g (E.symm j).val).symm x) := Finsupp.lsum_single k _ j x
  have hFG : G.comp F = LinearMap.id := by
    apply Finsupp.lhom_ext
    intro i x
    change G (F (Finsupp.single i x)) = Finsupp.single i x
    exact (congrArg G (occurrence_relabel_apply_single O P e hv g v i x)).trans
      ((hg (E i) _).trans (by simp only [Equiv.symm_apply_apply, LinearEquiv.symm_apply_apply]))
  have hGF : F.comp G = LinearMap.id := by
    apply Finsupp.lhom_ext
    intro j y
    change F (G (Finsupp.single j y)) = Finsupp.single j y
    exact (congrArg F (hg j y)).trans
      ((occurrence_relabel_apply_single O P e hv g v (E.symm j) _).trans
        (show Finsupp.single (E (E.symm j)) (g (E.symm j).val ((g (E.symm j).val).symm y)) = _ by
          rw [Equiv.apply_symm_apply, LinearEquiv.apply_symm_apply]))
  exact (LinearEquiv.ofLinearMap F G hGF hFG).toModuleIso.isIso_hom

private theorem cycle_iso_from_relabel (W Z : CycleWord Q) (A B : LaurentSpace k)
    (e : Fin W.length ≃ Fin Z.length) (hv : ∀ i, W.vertex i = Z.vertex (e i))
    (g : ∀ _ : Fin W.length, A.space ≃ₗ[k] B.space)
    (hedge : ∀ a i j, (W.occurrences A).directed a i j ↔ (Z.occurrences B).directed a (e i) (e j))
    (hcoeff : ∀ a i j, (W.occurrences A).directed a i j → ∀ x,
      g j ((W.occurrences A).coefficient a i j x) =
        (Z.occurrences B).coefficient a (e i) (e j) (g i x)) :
    Nonempty (Iso (W.rep A) (Z.rep B)) := by
  let occurrence_fiber_equiv : ∀ (O P : Occurrences Q k)
      (e : O.Position ≃ P.Position)
      (_hv : ∀ i, O.vertex i = P.vertex (e i))
      (v : Q.Vertex), O.Fiber v ≃ P.Fiber v :=
    fun _O _P e hv _v => e.subtypeEquiv fun i => (hv i) ▸ Iff.rfl
  let occurrence_relabel_map : ∀ (O P : Occurrences Q k)
      (e : O.Position ≃ P.Position)
      (_hv : ∀ i, O.vertex i = P.vertex (e i))
      (_g : ∀ i : O.Position, O.space ≃ₗ[k] P.space)
      (v : Q.Vertex), (O.Fiber v →₀ O.space) →ₗ[k] (P.Fiber v →₀ P.space) :=
    fun O P e hv g v => Finsupp.lsum k fun i => (Finsupp.lsingle (occurrence_fiber_equiv O P e hv v i)).comp (g i.val).toLinearMap
  let O := W.occurrences A
  let P := Z.occurrences B
  let E (v : Q.Vertex) := occurrence_fiber_equiv O P e hv v
  let F (v : Q.Vertex) := occurrence_relabel_map O P e hv g v
  refine ⟨⟨⟨fun v => ModuleCat.ofHom (F v), ?_⟩, ?_⟩⟩
  · intro a
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext
    intro i x
    change F (Q.target a) ((O.map a).hom (Finsupp.single i x)) =
      (P.map a).hom (F (Q.source a) (Finsupp.single i x))
    refine Eq.trans ?_ (congrArg (P.map a).hom (occurrence_relabel_apply_single O P e hv g (Q.source a) i x)).symm
    by_cases h : ∃ j : O.Fiber (Q.target a), O.directed a i.val j.val
    · obtain ⟨j, hj⟩ := h
      let u := E (Q.source a) i
      let v := E (Q.target a) j
      have hP : P.directed a u.val v.val := (hedge a i.val j.val).mp hj
      have hO' := occurrences_single_hit O a i j x hj
        (fun l hl => Subtype.ext (cycle_directed_right W A a hl hj))
      have hP' := occurrences_single_hit P a u v (g i.val x) hP
        (fun l hl => Subtype.ext (cycle_directed_right Z B a hl hP))
      exact (congrArg (F (Q.target a)) hO').trans
        ((occurrence_relabel_apply_single O P e hv g (Q.target a) j _).trans
          ((congrArg (Finsupp.single v) (hcoeff a i.val j.val hj x)).trans hP'.symm))
    · let u := E (Q.source a) i
      have hp : ¬ ∃ j : P.Fiber (Q.target a), P.directed a u.val j.val := by
        rintro ⟨j, hj⟩
        obtain ⟨l, rfl⟩ := (E (Q.target a)).surjective j
        exact h ⟨l, (hedge a i.val l.val).mpr hj⟩
      exact (congrArg (F (Q.target a)) ((occurrences_map_single O a i x).trans (dite_eq_right h))).trans
        ((map_zero (F (Q.target a))).trans
          ((occurrences_map_single P a u (g i.val x)).trans (dite_eq_right hp)).symm)
  · intro v
    exact occurrence_relabel_isIso O P e hv g v

private theorem cycle_gauge :
  let cycle_transport : ∀ (W : CycleWord Q)
      (A : LaurentSpace k)
      (_i : Fin W.length), A.space ≃ₗ[k] A.space :=
    fun W A i => if i.val + 1 = W.length then A.monodromy else LinearEquiv.refl k A.space
  ∀ (W Z : CycleWord Q) (A : LaurentSpace k) (B : LaurentSpace k)
      (D : B.space ≃ₗ[k] B.space) (p : Fin W.length ≃ Fin Z.length)
      (hp : ∀ i, p (W.next i) = Z.next (p i))
      (e : A.space ≃ₗ[k] B.space) (he : ∀ x, e (A.monodromy x) = D (e x)),
    ∃ g : Fin W.length → A.space ≃ₗ[k] B.space, ∀ i x,
        g (W.next i) (cycle_transport W A i x) =
          (if (p i).val + 1 = Z.length then D else LinearEquiv.refl k B.space) (g i x) := by
  intro cycle_transport W Z A B D p hp e he
  let i0 : Fin W.length := ⟨0, W.positive⟩
  let t := (p i0).val
  let g (i : Fin W.length) := if (p i).val < t then e.trans D else e
  refine ⟨g, fun i x => ?_⟩
  have hn : (p (W.next i)).val = if (p i).val + 1 = Z.length then 0 else (p i).val + 1 :=
    (congrArg Fin.val (hp i)).trans (cycle_next_val Z (p i))
  have ht (h : i.val + 1 = W.length) : (p (W.next i)).val = t := by
    have hi : W.next i = i0 := Fin.ext (by rw [cycle_next_val, ite_eq_left h])
    rw [hi]
  have hnt (h : i.val + 1 ≠ W.length) : (p (W.next i)).val ≠ t := by
    intro hn'
    have his := p.injective (Fin.ext hn')
    have hv := congrArg Fin.val his
    rw [cycle_next_val, ite_eq_right h] at hv
    change i.val + 1 = 0 at hv
    omega
  have hlt := (p i).isLt
  by_cases hw : i.val + 1 = W.length <;> by_cases hz : (p i).val + 1 = Z.length
  · have ht' := ht hw
    rw [ite_eq_left hz] at hn
    have ht0 : t = 0 := ht'.symm.trans hn
    simp [g, cycle_transport, hw, hz, ht0, he]
  · have ht' := ht hw
    rw [ite_eq_right hz] at hn
    have h₁ : (p i).val < t := by omega
    have h₂ : ¬ (p (W.next i)).val < t := by omega
    simp [g, cycle_transport, hw, hz, h₁, h₂, he]
  · have ht' := hnt hw
    rw [ite_eq_left hz] at hn
    have htlt : t < Z.length := (p i0).isLt
    have h₁ : ¬ (p i).val < t := by omega
    have h₂ : (p (W.next i)).val < t := by omega
    simp [g, cycle_transport, hw, hz, h₁, h₂]
  · have ht' := hnt hw
    rw [ite_eq_right hz] at hn
    by_cases h : (p i).val < t
    · have h' : (p (W.next i)).val < t := by omega
      simp [g, cycle_transport, hw, hz, h, h']
    · have h' : ¬ (p (W.next i)).val < t := by omega
      simp [g, cycle_transport, hw, hz, h, h']

private theorem step_inverse_comm {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Module k X] [Module k Y] (U : X ≃ₗ[k] X) (V : Y ≃ₗ[k] Y)
    (f g : X ≃ₗ[k] Y) (h : ∀ x, g (U x) = V (f x)) (x : X) :
    f (U.symm x) = V.symm (g x) := by
  apply V.injective
  simpa only [LinearEquiv.apply_symm_apply] using (h (U.symm x)).symm

private theorem cycle_iso_aligned :
  let cycle_transport : ∀ (W : CycleWord Q)
      (A : LaurentSpace k)
      (_i : Fin W.length), A.space ≃ₗ[k] A.space :=
    fun W A i => if i.val + 1 = W.length then A.monodromy else LinearEquiv.refl k A.space
  ∀ (W Z : CycleWord Q) (A B : LaurentSpace k)
      (e : Fin W.length ≃ Fin Z.length) (g : Fin W.length → A.space ≃ₗ[k] B.space) (b : Bool)
      (hs : ∀ i, if b then e (W.next i) = Z.next (e i) else e i = Z.next (e (W.next i)))
      (hl : ∀ i, if b then W.letter i = Z.letter (e i) else (W.letter i).reverse = Z.letter (e (W.next i)))
      (hg : ∀ i x, g (W.next i) (cycle_transport W A i x) =
        (if b then cycle_transport Z B (e i) else (cycle_transport Z B (e (W.next i))).symm) (g i x)),
    Nonempty (Iso (W.rep A) (Z.rep B)) := by
  intro cycle_transport W Z A B e g b hs hl hg
  have hd (a : Q.Arrow) (i j : Fin W.length) :
      (W.occurrences A).directed a i j ↔
        (W.letter i = ⟨a, true⟩ ∧ j = W.next i) ∨ (W.letter j = ⟨a, false⟩ ∧ i = W.next j) := Iff.rfl
  have hd' (a : Q.Arrow) (i j : Fin Z.length) :
      (Z.occurrences B).directed a i j ↔
        (Z.letter i = ⟨a, true⟩ ∧ j = Z.next i) ∨ (Z.letter j = ⟨a, false⟩ ∧ i = Z.next j) := Iff.rfl
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hs hl hg
    have hrev (i : Fin W.length) : W.letter i = (Z.letter (e (W.next i))).reverse := by
      rw [← hl, letter_reverse_reverse]
    have hv (i : Fin W.length) : W.vertex i = Z.vertex (e i) := by
      refine (W.start_eq i).symm.trans ((congrArg Letter.start (hrev i)).trans ?_)
      refine Eq.trans ?_ ((Z.finish_eq (e (W.next i))).trans (congrArg Z.vertex (hs i).symm))
      rcases Z.letter (e (W.next i)) with ⟨a, b⟩
      cases b <;> rfl
    refine cycle_iso_from_relabel W Z A B e hv g ?_ ?_
    · intro a i j
      refine (hd a i j).trans (Iff.trans ?_ (hd' a (e i) (e j)).symm)
      constructor
      · rintro (⟨h, rfl⟩ | ⟨h, rfl⟩)
        · exact Or.inr ⟨(hl i).symm.trans (congrArg Letter.reverse h), hs i⟩
        · exact Or.inl ⟨(hl j).symm.trans (congrArg Letter.reverse h), hs j⟩
      · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
        · have he : i = W.next j := e.injective (add_right_cancel (h'.symm.trans (hs j)))
          subst i
          exact Or.inr ⟨(hrev j).trans (congrArg Letter.reverse h), rfl⟩
        · have he : j = W.next i := e.injective (add_right_cancel (h'.symm.trans (hs i)))
          subst j
          exact Or.inl ⟨(hrev i).trans (congrArg Letter.reverse h), rfl⟩
    · intro a i j h x
      rcases (hd a i j).mp h with ⟨hh, rfl⟩ | ⟨hh, rfl⟩
      · have hz : Z.letter (e (W.next i)) = ⟨a, false⟩ :=
          (hl i).symm.trans (congrArg Letter.reverse hh)
        rw [cycle_coef_pos W A a i hh, hs i, cycle_coef_neg Z B a (e (W.next i)) hz]
        exact hg i x
      · have hz : Z.letter (e (W.next j)) = ⟨a, true⟩ :=
          (hl j).symm.trans (congrArg Letter.reverse hh)
        rw [cycle_coef_neg W A a j hh, hs j, cycle_coef_pos Z B a (e (W.next j)) hz]
        exact step_inverse_comm (cycle_transport W A j) (cycle_transport Z B (e (W.next j))).symm
          (g j) (g (W.next j)) (hg j) x
  · simp only [↓reduceIte] at hs hl hg
    have hv (i : Fin W.length) : W.vertex i = Z.vertex (e i) :=
      (W.start_eq i).symm.trans ((congrArg Letter.start (hl i)).trans (Z.start_eq (e i)))
    refine cycle_iso_from_relabel W Z A B e hv g ?_ ?_
    · intro a i j
      refine (hd a i j).trans (Iff.trans ?_ (hd' a (e i) (e j)).symm)
      rw [← hl i, ← hl j, ← hs i, ← hs j]
      exact or_congr (and_congr_right fun _ => e.injective.eq_iff.symm)
        (and_congr_right fun _ => e.injective.eq_iff.symm)
    · intro a i j h x
      rcases (hd a i j).mp h with ⟨hh, rfl⟩ | ⟨hh, rfl⟩
      · rw [cycle_coef_pos W A a i hh, hs i, cycle_coef_pos Z B a (e i) ((hl i).symm.trans hh)]
        exact hg i x
      · rw [cycle_coef_neg W A a j hh, hs j, cycle_coef_neg Z B a (e j) ((hl j).symm.trans hh)]
        exact step_inverse_comm _ _ _ _ (hg j) x

private theorem cycle_cast_next (W Z : CycleWord Q) (h : W.length = Z.length) (i : Fin W.length) :
    Fin.cast h (W.next i) = Z.next (Fin.cast h i) := by
  apply Fin.ext
  change (W.next i).val = (Z.next (Fin.cast h i)).val
  rw [cycle_next_val, cycle_next_val]
  change (if i.val + 1 = W.length then 0 else i.val + 1) =
    (if i.val + 1 = Z.length then 0 else i.val + 1)
  exact congrArg (fun n => if i.val + 1 = n then 0 else i.val + 1) h

private theorem band_iso_rotate (W Z : CycleWord Q) (A B : LaurentSpace k)
    (hw : W.Rotate Z) (hAB : A.Similar B) : Nonempty (Iso (W.rep A) (Z.rep B)) := by
  obtain ⟨h, s, hl⟩ := hw
  obtain ⟨f, hf⟩ := hAB
  let inst : NeZero Z.length := ⟨Nat.ne_of_gt Z.positive⟩
  let E : Fin W.length ≃ Fin Z.length := (finCongr h).trans
    ⟨fun i => i + s, fun i => i - s, fun i => add_sub_cancel_right i s, fun i => sub_add_cancel i s⟩
  have he (i : Fin W.length) : E (W.next i) = Z.next (E i) := by
    change Fin.cast h (W.next i) + s = (Fin.cast h i + s) + @Fin.ofNat Z.length ⟨Nat.ne_of_gt Z.positive⟩ 1
    rw [cycle_cast_next]
    change Fin.cast h i + @Fin.ofNat Z.length ⟨Nat.ne_of_gt Z.positive⟩ 1 + s = Fin.cast h i + s + @Fin.ofNat Z.length ⟨Nat.ne_of_gt Z.positive⟩ 1
    rw [add_right_comm]
  obtain ⟨g, hg⟩ := cycle_gauge W Z A B B.monodromy E he f hf
  exact cycle_iso_aligned W Z A B E g true he hl hg

private theorem band_iso_reverse (W Z : CycleWord Q) (A B : LaurentSpace k)
    (hw : W.ReverseRotate Z) (hAB : A.Similar B.inverse) : Nonempty (Iso (W.rep A) (Z.rep B)) := by
  let cycle_transport : ∀ (W : CycleWord Q)
      (A : LaurentSpace k)
      (_i : Fin W.length), A.space ≃ₗ[k] A.space :=
    fun W A i => if i.val + 1 = W.length then A.monodromy else LinearEquiv.refl k A.space
  obtain ⟨h, s, hl⟩ := hw
  obtain ⟨f, hf⟩ := hAB
  let inst : NeZero Z.length := ⟨Nat.ne_of_gt Z.positive⟩
  let u := @Fin.ofNat Z.length ⟨Nat.ne_of_gt Z.positive⟩ 1
  let E : Fin W.length ≃ Fin Z.length := (finCongr h).trans
    ⟨fun i => s - i + u, fun i => s - (i - u),
      fun i => by change s - (s - i + u - u) = i; rw [add_sub_cancel_right, sub_sub_cancel],
      fun i => by change s - (s - (i - u)) + u = i; rw [sub_sub_cancel, sub_add_cancel]⟩
  have hE (i : Fin W.length) : E (W.next i) = s - Fin.cast h i := by
    change s - Fin.cast h (W.next i) + u = s - Fin.cast h i
    rw [cycle_cast_next]
    change s - (Fin.cast h i + u) + u = s - Fin.cast h i
    rw [sub_add_eq_sub_sub, sub_add_cancel]
  have hs (i : Fin W.length) : E i = Z.next (E (W.next i)) := by
    rw [hE]
    rfl
  let R : Fin Z.length ≃ Fin Z.length := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  let P := E.trans R
  have hn (i : Fin W.length) : P (W.next i) = Z.next (P i) := by
    apply Fin.ext
    change (Fin.rev (E (W.next i))).val = (Z.next (Fin.rev (E i))).val
    rw [hs i, cycle_next_val Z (Fin.rev (Z.next (E (W.next i))))]
    simp only [Fin.val_rev, cycle_next_val]
    have := (E (W.next i)).isLt
    split <;> split <;> omega
  obtain ⟨g, hg⟩ := cycle_gauge W Z A B B.monodromy.symm P hn f hf
  refine cycle_iso_aligned W Z A B E g false hs (fun i => (hl i).trans (congrArg Z.letter (hE i).symm)) ?_
  intro i x
  have hh : (P i).val + 1 = Z.length ↔ (E (W.next i)).val + 1 = Z.length := by
    change (Fin.rev (E i)).val + 1 = Z.length ↔ _
    rw [hs i, Fin.val_rev, cycle_next_val]
    have hlt := (E (W.next i)).isLt
    split <;> omega
  refine (hg i x).trans ?_
  by_cases hc : (E (W.next i)).val + 1 = Z.length
  · simp [cycle_transport, hc, hh.mpr hc]
  · have hp : ¬ (P i).val + 1 = Z.length := mt hh.mp hc
    simp [cycle_transport, hc, hp]

private theorem cycle_pair_root_unique :
  let cycle_block : ∀ (W Z : CycleWord Q)
      (A B : LaurentSpace k)
      (_F : Map (W.rep A)
      (Z.rep B))
      (v : Q.Vertex)
      (_i : (W.occurrences A).Fiber v)
      (_j : (Z.occurrences B).Fiber v), A.space →ₗ[k] B.space :=
    fun _W _Z _A _B F v i j => (Finsupp.lapply j).comp ((F.app v).hom.comp (Finsupp.lsingle i))
  let cycle_pair : ∀ (W Z : CycleWord Q)
      (A B : LaurentSpace k)
      (_F : Map (W.rep A)
      (Z.rep B))
      (_G : Map (Z.rep B)
      (W.rep A))
      (_i : Fin W.length)
      (_j : Fin Z.length), Prop :=
    fun W Z A B F G i j => ∃ h : Z.vertex j = W.vertex i,
      cycle_block W Z A B F (W.vertex i) ⟨i, rfl⟩ ⟨j, h⟩ ≠ 0 ∧
      cycle_block Z W B A G (W.vertex i) ⟨j, h⟩ ⟨i, rfl⟩ ≠ 0
  ∀ (W : CycleWord Q) (A B : LaurentSpace k) (hW : W.Primitive)
      (F : Map (W.rep A) (W.rep B)) (G : Map (W.rep B) (W.rep A)) (j : Fin W.length)
      (h : cycle_pair W W A B F G (@Fin.ofNat W.length ⟨Nat.ne_of_gt W.positive⟩ 0) j),
    j = @Fin.ofNat W.length ⟨Nat.ne_of_gt W.positive⟩ 0 := by
  intro cycle_block cycle_pair W A B hW F G j h
  let inst : NeZero W.length := ⟨Nat.ne_of_gt W.positive⟩
  let R := cycle_pair W W A B F G
  obtain ⟨ho, hi⟩ := cycle_pair_steps W W A B F G
  let hstep := cycle_signed_step W W A B R ho hi
  rcases hstep _ _ h with ⟨he, _⟩ | ⟨s, hs, he, _⟩
  · have hscan (n : ℕ) : R (@Fin.ofNat W.length ⟨Nat.ne_of_gt W.positive⟩ n) (j + @Fin.ofNat W.length ⟨Nat.ne_of_gt W.positive⟩ n) ∧
        W.letter (@Fin.ofNat W.length ⟨Nat.ne_of_gt W.positive⟩ n) = W.letter (j + @Fin.ofNat W.length ⟨Nat.ne_of_gt W.positive⟩ n) := by
      induction n with
      | zero =>
        have hz : @Fin.ofNat W.length ⟨Nat.ne_of_gt W.positive⟩ 0 = (0 : Fin W.length) := rfl
        simpa only [add_zero, hz] using And.intro h he
      | succ n ih =>
        rw [cycle_index_succ W n]
        have hh := cycle_forward_trace W W R hstep _ _ ih.1 ih.2
        simpa only [CycleWord.next, add_assoc] using hh
    apply Fin.ext
    change j.val = 0
    apply hW
    intro i
    simpa only [cycle_index_val, add_comm j] using (hscan i.val).2.symm
  · subst j
    have hscan (n : ℕ) : R (@Fin.ofNat W.length ⟨Nat.ne_of_gt W.positive⟩ n) (W.next (s - @Fin.ofNat W.length ⟨Nat.ne_of_gt W.positive⟩ n)) ∧
        (W.letter (@Fin.ofNat W.length ⟨Nat.ne_of_gt W.positive⟩ n)).reverse = W.letter (s - @Fin.ofNat W.length ⟨Nat.ne_of_gt W.positive⟩ n) := by
      induction n with
      | zero =>
        have hz : @Fin.ofNat W.length ⟨Nat.ne_of_gt W.positive⟩ 0 = (0 : Fin W.length) := rfl
        simpa only [hz, sub_zero] using And.intro h he
      | succ n ih =>
        have hq : s - @Fin.ofNat W.length ⟨Nat.ne_of_gt W.positive⟩ n = W.next (s - @Fin.ofNat W.length ⟨Nat.ne_of_gt W.positive⟩ (n + 1)) := by
          rw [cycle_index_succ W n]
          change s - @Fin.ofNat W.length ⟨Nat.ne_of_gt W.positive⟩ n = s - (@Fin.ofNat W.length ⟨Nat.ne_of_gt W.positive⟩ n + @Fin.ofNat W.length ⟨Nat.ne_of_gt W.positive⟩ 1) + @Fin.ofNat W.length ⟨Nat.ne_of_gt W.positive⟩ 1
          rw [sub_add_eq_sub_sub, sub_add_cancel]
        have hh := cycle_reverse_trace W W R hstep _ _ _ ih.1 ih.2 hq
        rw [← hq, cycle_index_succ W n]
        exact ⟨hh.1, hh.2.trans (congrArg (fun l => W.letter (s - l)) (cycle_index_succ W n))⟩
    exact (cycle_no_reflection W s fun i => by simpa only [cycle_index_val] using (hscan i.val).2).elim

private theorem cycle_block_inverse_at :
  let cycle_block : ∀ (W Z : CycleWord Q)
      (A B : LaurentSpace k)
      (_F : Map (W.rep A)
      (Z.rep B))
      (v : Q.Vertex)
      (_i : (W.occurrences A).Fiber v)
      (_j : (Z.occurrences B).Fiber v), A.space →ₗ[k] B.space :=
    fun _W _Z _A _B F v i j => (Finsupp.lapply j).comp ((F.app v).hom.comp (Finsupp.lsingle i))
  let cycle_pair : ∀ (W Z : CycleWord Q)
      (A B : LaurentSpace k)
      (_F : Map (W.rep A)
      (Z.rep B))
      (_G : Map (Z.rep B)
      (W.rep A))
      (_i : Fin W.length)
      (_j : Fin Z.length), Prop :=
    fun W Z A B F G i j => ∃ h : Z.vertex j = W.vertex i,
      cycle_block W Z A B F (W.vertex i) ⟨i, rfl⟩ ⟨j, h⟩ ≠ 0 ∧
      cycle_block Z W B A G (W.vertex i) ⟨j, h⟩ ⟨i, rfl⟩ ≠ 0
  ∀ (W Z : CycleWord Q) (A B : LaurentSpace k)
      (F : Map (W.rep A) (Z.rep B)) (G : Map (Z.rep B) (W.rep A)) (v : Q.Vertex)
      (hfg : F.app v ≫ G.app v = 𝟙 _) (i : (W.occurrences A).Fiber v) (j : (Z.occurrences B).Fiber v)
      (h : ∀ l : (Z.occurrences B).Fiber v, cycle_pair W Z A B F G i.val l.val → l = j),
    (cycle_block Z W B A G v j i).comp (cycle_block W Z A B F v i j) = LinearMap.id := by
  intro cycle_block cycle_pair W Z A B F G v hfg i j h
  apply LinearMap.ext
  intro x
  let p : (Z.occurrences B).Fiber v →₀ B.space := (F.app v).hom (Finsupp.single i x)
  let g : ((Z.occurrences B).Fiber v →₀ B.space) →ₗ[k] A.space := (Finsupp.lapply i).comp (G.app v).hom
  have hgp : g p = x := (congrArg (fun f : (W.rep A).obj v ⟶ (W.rep A).obj v =>
    Finsupp.toFun (f.hom (Finsupp.single i x)) i) hfg).trans Finsupp.single_eq_same
  have hs (l : (Z.occurrences B).Fiber v) (hl : l ≠ j) : g (Finsupp.single l (p l)) = 0 := by
    by_contra hn
    have hF : cycle_block W Z A B F v i l ≠ 0 := by
      intro he
      have hp : p l = 0 := congrArg (fun f : A.space →ₗ[k] B.space => f x) he
      exact hn ((congrArg (fun y : B.space => g (Finsupp.single l y)) hp).trans (by rw [Finsupp.single_zero, map_zero]))
    have hG : cycle_block Z W B A G v l i ≠ 0 := by
      intro he
      exact hn (congrArg (fun f : B.space →ₗ[k] A.space => f (p l)) he)
    exact hl (h l ((cycle_pair_at_vertex W Z A B F G v i l).mpr ⟨hF, hG⟩))
  change g (Finsupp.single j (p j)) = x
  refine Eq.trans ?_ hgp
  calc
    g (Finsupp.single j (p j)) = ∑ l ∈ p.support, g (Finsupp.single l (p l)) := by
      symm
      apply Finset.sum_eq_single j (fun l _ hl => hs l hl)
      intro hj
      have hz := Finsupp.notMem_support_iff.mp hj
      rw [hz, Finsupp.single_zero, map_zero]
    _ = g (∑ l ∈ p.support, Finsupp.single l (p l)) := (map_sum g _ _).symm
    _ = g p := congrArg g p.sum_single

private theorem cycle_same_word_similar (W : CycleWord Q) (hW : W.Primitive) (A B : LaurentSpace k)
    (e : Iso (W.rep A) (W.rep B)) : A.Similar B := by
  let cycle_block : ∀ (W Z : CycleWord Q)
      (A B : LaurentSpace k)
      (_F : Map (W.rep A)
      (Z.rep B))
      (v : Q.Vertex)
      (_i : (W.occurrences A).Fiber v)
      (_j : (Z.occurrences B).Fiber v), A.space →ₗ[k] B.space :=
    fun _W _Z _A _B F v i j => (Finsupp.lapply j).comp ((F.app v).hom.comp (Finsupp.lsingle i))
  let cycle_diagonal : ∀ (W : CycleWord Q)
      (A B : LaurentSpace k)
      (_F : Map (W.rep A)
      (W.rep B))
      (_i : Fin W.length), A.space →ₗ[k] B.space :=
    fun W A B F i => cycle_block W W A B F (W.vertex i) ⟨i, rfl⟩ ⟨i, rfl⟩
  obtain ⟨G, hfg⟩ := cycle_inverse_map W W A B e
  let F := e.toMap
  let i := @Fin.ofNat W.length ⟨Nat.ne_of_gt W.positive⟩ 0
  let v := W.vertex i
  let a : (W.occurrences A).Fiber v := ⟨i, rfl⟩
  let b : (W.occurrences B).Fiber v := ⟨i, rfl⟩
  have hgf : G.app v ≫ F.app v = 𝟙 _ := by
    let inst : IsIso (F.app v) := e.isIso v
    apply (cancel_epi (F.app v)).mp
    rw [← Category.assoc, hfg v, Category.id_comp, Category.comp_id]
  let f := cycle_diagonal W A B F i
  let g := cycle_diagonal W B A G i
  have ha : g.comp f = LinearMap.id := cycle_block_inverse_at W W A B F G v (hfg v) a b
    (fun l hl => Subtype.ext (cycle_pair_root_unique W A B hW F G l.val hl))
  have hb : f.comp g = LinearMap.id := cycle_block_inverse_at W W B A G F v hgf b a
    (fun l hl => Subtype.ext (cycle_pair_root_unique W B A hW G F l.val hl))
  refine ⟨LinearEquiv.ofLinearMap f g hb ha, ?_⟩
  exact cycle_diagonal_intertwines W A B F

private theorem rep_iso_comp_inverse {L M N : Q.Rep k} (e : Iso L N) (f : Iso M N) : Nonempty (Iso L M) := by
  let inst (v : Q.Vertex) : IsIso (f.toMap.app v) := f.isIso v
  refine ⟨⟨⟨fun v => e.toMap.app v ≫ inv (f.toMap.app v), ?_⟩, ?_⟩⟩
  · intro a
    have hm : N.map a ≫ inv (f.toMap.app (Q.target a)) = inv (f.toMap.app (Q.source a)) ≫ M.map a := by
      apply ModuleCat.hom_ext
      exact LinearMap.ext fun x => iso_inv_transfer M N f a x
    rw [← Category.assoc, e.comm, Category.assoc, hm, Category.assoc]
  · intro v
    let instE : IsIso (e.toMap.app v) := e.isIso v
    infer_instance

/-- Theorem 2.2, p. 13. **Gap (error).** Reversing the primitive period inverts its Laurent operator. -/
theorem band_iso_iff (hQ : Q.IsString) (W Z : CycleWord Q) (hW : W.Primitive) (hZ : Z.Primitive)
    (A B : LaurentSpace k) (hA : A.Indecomposable) (hB : B.Indecomposable) :
    Nonempty (Iso (W.rep A) (Z.rep B)) ↔
      (W.Rotate Z ∧ A.Similar B) ∨ (W.ReverseRotate Z ∧ A.Similar B.inverse) := by
  constructor
  · rintro ⟨e⟩
    rcases cycle_shape_of_iso W Z A B hW hZ hA.1 e with h | h
    · have hB : B.Similar B := ⟨LinearEquiv.refl k B.space, fun _ => rfl⟩
      obtain ⟨f⟩ := band_iso_rotate W Z B B h hB
      obtain ⟨g⟩ := rep_iso_comp_inverse e f
      exact Or.inl ⟨h, cycle_same_word_similar W hW A B g⟩
    · have hB : B.inverse.Similar B.inverse := ⟨LinearEquiv.refl k B.space, fun _ => rfl⟩
      obtain ⟨f⟩ := band_iso_reverse W Z B.inverse B h hB
      obtain ⟨g⟩ := rep_iso_comp_inverse e f
      exact Or.inr ⟨h, cycle_same_word_similar W hW A B.inverse g⟩
  · rintro (⟨h, hAB⟩ | ⟨h, hAB⟩)
    · exact band_iso_rotate W Z A B h hAB
    · exact band_iso_reverse W Z A B h hAB

end P2505_13412.BoundQuiver
