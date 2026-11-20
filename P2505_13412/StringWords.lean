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

/-- Crawley-Boevey, arXiv:1308.6410v2, Theorems 1.1 and 1.2. Pointwise finite representations are finitely controlled. -/
theorem string_classification (hQ : Q.IsString) (M : Q.Rep k) (hM : M.PFD) :
    ∃ (I : Type) (D : I → AtomicRep Q k), Nonempty (Iso M (sum fun i => (D i).rep)) := by
  sorry

/-- Crawley-Boevey, arXiv:1308.6410v2, Theorem 1.4. Pointwise finite atomic decompositions agree up to isomorphism and reindexing. -/
theorem string_classification_unique (hQ : Q.IsString) {I J : Type}
    (A : I → AtomicRep Q k) (B : J → AtomicRep Q k) (hA : (sum fun i => (A i).rep).PFD)
    (hB : (sum fun j => (B j).rep).PFD)
    (h : Nonempty (Iso (sum fun i => (A i).rep) (sum fun j => (B j).rep))) :
    ∃ e : I ≃ J, ∀ i, Nonempty (Iso (A i).rep (B (e i)).rep) := by
  sorry

/-- Crawley-Boevey, arXiv:1308.6410v2, Theorem 1.1. Strings and primitive finite bands are indecomposable. -/
theorem atomic_indecomposable (hQ : Q.IsString) (A : AtomicRep Q k) : A.rep.Indecomposable := by
  refine ⟨atomic_rep_nonzero A, ?_⟩
  sorry

/-- Crawley-Boevey, arXiv:1308.6410v2, Theorem 1.1. Strings are classified by their words up to translation and reversal. -/
theorem string_iso_iff (hQ : Q.IsString) (W Z : PathWord Q) (hW : ¬ W.Periodic) (hZ : ¬ Z.Periodic) :
    Nonempty (Iso (W.rep k) (Z.rep k)) ↔ W.Equivalent Z := by
  refine ⟨?_, path_equivalent_iso W Z⟩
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

/-- Theorem 2.2, p. 13. **Gap (error).** Reversing the primitive period inverts its Laurent operator. -/
theorem band_iso_iff (hQ : Q.IsString) (W Z : CycleWord Q) (hW : W.Primitive) (hZ : Z.Primitive)
    (A B : LaurentSpace k) (hA : A.Indecomposable) (hB : B.Indecomposable) :
    Nonempty (Iso (W.rep A) (Z.rep B)) ↔
      (W.Rotate Z ∧ A.Similar B) ∨ (W.ReverseRotate Z ∧ A.Similar B.inverse) := by
  sorry

end P2505_13412.BoundQuiver
