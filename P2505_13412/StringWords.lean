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

/-- Section 2.10, p. 13. **Gap (error).** The action is covariant from the source occurrence to the target occurrence. -/
theorem path_zeroPair (W : PathWord Q) (a b : Q.Arrow) (h : Q.target a = Q.source b) (hz : Q.zeroPair a b) :
    (W.occurrences k).map a ≫ eqToHom (congrArg (W.occurrences k).obj h) ≫ (W.occurrences k).map b = 0 := by
  sorry

/-- Section 2.10, p. 13. Only consecutive admissible letters give nonzero compositions. -/
theorem cycle_zeroPair (W : CycleWord Q) (A : LaurentSpace k) (a b : Q.Arrow)
    (h : Q.target a = Q.source b) (hz : Q.zeroPair a b) :
    (W.occurrences A).map a ≫ eqToHom (congrArg (W.occurrences A).obj h) ≫ (W.occurrences A).map b = 0 := by
  sorry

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
  sorry

/-- Crawley-Boevey, arXiv:1308.6410v2, Theorem 1.1. Strings are classified by their words up to translation and reversal. -/
theorem string_iso_iff (hQ : Q.IsString) (W Z : PathWord Q) (hW : ¬ W.Periodic) (hZ : ¬ Z.Periodic) :
    Nonempty (Iso (W.rep k) (Z.rep k)) ↔ W.Equivalent Z := by
  sorry

/-- Crawley-Boevey, arXiv:1308.6410v2, Theorem 1.1. No string is a finite band. -/
theorem string_not_band (hQ : Q.IsString) (W : PathWord Q) (hW : ¬ W.Periodic)
    (Z : CycleWord Q) (hZ : Z.Primitive) (B : LaurentSpace k) (hB : B.Indecomposable) :
    ¬ Nonempty (Iso (W.rep k) (Z.rep B)) := by
  sorry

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
