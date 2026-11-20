import P2506_01828.LadderCertificate.WidthNine.KernelFast
import P2506_01828.LadderCertificate.WidthFour.LadderHom
import P2506_01828.LadderCertificate.WidthNine.LadderMatrix
import P2506_01828.LadderCertificate.WidthFour.LadderShape
import Mathlib.Data.List.FinRange

open P2506_01828.LadderCertificate.WidthFour (ComponentLabels CoordinateEdge both_rows_shape coordinate coordinate_comp
  coordinate_coordinateMap coordinatesEquiv labelVector labelVector_spec row row_interval)

set_option linter.unusedSimpArgs false

section PieceLadderCensus


open P2208_00300


namespace P2506_01828.LadderCertificate.WidthNine


variable {n : ℕ}


theorem Shape.contains_convex (s : Shape n) {x y z : Grade n}
    (hx : s.contains x) (hz : s.contains z) (hxy : x ≤ y) (hyz : y ≤ z) : s.contains y := by
  have hxyc := hxy.1
  have hyzc := hyz.1
  have hxyr := hxy.2
  have hyzr := hyz.2
  cases s with
  | single r a b =>
    simp only [Shape.contains, decide_eq_true_eq] at hx hz ⊢
    exact ⟨le_antisymm (hyzr.trans hz.1.le) (hx.1.ge.trans hxyr),
      hx.2.1.trans hxyc, hyzc.trans hz.2.2⟩
  | double a b c d =>
    simp only [Shape.contains, Bool.and_eq_true, decide_eq_true_eq] at hx hz ⊢
    obtain ⟨hvalid, hx⟩ := hx
    obtain ⟨_, hz⟩ := hz
    refine ⟨hvalid, ?_⟩
    split at hx <;> split at hz <;> split <;>
      simp only [decide_eq_true_eq] at hx hz ⊢ <;> omega


def Shape.support (s : Shape n) : ConvexSupport (Grade n) where
  set := {x | s.contains x}
  convex := by
    intro a b c ha hc hab hbc
    exact s.contains_convex ha hc hab hbc


theorem Shape.nonempty {s : Shape n} (h : s.Valid) : s.support.set.Nonempty := by
  cases s with
  | single r a b => exact ⟨(a, r), by simp [Shape.support, Shape.contains, show a ≤ b from h]⟩
  | double a b c d =>
    have hv : a ≤ b ∧ b ≤ c ∧ c ≤ d := h
    exact ⟨(b, 0), by simp [Shape.support, Shape.contains, hv, hv.2.1.trans hv.2.2]⟩


abbrev Connected (S : ConvexSupport (Grade n)) : Prop :=
  ∀ x y : S.set, Relation.ReflTransGen (fun u v : S.set => u.val ≤ v.val ∨ v.val ≤ u.val) x y


theorem Shape.connected {s : Shape n} (h : s.Valid) : Connected s.support := by
  let R := fun x y : s.support.set => x.val ≤ y.val ∨ y.val ≤ x.val
  have rev {x y : s.support.set} (hxy : Relation.ReflTransGen R x y) :
      Relation.ReflTransGen R y x := by
    induction hxy with
    | refl => exact .refl
    | tail _ hyz ih => exact ih.head hyz.symm
  suffices ∃ b : s.support.set, ∀ x, Relation.ReflTransGen R x b by
    obtain ⟨b, hb⟩ := this
    intro x y
    exact (hb x).trans (rev (hb y))
  cases s with
  | single r a b =>
    refine ⟨⟨(a, r), by simp [Shape.support, Shape.contains, show a ≤ b from h]⟩, ?_⟩
    intro x
    have hx := x.property
    change decide (x.val.2 = r ∧ a ≤ x.val.1 ∧ x.val.1 ≤ b) = true at hx
    obtain ⟨hr, ha, _⟩ := of_decide_eq_true hx
    exact Relation.ReflTransGen.single (Or.inr ⟨ha, hr.ge⟩)
  | double a b c d =>
    have hv : a ≤ b ∧ b ≤ c ∧ c ≤ d := h
    let t : (Shape.double a b c d).support.set := ⟨(b, 1), by
      simp [Shape.support, Shape.contains, hv]⟩
    let v : (Shape.double a b c d).support.set := ⟨(b, 0), by
      simp [Shape.support, Shape.contains, hv, hv.2.1.trans hv.2.2]⟩
    refine ⟨t, ?_⟩
    intro x
    have hx := x.property
    change (Shape.double a b c d).contains x.val = true at hx
    by_cases hxr : x.val.2 = 0
    · have hx' : b ≤ x.val.1 ∧ x.val.1 ≤ d := by simpa [Shape.contains, hv, hxr] using hx
      exact (Relation.ReflTransGen.single (show R x v from Or.inr ⟨hx'.1, hxr.ge⟩)).tail
        (Or.inl ⟨le_rfl, show (0 : Fin 2) ≤ 1 by decide⟩)
    · have hx1 : x.val.2 = 1 := by omega
      rcases le_total x.val.1 b with le | le
      · exact Relation.ReflTransGen.single (Or.inl ⟨le, hx1.le⟩)
      · exact Relation.ReflTransGen.single (Or.inr ⟨le, hx1.ge⟩)


def shapes (n : ℕ) : List {s : Shape n // s.Valid} :=
  let xs := List.finRange n
  let raw := ((List.finRange 2).flatMap fun r => xs.flatMap fun a => xs.map (Shape.single r a)) ++
    (xs.flatMap fun a => xs.flatMap fun b => xs.flatMap fun c => xs.map (Shape.double a b c))
  raw.filterMap fun s => if h : s.Valid then some ⟨s, h⟩ else none


theorem mem_shapes (s : {s : Shape n // s.Valid}) : s ∈ shapes n := by
  unfold shapes
  apply List.mem_filterMap.mpr
  refine ⟨s.val, ?_, by simp [s.property]⟩
  rcases s with ⟨s, _⟩
  cases s with
  | single r a b =>
    apply List.mem_append_left
    exact List.mem_flatMap.mpr ⟨r, List.mem_finRange r,
      List.mem_flatMap.mpr ⟨a, List.mem_finRange a, List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩⟩⟩
  | double a b c d =>
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨a, List.mem_finRange a, List.mem_flatMap.mpr ⟨b, List.mem_finRange b,
      List.mem_flatMap.mpr ⟨c, List.mem_finRange c, List.mem_map.mpr ⟨d, List.mem_finRange d, rfl⟩⟩⟩⟩


theorem support_exhaustive (S : ConvexSupport (Grade n)) (hn : S.set.Nonempty)
    (hc : Connected S) : ∃ s ∈ shapes n, s.val.support = S := by
  have rlim (r : Fin 2) : r = 0 ∨ r = 1 := by omega
  have memb (x : Grade n) : x ∈ S.set ↔ x.1 ∈ row S x.2 := Iff.rfl
  have mkEq (s : Shape n) (h : ∀ x : Grade n, s.contains x = true ↔ x ∈ S.set) : s.support = S := by
    cases S with
    | mk T hconv =>
      have he : s.support.set = T := Set.ext h
      cases hs : s.support with
      | mk U hu =>
        rw [hs] at he
        cases he
        rfl
  have single (r : Fin 2) (hr : (row S r).Nonempty)
      (he : ∀ q : Fin 2, q ≠ r → ¬ (row S q).Nonempty) :
      ∃ s ∈ shapes n, s.val.support = S := by
    obtain ⟨a, b, hh, hab⟩ := row_interval S r hr
    let s : {s : Shape n // s.Valid} := ⟨.single r a b, hab⟩
    refine ⟨s, mem_shapes s, mkEq s.val ?_⟩
    intro x
    rw [memb x]
    change decide (x.2 = r ∧ a ≤ x.1 ∧ x.1 ≤ b) = true ↔ _
    by_cases hx : x.2 = r
    · simp [hx, hh]
    · simp [hx, show x.1 ∉ row S x.2 from fun h => he x.2 hx ⟨_, h⟩]
  by_cases h0 : (row S 0).Nonempty
  · by_cases h1 : (row S 1).Nonempty
    · obtain ⟨a, b, c, d, hab, hbc, hcd, hr0, hr1⟩ := both_rows_shape S hc h0 h1
      let s : {s : Shape n // s.Valid} := ⟨.double a b c d, hab, hbc, hcd⟩
      refine ⟨s, mem_shapes s, mkEq s.val ?_⟩
      intro x
      rw [memb x]
      change Shape.contains (.double a b c d) x = true ↔ _
      have hv : a ≤ b ∧ b ≤ c ∧ c ≤ d := ⟨hab, hbc, hcd⟩
      rcases rlim x.2 with hr | hr <;> simp [Shape.contains, hv, hr, hr0, hr1]
    · exact single 0 h0 (fun q hq => (rlim q).resolve_left hq ▸ h1)
  · have h1 : (row S 1).Nonempty := by
      obtain ⟨x, hx⟩ := hn
      rcases rlim x.2 with hr | hr
      · exact (h0 ⟨x.1, hr ▸ (memb x).mp hx⟩).elim
      · exact ⟨x.1, hr ▸ (memb x).mp hx⟩
    exact single 1 h1 (fun q hq => (rlim q).resolve_right hq ▸ h0)


def grades (n : ℕ) : List (Grade n) :=
  (List.finRange 2).flatMap fun r => (List.finRange n).map fun i => (i, r)


theorem mem_grades (x : Grade n) : x ∈ grades n :=
  List.mem_flatMap.mpr ⟨x.2, List.mem_finRange _, List.mem_map.mpr ⟨x.1, List.mem_finRange _, rfl⟩⟩


def Shape.mask (s : Shape n) : ℕ :=
  ((grades n).filter s.contains).foldl (fun m x => m + 2 ^ (x.1.val + n * x.2.val)) 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in

theorem width9_census : (shapes 9).length = 585 := by decide




end P2506_01828.LadderCertificate.WidthNine

end PieceLadderCensus


section PieceLadderLabels


open P2208_00300


namespace P2506_01828.LadderCertificate.WidthNine


variable {n : ℕ}


def Shape.common (U V : Shape n) (x : Grade n) : Bool := U.contains x && V.contains x


def Shape.oriented (U V : Shape n) (x y : Grade n) : Bool :=
  decide (x ≤ y) && U.contains x && V.contains y


def Shape.adjacent (U V : Shape n) (x y : Grade n) : Bool :=
  U.oriented V x y || U.oriented V y x


theorem Shape.adjacent_spec (U V : Shape n) (x y : Grade n) :
    U.adjacent V x y = true ↔ CoordinateEdge U.support V.support x y := by
  simp only [Shape.adjacent, Shape.oriented, CoordinateEdge, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, Shape.support, Set.mem_ofPred_eq, and_assoc]


def successors (x : Grade n) : List (Grade n) :=
  (if hx : x.1.val + 1 < n then [(⟨x.1.val + 1, hx⟩, x.2)] else []) ++
    (if x.2 = 0 then [(x.1, 1)] else [])


theorem step_or_eq {x y : Grade n} (h : x ≤ y) :
    x = y ∨ ∃ z ∈ successors x, x ≤ z ∧ z ≤ y ∧
      x.1.val + x.2.val < z.1.val + z.2.val := by
  have hcol : x.1.val ≤ y.1.val := h.1
  have hrow : x.2.val ≤ y.2.val := h.2
  by_cases hc : x.1.val < y.1.val
  · have hx : x.1.val + 1 < n := lt_of_le_of_lt (by omega) y.1.isLt
    refine Or.inr ⟨(⟨x.1.val + 1, hx⟩, x.2), ?_, ⟨?_, le_rfl⟩, ⟨?_, h.2⟩, ?_⟩
    · simp [successors, hx]
    · change x.1.val ≤ x.1.val + 1
      omega
    · change x.1.val + 1 ≤ y.1.val
      omega
    · change x.1.val + x.2.val < x.1.val + 1 + x.2.val
      omega
  · by_cases hr : x.2.val < y.2.val
    · have h0 : x.2 = 0 := by omega
      have h1 : y.2 = 1 := by omega
      refine Or.inr ⟨(x.1, 1), ?_, ⟨le_rfl, ?_⟩, ⟨h.1, h1.ge⟩, ?_⟩
      · rcases Decidable.em (x.1.val + 1 < n) with hx | hx <;> simp [successors, h0, hx]
      · rw [h0]
        exact Fin.zero_le _
      · change x.1.val + x.2.val < x.1.val + (1 : Fin 2).val
        omega
    · exact Or.inl (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))


theorem label_edge_of_successors (U V : ConvexSupport (Grade n)) {I : Type}
    (lab : Grade n → Option I)
    (outside : ∀ x, x ∉ U.set ∩ V.set → lab x = none)
    (hlocal : ∀ x y, y ∈ successors x → x ∈ U.set → y ∈ V.set → lab x = lab y) :
    ∀ x y, CoordinateEdge U V x y → lab x = lab y := by
  let dist (x y : Grade n) := y.1.val + y.2.val - (x.1.val + x.2.val)
  have go (m : ℕ) : ∀ x y : Grade n, dist x y = m → x ≤ y → x ∈ U.set → y ∈ V.set →
      lab x = lab y := by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro x y hm h hx hy
      rcases step_or_eq h with he | ⟨z, hz, hxz, hzy, hstep⟩
      · rw [he]
      · have hless : dist z y < m := by
          have hc : z.1.val ≤ y.1.val := hzy.1
          have hr : z.2.val ≤ y.2.val := hzy.2
          dsimp only [dist] at hm ⊢
          omega
        have hrec (hzU : z ∈ U.set) := ih _ hless z y rfl hzy hzU hy
        by_cases hzV : z ∈ V.set
        · have hxzL := hlocal x z hz hx hzV
          by_cases hzU : z ∈ U.set
          · exact hxzL.trans (hrec hzU)
          · exact hxzL.trans ((outside z (fun hh => hzU hh.1)).trans
              (outside y (fun hh => hzU (U.convex hx hh.1 hxz hzy))).symm)
        · have hxV : x ∉ V.set := fun hh => hzV (V.convex hh hy hxz hzy)
          have hxL := outside x (fun hh => hxV hh.2)
          by_cases hzU : z ∈ U.set
          · exact hxL.trans ((outside z (fun hh => hzV hh.2)).symm.trans (hrec hzU))
          · exact hxL.trans (outside y (fun hh => hzU (U.convex hx hh.1 hxz hzy))).symm
  intro x y h
  rcases h with ⟨h, hu, hv⟩ | ⟨h, hu, hv⟩
  · exact go _ x y rfl h hu hv
  · exact (go _ y x rfl h hu hv).symm


structure LabelData (n : ℕ) where
  reps : Array (Grade n)
  codes : Array ℕ
  paths : Array (List (Grade n))
  deriving Inhabited


def gradeIndex (x : Grade n) : ℕ := x.1.val + n * x.2.val


def LabelData.label (d : LabelData n) (x : Grade n) : Option (Fin d.reps.size) :=
  let j := d.codes[gradeIndex x]!
  if h : j ≠ 0 ∧ j - 1 < d.reps.size then some ⟨j - 1, h.2⟩ else none


def LabelData.rep (d : LabelData n) (i : Fin d.reps.size) : Grade n := d.reps[i]


def LabelData.path (d : LabelData n) (x : Grade n) : List (Grade n) :=
  d.paths[gradeIndex x]!


def pathCheck (U V : Shape n) (finish : Grade n → Bool) : Grade n → List (Grade n) → Bool
  | x, [] => finish x
  | x, y :: p => U.adjacent V x y && pathCheck U V finish y p


theorem pathCheck_spec (U V : Shape n) (finish : Grade n → Bool)
    (x : Grade n) (p : List (Grade n)) (h : pathCheck U V finish x p = true) :
    ∃ y, finish y = true ∧ Relation.ReflTransGen (CoordinateEdge U.support V.support) x y := by
  induction p generalizing x with
  | nil => exact ⟨x, h, .refl⟩
  | cons z p ih =>
    simp only [pathCheck, Bool.and_eq_true_iff] at h
    obtain ⟨h₁, h₂⟩ := h
    obtain ⟨y, hy, hp⟩ := ih z h₂
    exact ⟨y, hy, (Relation.ReflTransGen.single ((U.adjacent_spec V x z).mp h₁)).trans hp⟩


def LabelData.finish (d : LabelData n) (U V : Shape n) (x y : Grade n) : Bool :=
  match d.label x with
  | none => !(U.common V y)
  | some i => decide (y = d.rep i)


def LabelData.check (d : LabelData n) (U V : Shape n) : Bool :=
  ((List.finRange d.reps.size).all fun i => decide (d.label (d.rep i) = some i)) &&
  ((grades n).all fun x =>
    (U.common V x || (d.label x).isNone) &&
    ((successors x).all fun y => !(U.contains x && V.contains y) || decide (d.label x = d.label y)) &&
    pathCheck U V (d.finish U V x) x (d.path x))


def LabelData.components (d : LabelData n) (U V : Shape n) (h : d.check U V = true) :
    ComponentLabels U.support V.support (Fin d.reps.size) := by
  simp only [LabelData.check, Bool.and_eq_true_iff] at h
  obtain ⟨hreps, hgrades⟩ := h
  have hx (x : Grade n) := List.all_eq_true.mp hgrades x (mem_grades x)
  have hout (x : Grade n) (ho : x ∉ U.support.set ∩ V.support.set) : d.label x = none := by
    have hc : U.common V x = false := by
      apply Bool.eq_false_iff.mpr
      intro ht
      change (U.contains x && V.contains x) = true at ht
      exact ho (Bool.and_eq_true_iff.mp ht)
    have hh := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (hx x)).1).1
    simpa [hc] using hh
  refine ⟨d.label, d.rep, ?_, hout, label_edge_of_successors U.support V.support d.label hout ?_, ?_, ?_⟩
  · intro i
    exact of_decide_eq_true (List.all_eq_true.mp hreps i (List.mem_finRange i))
  · intro x y hxy hu hv
    have hs := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (hx x)).1).2
    have he := List.all_eq_true.mp hs y hxy
    change U.contains x = true at hu
    change V.contains y = true at hv
    simpa [hu, hv] using he
  · intro x e
    obtain ⟨y, hy, hp⟩ := pathCheck_spec U V _ x _ (Bool.and_eq_true_iff.mp (hx x)).2
    refine ⟨y, ?_, hp⟩
    intro ht
    simp [LabelData.finish, e, show U.common V y = true from Bool.and_eq_true_iff.mpr ht] at hy
  · intro x i e
    obtain ⟨y, hy, hp⟩ := pathCheck_spec U V _ x _ (Bool.and_eq_true_iff.mp (hx x)).2
    have hy' : y = d.rep i := by simpa [LabelData.finish, e] using hy
    simpa [hy'] using hp



end P2506_01828.LadderCertificate.WidthNine

end PieceLadderLabels


section PieceLadderSparse


open CategoryTheory Matrix P2208_00300


namespace P2506_01828.LadderCertificate.WidthNine


variable {n : ℕ}


def LabelData.componentMask (d : LabelData n) (i : ℕ) : ℕ :=
  ((grades n).filter fun x => (d.label x).any fun q => q.val == i).foldl
    (fun m x => m + 2 ^ gradeIndex x) 0


def cellAt (direct : LabelData n) (col : List SparseTerm) (dst : ℕ) (x : Grade n) : ℤ :=
  (direct.label x).elim 0 (fun j => componentCoeff col dst j.val)


def entryAt (source direct : LabelData n) (col : List SparseTerm)
    (srcPart dst : ℕ) (x : Grade n) : ℤ :=
  if (source.label x).any (fun j => j.val == srcPart) then cellAt direct col dst x else 0


theorem coordinate_coordinatesEquiv_symm {P k I : Type} [PartialOrder P] [Field k]
    {U V : ConvexSupport P} (L : ComponentLabels U V I) (v : I → k) :
    coordinate U V ((coordinatesEquiv L).symm v) = labelVector L v :=
  coordinate_coordinateMap U V (labelVector L v) (labelVector_spec L v)


noncomputable def sparseCell {k : Type} [Field k] (S T : Shape n) (direct : LabelData n)
    (h : direct.check S T = true) (col : List SparseTerm) (dst : ℕ) :
    S.support.module k ⟶ T.support.module k :=
  (coordinatesEquiv (direct.components S T h)).symm (fun j => componentCoeff col dst j.val)


theorem coordinate_sparseCell {k : Type} [Field k] (S T : Shape n) (direct : LabelData n)
    (h : direct.check S T = true) (col : List SparseTerm) (dst : ℕ) (x : Grade n) :
    coordinate S.support T.support (sparseCell S T direct h col dst (k := k)) x =
      (cellAt direct col dst x : k) := by
  rw [sparseCell, coordinate_coordinatesEquiv_symm]
  change (direct.label x).elim (0 : k) (fun j => ↑(componentCoeff col dst j.val)) = _
  cases e : direct.label x <;> simp [cellAt, e]


noncomputable def evalBasis {k : Type} [Field k] (U S : Shape n) (source : LabelData n)
    (h : source.check U S = true) (p : Fin source.reps.size) :
    U.support.module k ⟶ S.support.module k :=
  (coordinatesEquiv (source.components U S h)).symm (fun j => if j = p then 1 else 0)


theorem coordinate_evalBasis {k : Type} [Field k] (U S : Shape n) (source : LabelData n)
    (h : source.check U S = true) (p : Fin source.reps.size) (x : Grade n) :
    coordinate U.support S.support (evalBasis U S source h p (k := k)) x =
      if (source.label x).any (fun j => j.val == p.val) then 1 else 0 := by
  rw [evalBasis, coordinate_coordinatesEquiv_symm]
  change (source.label x).elim (0 : k) (fun j => if j = p then 1 else 0) = _
  cases source.label x with
  | none => simp
  | some j => simp [Fin.ext_iff]


theorem coordinate_sparse_comp {k : Type} [Field k] (U S T : Shape n)
    (source direct target : LabelData n) (hs : source.check U S = true)
    (hd : direct.check S T = true) (ht : target.check U T = true)
    (col : List SparseTerm) (dst : ℕ) (p : Fin source.reps.size) (q : Fin target.reps.size) :
    coordinatesEquiv (target.components U T ht)
      (evalBasis U S source hs p (k := k) ≫ sparseCell S T direct hd col dst) q =
    (entryAt source direct col p.val dst (target.rep q) : k) := by
  change coordinate U.support T.support
    (evalBasis U S source hs p (k := k) ≫ sparseCell S T direct hd col dst) (target.rep q) = _
  rw [coordinate_comp, coordinate_evalBasis, coordinate_sparseCell]
  unfold entryAt
  split <;> simp_all


def DenseInt.toMatrix (m : DenseInt) : Matrix (Fin m.rows) (Fin m.cols) ℤ := literal m.entries


def evalBasisIndices (d : Array (LabelData n)) : Array (ℕ × ℕ) :=
  (Array.range d.size).flatMap fun i => (Array.range (d[i]!).reps.size).map fun j => (i, j)


def induced (src dst : Array (LabelData n)) (direct : Array (Array (LabelData n)))
    (columns : Array (List SparseTerm)) : DenseInt :=
  let cols := evalBasisIndices src
  let rows := evalBasisIndices dst
  ⟨rows.size, cols.size, rows.map fun (i, q) =>
    cols.map fun (j, p) => ((dst[i]!).reps[q]?).elim 0
      (fun x => entryAt src[j]! (direct[j]!)[i]! columns[j]! p i x)⟩


theorem mem_evalBasisIndices (ds : Array (LabelData n)) (a q : ℕ) :
    (a, q) ∈ evalBasisIndices ds ↔ a < ds.size ∧ q < (ds[a]!).reps.size := by
  constructor
  · intro h
    obtain ⟨i, hi, hp⟩ := Array.mem_flatMap.mp h
    obtain ⟨j, hj, eq⟩ := Array.mem_map.mp hp
    cases eq
    exact ⟨Array.mem_range.mp hi, Array.mem_range.mp hj⟩
  · rintro ⟨ha, hq⟩
    exact Array.mem_flatMap.mpr ⟨a, Array.mem_range.mpr ha,
      Array.mem_map.mpr ⟨q, Array.mem_range.mpr hq, rfl⟩⟩


theorem induced_entry (src dst : Array (LabelData n)) (direct : Array (Array (LabelData n)))
    (columns : Array (List SparseTerm)) (i : Fin (evalBasisIndices dst).size)
    (j : Fin (evalBasisIndices src).size) :
    (induced src dst direct columns).toMatrix i j =
      let (u, q) := (evalBasisIndices dst)[i.val]
      let (v, p) := (evalBasisIndices src)[j.val]
      ((dst[u]!).reps[q]?).elim 0 (fun x => entryAt src[v]! (direct[v]!)[u]! columns[v]! p u x) := by
  unfold DenseInt.toMatrix literal induced
  simp (disch := simp [Array.size_map, i.isLt, j.isLt]) only [getElem!_pos, Array.getElem_map]


theorem induced_coordinate {k : Type} [Field k] (U S T : Shape n)
    (src dst : Array (LabelData n)) (direct : Array (Array (LabelData n)))
    (columns : Array (List SparseTerm)) (a b : ℕ)
    (p : Fin (src[a]!).reps.size) (q : Fin (dst[b]!).reps.size)
    (hs : (src[a]!).check U S = true) (hd : (direct[a]!)[b]!.check S T = true)
    (ht : (dst[b]!).check U T = true)
    (i : Fin (evalBasisIndices dst).size) (j : Fin (evalBasisIndices src).size)
    (hi : (evalBasisIndices dst)[i.val] = (b, q.val))
    (hj : (evalBasisIndices src)[j.val] = (a, p.val)) :
    ((induced src dst direct columns).toMatrix i j : k) =
      coordinatesEquiv ((dst[b]!).components U T ht)
        (evalBasis U S src[a]! hs p ≫ sparseCell S T (direct[a]!)[b]! hd columns[a]! b) q := by
  rw [coordinate_sparse_comp, induced_entry, hi, hj]
  change ((((dst[b]!).reps[q.val]?).elim 0
    (fun x => entryAt src[a]! (direct[a]!)[b]! columns[a]! p.val b x) : ℤ) : k) = _
  rw [Array.getElem?_eq_getElem q.isLt]
  rfl




end P2506_01828.LadderCertificate.WidthNine

end PieceLadderSparse


section PieceLadderWindows


open Matrix


namespace P2506_01828.LadderCertificate.WidthNine


def ContractData.dm (w : ContractData) : Matrix (Fin w.a) (Fin w.b) ℤ := literal w.d

def ContractData.em (w : ContractData) : Matrix (Fin w.b) (Fin w.c) ℤ := literal w.e

def ContractData.hm (w : ContractData) : Matrix (Fin w.b) (Fin w.a) ℤ := literal w.h

def ContractData.jm (w : ContractData) : Matrix (Fin w.c) (Fin w.b) ℤ := literal w.j


def ContractData.check (w : ContractData) : Bool :=
  decide (w.dm * w.em = 0 ∧ w.em * w.jm + w.hm * w.dm = 1)


structure CheckedBlock where
  data : ContractData
  valid : data.check = true


theorem CheckedBlock.exact {k : Type} [Field k] (w : CheckedBlock) :
    Function.Exact (w.data.E.toMatrix.map (Int.castRingHom k)).mulVecLin
      (w.data.D.toMatrix.map (Int.castRingHom k)).mulVecLin := by
  have h : w.data.dm * w.data.em = 0 ∧
      w.data.em * w.data.jm + w.data.hm * w.data.dm = 1 := of_decide_eq_true w.valid
  exact exact_of_contract w.data.dm w.data.em w.data.hm w.data.jm h.1 h.2


def denseExact (k : Type) [Field k] (D E : DenseInt) : Prop :=
  ∃ h : D.cols = E.rows, Function.Exact
    (fun v i => (E.toMatrix.map (Int.castRingHom k)).mulVecLin v (Fin.cast h i))
    (D.toMatrix.map (Int.castRingHom k)).mulVecLin


theorem CheckedBlock.denseExact (k : Type) [Field k] (w : CheckedBlock) :
    denseExact k w.data.D w.data.E := ⟨rfl, w.exact⟩


def CheckedBlock.matches (b : CheckedBlock) (p : DenseInt × DenseInt) : Bool :=
  decide (b.data.D = p.1 ∧ b.data.E = p.2)


def verifyWindows (blocks : Array CheckedBlock) : List (DenseInt × DenseInt) → List ℕ → Bool
  | [], [] => true
  | p :: ps, i :: is => (blocks[i]?.any fun b => b.matches p) && verifyWindows blocks ps is
  | _, _ => false


theorem verifiedWindow (blocks : Array CheckedBlock) (ps : List (DenseInt × DenseInt))
    (is : List ℕ) (h : verifyWindows blocks ps is = true) (p : DenseInt × DenseInt) (hp : p ∈ ps) :
    ∃ b : CheckedBlock, b.data.D = p.1 ∧ b.data.E = p.2 := by
  induction ps generalizing is with
  | nil => simp at hp
  | cons q qs ih =>
    cases is with
    | nil => simp [verifyWindows] at h
    | cons i is =>
      simp only [verifyWindows, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hp with rfl | hp
      · cases e : blocks[i]? with
        | none => simp [e] at h
        | some b =>
          refine ⟨b, of_decide_eq_true ?_⟩
          simpa [e, CheckedBlock.matches] using h.1
      · exact ih is h.2 hp


theorem verifiedWindowExact (k : Type) [Field k] (blocks : Array CheckedBlock)
    (ps : List (DenseInt × DenseInt)) (is : List ℕ) (h : verifyWindows blocks ps is = true)
    (p : DenseInt × DenseInt) (hp : p ∈ ps) : denseExact k p.1 p.2 := by
  obtain ⟨b, h₁, h₂⟩ := verifiedWindow blocks ps is h p hp
  rw [← h₁, ← h₂]
  exact b.denseExact k




end P2506_01828.LadderCertificate.WidthNine

end PieceLadderWindows



open P2208_00300


namespace P2506_01828.LadderCertificate.WidthNine


@[simp] theorem Span.has_cap {s t : Span} {i : ℕ} : (s.cap t).Has i ↔ s.Has i ∧ t.Has i := by
  simp only [Span.cap, Span.Has, max_le_iff, lt_min_iff]
  tauto


theorem Span.live_iff {s : Span} : s.live = true ↔ ∃ i, s.Has i := by
  simp only [Span.live, decide_eq_true_eq, Span.Has]
  exact ⟨fun h => ⟨_, le_rfl, h⟩, fun ⟨_, h, e⟩ => h.trans_lt e⟩


theorem Span.leaks_iff {s t : Span} : s.leaks t = true ↔ ∃ i, s.Has i ∧ ¬t.Has i := by
  simp only [Span.leaks, Span.live, Bool.and_eq_true, decide_eq_true_eq, Span.Has]
  constructor
  · rintro ⟨h, l | r⟩
    · exact ⟨s.lo, ⟨le_rfl, h⟩, by omega⟩
    · refine ⟨s.hi - 1, ?_, ?_⟩ <;> omega
  · rintro ⟨i, ⟨a, b⟩, c⟩
    omega


variable {n : ℕ}


theorem Shape.span_hi (S : Shape n) (r : Fin 2) : (S.span r).hi ≤ n := by
  cases S with
  | single a b c =>
    simp only [Shape.span]
    split <;> simp
  | double a b c d =>
    simp only [Shape.span]
    split
    · split <;> simp
    · simp


@[simp] theorem Shape.span_spec (S : Shape n) (i : Fin n) (r : Fin 2) :
    (S.span r).Has i.val ↔ (i, r) ∈ S.support.set := by
  change _ ↔ S.contains (i, r) = true
  cases S with
  | single q a b =>
    by_cases h : r = q <;>
      simp only [Shape.span, Shape.contains, Span.Has, h, ite_true, ite_false, decide_true, decide_false,
        Fin.le_iff_val_le_val, Nat.lt_succ_iff, Bool.and_eq_true, decide_eq_true_eq,
        Nat.not_lt_zero, and_false, true_and, false_and, Bool.false_eq_true]
  | double a b c d =>
    have H : (a ≤ b ∧ b ≤ c ∧ c ≤ d) = (a.val ≤ b.val ∧ b.val ≤ c.val ∧ c.val ≤ d.val) := rfl
    by_cases h : a.val ≤ b.val ∧ b.val ≤ c.val ∧ c.val ≤ d.val <;> by_cases e : r = 0 <;>
      simp only [Shape.span, Shape.contains, Span.Has, H, h, e, ite_true, ite_false, decide_true, decide_false,
        Fin.le_iff_val_le_val, Nat.lt_succ_iff, Bool.and_eq_true, decide_eq_true_eq,
        Nat.not_lt_zero, and_false, true_and, false_and, and_self, Bool.false_eq_true]


theorem shared_hi (U V : Shape n) (r : Fin 2) : (shared U V r).hi ≤ n :=
  (min_le_left _ _).trans (U.span_hi r)


@[simp] theorem shared_spec (U V : Shape n) (i : Fin n) (r : Fin 2) :
    (shared U V r).Has i.val ↔ (i, r) ∈ U.support.set ∩ V.support.set := by
  simp [shared]


abbrev Linked (U V : Shape n) := Relation.ReflTransGen (CoordinateEdge U.support V.support)


theorem edge_symm (U V : Shape n) {x y : Grade n} :
    CoordinateEdge U.support V.support x y → CoordinateEdge U.support V.support y x :=
  Or.symm


theorem linked_symm (U V : Shape n) {x y : Grade n} (h : Linked U V x y) : Linked U V y x := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact ih.head (edge_symm U V e)


theorem shared_same_row (U V : Shape n) {x y : Grade n} (he : x.2 = y.2)
    (hx : x ∈ U.support.set ∩ V.support.set) (hy : y ∈ U.support.set ∩ V.support.set) :
    Linked U V x y := by
  rcases le_total x.1 y.1 with h | h
  · exact .single (.inl ⟨⟨h, he.le⟩, hx.1, hy.2⟩)
  · exact .single (.inr ⟨⟨h, he.ge⟩, hy.1, hx.2⟩)


theorem link_iff (U V : Shape n) : link U V = true ↔
    ∃ i : Fin n, (i, 0) ∈ U.support.set ∩ V.support.set ∧ (i, 1) ∈ U.support.set ∩ V.support.set := by
  simp only [link, Span.live_iff, Span.has_cap]
  constructor
  · rintro ⟨i, h, e⟩
    let j : Fin n := ⟨i, h.2.trans_le (shared_hi U V 0)⟩
    exact ⟨j, (shared_spec U V j 0).mp h, (shared_spec U V j 1).mp e⟩
  · rintro ⟨i, h, e⟩
    exact ⟨i.val, (shared_spec U V i 0).mpr h, (shared_spec U V i 1).mpr e⟩


theorem shared_linked (U V : Shape n) (h : link U V = true) {x y : Grade n}
    (hx : x ∈ U.support.set ∩ V.support.set) (hy : y ∈ U.support.set ∩ V.support.set) :
    Linked U V x y := by
  obtain ⟨i, h0, h1⟩ := (link_iff U V).mp h
  have hs (r : Fin 2) : (i, r) ∈ U.support.set ∩ V.support.set := by
    have e : r = 0 ∨ r = 1 := by omega
    rcases e with rfl | rfl
    · exact h0
    · exact h1
  have hle : (i, (0 : Fin 2)) ≤ (i, (1 : Fin 2)) := ⟨le_rfl, show (0 : Fin 2) ≤ 1 by decide⟩
  have he : Linked U V (i, 0) (i, 1) := .single (.inl ⟨hle, h0.1, h1.2⟩)
  have hm : Linked U V (i, x.2) (i, y.2) := by
    have hxr : x.2 = 0 ∨ x.2 = 1 := by omega
    have hyr : y.2 = 0 ∨ y.2 = 1 := by omega
    rcases hxr with hxr | hxr <;> rcases hyr with hyr | hyr <;> rw [hxr, hyr]
    · exact he
    · exact linked_symm U V he
  exact (shared_same_row U V (x := x) (y := (i, x.2)) rfl hx (hs x.2)).trans
    (hm.trans (shared_same_row U V (x := (i, y.2)) (y := y) rfl (hs y.2) hy))


theorem hkill_witness (U V : Shape n) (r : Fin 2) (hk : hkill U V r = true) :
    ∃ x y : Grade n, x.2 = r ∧ x ∈ U.support.set ∩ V.support.set ∧
      y ∉ U.support.set ∩ V.support.set ∧ Linked U V x y := by
  simp only [hkill, Bool.and_eq_true, decide_eq_true_eq, Span.live_iff, shared, Span.has_cap] at hk
  obtain ⟨⟨i, hiU, hiV⟩, hl | hr⟩ := hk
  · let a := (V.span r).lo
    have ha : a < n := (lt_of_le_of_lt hiV.1 hiV.2).trans_le (V.span_hi r)
    have hU : (U.span r).Has a := ⟨hl.le, hiV.1.trans_lt hiU.2⟩
    have hV : (V.span r).Has a := ⟨le_rfl, lt_of_le_of_lt hiV.1 hiV.2⟩
    have hUb : (U.span r).Has (a - 1) := by
      rcases hU with ⟨_, _⟩
      constructor <;> dsimp only [a] at * <;> omega
    let x : Grade n := (⟨a, ha⟩, r)
    let y : Grade n := (⟨a - 1, by omega⟩, r)
    have hxU : x ∈ U.support.set := (U.span_spec _ _).mp hU
    have hxV : x ∈ V.support.set := (V.span_spec _ _).mp hV
    have hyU : y ∈ U.support.set := (U.span_spec _ _).mp hUb
    have hyV : y ∉ V.support.set := by
      intro h
      have hh := ((V.span_spec y.1 y.2).mpr h).1
      change a ≤ a - 1 at hh
      dsimp only [a] at hh
      omega
    exact ⟨x, y, rfl, ⟨hxU, hxV⟩, fun h => hyV h.2,
      .single (.inr ⟨⟨Nat.sub_le _ _, le_rfl⟩, hyU, hxV⟩)⟩
  · let a := (U.span r).hi
    have ha : a < n := hr.trans_le (V.span_hi r)
    have hU : (U.span r).Has (a - 1) := by
      rcases hiU with ⟨_, _⟩
      dsimp only [a]
      constructor <;> omega
    have hV : (V.span r).Has (a - 1) := by
      rcases hiV with ⟨_, _⟩
      rcases hiU with ⟨_, _⟩
      dsimp only [a]
      constructor <;> omega
    have hVb : (V.span r).Has a := ⟨le_trans hV.1 (Nat.sub_le _ _), hr⟩
    let x : Grade n := (⟨a - 1, by omega⟩, r)
    let y : Grade n := (⟨a, ha⟩, r)
    have hxU : x ∈ U.support.set := (U.span_spec _ _).mp hU
    have hxV : x ∈ V.support.set := (V.span_spec _ _).mp hV
    have hyV : y ∈ V.support.set := (V.span_spec _ _).mp hVb
    have hyU : y ∉ U.support.set := by
      intro h
      exact (lt_irrefl a) ((U.span_spec y.1 y.2).mpr h).2
    exact ⟨x, y, rfl, ⟨hxU, hxV⟩, fun h => hyU h.1,
      .single (.inl ⟨⟨Nat.sub_le _ _, le_rfl⟩, hxU, hyV⟩)⟩


theorem vkill_witness (U V : Shape n) (r : Fin 2) (hk : vkill U V r = true) :
    ∃ x y : Grade n, x.2 = r ∧ x ∈ U.support.set ∩ V.support.set ∧
      y ∉ U.support.set ∩ V.support.set ∧ Linked U V x y := by
  have hr : r = 0 ∨ r = 1 := by omega
  rcases hr with rfl | rfl
  · simp only [vkill, ↓reduceIte, Span.leaks_iff, Span.has_cap] at hk
    obtain ⟨i, ⟨hc, hv⟩, hu⟩ := hk
    let j : Fin n := ⟨i, hc.2.trans_le (shared_hi U V 0)⟩
    have hx : (j, 0) ∈ U.support.set ∩ V.support.set := (shared_spec U V _ _).mp hc
    have hy : (j, 1) ∈ V.support.set := (V.span_spec _ _).mp hv
    exact ⟨(j, 0), (j, 1), rfl, hx, fun h => hu ((U.span_spec _ _).mpr h.1),
      .single (.inl ⟨⟨le_rfl, show (0 : Fin 2) ≤ 1 by decide⟩, hx.1, hy⟩)⟩
  · simp only [vkill, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Span.leaks_iff, Span.has_cap] at hk
    obtain ⟨i, ⟨hc, hu⟩, hv⟩ := hk
    let j : Fin n := ⟨i, hc.2.trans_le (shared_hi U V 1)⟩
    have hx : (j, 1) ∈ U.support.set ∩ V.support.set := (shared_spec U V _ _).mp hc
    have hy : (j, 0) ∈ U.support.set := (U.span_spec _ _).mp hu
    exact ⟨(j, 1), (j, 0), rfl, hx, fun h => hv ((V.span_spec _ _).mpr h.2),
      .single (.inr ⟨⟨le_rfl, show (0 : Fin 2) ≤ 1 by decide⟩, hy, hx.2⟩)⟩


theorem killed_witness (U V : Shape n) (r : Fin 2) (hk : killed U V r = true) :
    ∃ x y : Grade n, x.2 = r ∧ x ∈ U.support.set ∩ V.support.set ∧
      y ∉ U.support.set ∩ V.support.set ∧ Linked U V x y := by
  rcases Bool.or_eq_true_iff.mp hk with hk | hk
  · exact hkill_witness U V r hk
  · exact vkill_witness U V r hk


end P2506_01828.LadderCertificate.WidthNine


open P2208_00300


namespace P2506_01828.LadderCertificate.WidthNine


variable {n : ℕ}


abbrev Common (U V : Shape n) (x : Grade n) : Prop := x ∈ U.support.set ∩ V.support.set


instance (U V : Shape n) (x : Grade n) : Decidable (Common U V x) :=
  inferInstanceAs (Decidable (U.contains x = true ∧ V.contains x = true))


theorem link_of_vertical (U V : Shape n) (i : Fin n)
    (hx : Common U V (i, 0)) (hy : Common U V (i, 1)) : link U V = true :=
  (link_iff U V).mpr ⟨i, hx, hy⟩


theorem hkill_of_end (U V : Shape n) {x y : Grade n} (hr : x.2 = y.2) (hl : x.1 ≤ y.1)
    (hx : Common U V x) (hy : y ∉ U.support.set) (hv : y ∈ V.support.set) : hkill U V x.2 = true := by
  have hyU : ¬ (U.span x.2).Has y.1.val := by
    rw [hr, Shape.span_spec]
    exact hy
  have hyV : (V.span x.2).Has y.1.val := by simpa [hr] using hv
  have hxU := (U.span_spec x.1 x.2).mpr hx.1
  have hc := (shared_spec U V x.1 x.2).mpr hx
  have hle : x.1.val ≤ y.1.val := hl
  simp only [hkill, Bool.and_eq_true, Span.live_iff, decide_eq_true_eq]
  refine ⟨⟨x.1.val, hc⟩, Or.inr ?_⟩
  simp only [Span.Has] at hxU hyU hyV
  omega


theorem hkill_of_start (U V : Shape n) {x y : Grade n} (hr : x.2 = y.2) (hl : x.1 ≤ y.1)
    (hx : x ∉ V.support.set) (hu : x ∈ U.support.set) (hy : Common U V y) : hkill U V y.2 = true := by
  have hxV : ¬ (V.span y.2).Has x.1.val := by
    rw [← hr, Shape.span_spec]
    exact hx
  have hxU : (U.span y.2).Has x.1.val := by simpa [← hr] using hu
  have hyV := (V.span_spec y.1 y.2).mpr hy.2
  have hc := (shared_spec U V y.1 y.2).mpr hy
  have hle : x.1.val ≤ y.1.val := hl
  simp only [hkill, Bool.and_eq_true, Span.live_iff, decide_eq_true_eq]
  refine ⟨⟨y.1.val, hc⟩, Or.inl ?_⟩
  simp only [Span.Has] at hxU hxV hyV
  omega


theorem vkill_of_end (U V : Shape n) (i : Fin n)
    (hx : Common U V (i, 0)) (hy : (i, 1) ∉ U.support.set) (hv : (i, 1) ∈ V.support.set) :
    vkill U V 0 = true := by
  simp only [vkill, ↓reduceIte, Span.leaks_iff, Span.has_cap]
  exact ⟨i.val, ⟨(shared_spec U V _ _).mpr hx, (V.span_spec _ _).mpr hv⟩,
    fun h => hy ((U.span_spec _ _).mp h)⟩


theorem vkill_of_start (U V : Shape n) (i : Fin n)
    (hx : (i, 0) ∉ V.support.set) (hu : (i, 0) ∈ U.support.set) (hy : Common U V (i, 1)) :
    vkill U V 1 = true := by
  simp only [vkill, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Span.leaks_iff, Span.has_cap]
  exact ⟨i.val, ⟨(shared_spec U V _ _).mpr hy, (U.span_spec _ _).mpr hu⟩,
    fun h => hx ((V.span_spec _ _).mp h)⟩


theorem successor_cases {x y : Grade n} (h : y ∈ successors x) :
    (x.2 = y.2 ∧ x.1 ≤ y.1) ∨ (x.2 = 0 ∧ y.2 = 1 ∧ x.1 = y.1) := by
  rw [successors, List.mem_append] at h
  rcases h with h | h
  · split at h
    · simp only [List.mem_singleton] at h
      subst y
      exact Or.inl ⟨rfl, Nat.le_succ _⟩
    · simp at h
  · split at h
    · simp only [List.mem_singleton] at h
      subst y
      exact Or.inr ⟨‹x.2 = 0›, rfl, rfl⟩
    · simp at h


theorem rowAlive_of_common (U V : Shape n) {x : Grade n} (hx : Common U V x) :
    rowAlive U V x.2 = !(killed U V x.2 || (link U V && (killed U V 0 || killed U V 1))) := by
  have h : (shared U V x.2).live = true := Span.live_iff.mpr
    ⟨x.1.val, (shared_spec U V x.1 x.2).mpr hx⟩
  simp [rowAlive, h]


theorem rowAlive_link (U V : Shape n) (h : link U V = true) (r : Fin 2) :
    rowAlive U V r = !(killed U V 0 || killed U V 1) := by
  obtain ⟨i, h0, h1⟩ := (link_iff U V).mp h
  have hr : r = 0 ∨ r = 1 := by omega
  rcases hr with rfl | rfl
  · rw [rowAlive_of_common U V h0]
    cases e0 : killed U V 0 <;> cases e1 : killed U V 1 <;> simp [h, e0, e1]
  · rw [rowAlive_of_common U V h1]
    cases e0 : killed U V 0 <;> cases e1 : killed U V 1 <;> simp [h, e0, e1]


theorem rowKeys_mem (U V : Shape n) (r : Fin 2) :
    r ∈ rowKeys U V ↔ rowAlive U V r = true ∧ (link U V = false ∨ r = 0) := by
  have hr : r = 0 ∨ r = 1 := by omega
  rcases hr with rfl | rfl <;>
    cases e0 : rowAlive U V 0 <;> cases e1 : rowAlive U V 1 <;> cases e : link U V <;>
    simp [rowKeys, e0, e1, e, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide]


theorem rowRoot_mem (U V : Shape n) (r : Fin 2) :
    rowRoot U V r ∈ rowKeys U V ↔ rowAlive U V r = true := by
  rw [rowKeys_mem]
  cases e : link U V
  · simp [rowRoot, e]
  · simp [rowRoot, e, rowAlive_link U V e]


private def KeyInjective (a : Array (Fin 2)) : Prop :=
  Function.Injective (fun i : Fin a.size => a[i.val])


theorem rowKeys_injective (U V : Shape n) : KeyInjective (rowKeys U V) := by
  unfold rowKeys
  split <;> split <;> unfold KeyInjective Function.Injective <;> decide +revert


@[simp] theorem rowBasis_span (U V : Shape n) (r : Fin 2) :
    (rowBasis U V).span r = shared U V r := by
  have h : r = 0 ∨ r = 1 := by omega
  rcases h with rfl | rfl <;> simp [rowBasis, RowBasis.span, show (1 : Fin 2) ≠ 0 by decide]


theorem rowBasis_label (U V : Shape n) (x : Grade n) :
    (rowBasis U V).label x = if Common U V x then (rowKeys U V).finIdxOf? (rowRoot U V x.2) else none := by
  obtain ⟨i, r⟩ := x
  by_cases h : (shared U V r).Has i.val
  · have hc := (shared_spec U V i r).mp h
    simp only [RowBasis.label, rowBasis_span, h, hc, ite_true]
    rfl
  · have hc := (shared_spec U V i r).not.mp h
    simp only [RowBasis.label, RowBasis.count, rowBasis_span, h, hc, ite_false]
    rfl


theorem rowBasis_rep_spec [NeZero n] (U V : Shape n) (i : Fin (rowBasis U V).count) :
    let x := (rowBasis U V).rep i
    Common U V x ∧ x.2 ∈ rowKeys U V := by
  let r := (rowKeys U V)[i.val]'i.isLt
  have hr : r ∈ rowKeys U V := Array.getElem_mem i.isLt
  have h : rowAlive U V r = true := ((rowKeys_mem U V r).mp hr).1
  have l : (shared U V r).lo < (shared U V r).hi := by
    simpa only [Span.live, decide_eq_true_eq] using (Bool.and_eq_true_iff.mp h).1
  have hmod : (shared U V r).lo % n = (shared U V r).lo :=
    Nat.mod_eq_of_lt (l.trans_le (shared_hi U V r))
  refine ⟨?_, hr⟩
  apply (shared_spec U V (Fin.ofNat n ((rowBasis U V).span r).lo) r).mp
  rw [rowBasis_span]
  change (shared U V r).Has ((shared U V r).lo % n)
  rw [hmod]
  exact ⟨le_rfl, l⟩


theorem rowBasis_atRep [NeZero n] (U V : Shape n) (i : Fin (rowBasis U V).count) :
    (rowBasis U V).label ((rowBasis U V).rep i) = some i := by
  obtain ⟨hc, hmem⟩ := rowBasis_rep_spec U V i
  rw [rowBasis_label, ite_eq_left hc]
  change (rowKeys U V).finIdxOf? _ = some (show Fin (rowKeys U V).size from i)
  apply Array.finIdxOf?_eq_some_iff.mpr
  have hroot : rowRoot U V ((rowBasis U V).rep i).2 = ((rowBasis U V).rep i).2 := by
    rcases ((rowKeys_mem _ _ _).mp hmem).2 with h | h <;> simp [rowRoot, h]
  refine ⟨hroot.symm, ?_⟩
  intro j hj he
  have hinj : Function.Injective (fun q : Fin (rowKeys U V).size => (rowKeys U V)[q.val]) :=
    rowKeys_injective U V
  have eq : j = i := hinj (he.trans hroot)
  exact hj.ne eq


theorem rowBasis_none (U V : Shape n) (x : Grade n) (hc : Common U V x) :
    (rowBasis U V).label x = none ↔ rowAlive U V x.2 = false := by
  rw [rowBasis_label, ite_eq_left hc]
  change (rowKeys U V).finIdxOf? _ = (none : Option (Fin (rowKeys U V).size)) ↔ _
  rw [Array.finIdxOf?_eq_none_iff, rowRoot_mem]
  cases rowAlive U V x.2 <;> simp


theorem rowBasis_edge (U V : Shape n) :
    ∀ x y, CoordinateEdge U.support V.support x y → (rowBasis U V).label x = (rowBasis U V).label y := by
  apply label_edge_of_successors U.support V.support
  · intro x hx
    rw [rowBasis_label, ite_eq_right (show ¬ Common U V x from hx)]
    rfl
  intro x y hxy hu hv
  by_cases hx : Common U V x <;> by_cases hy : Common U V y
  · rw [rowBasis_label U V x, rowBasis_label U V y, ite_eq_left hx, ite_eq_left hy]
    rcases successor_cases hxy with ⟨hr, _⟩ | ⟨hr, hs, hi⟩
    · rw [hr]
    · have ex : x = (x.1, 0) := Prod.ext rfl hr
      have ey : y = (x.1, 1) := Prod.ext hi.symm hs
      have hl : link U V = true := link_of_vertical U V x.1 (ex ▸ hx) (ey ▸ hy)
      simp only [rowRoot, hl, ite_true]
      rfl
  · have hny : y ∉ U.support.set := fun h => hy ⟨h, hv⟩
    have hkill' : killed U V x.2 = true := by
      rcases successor_cases hxy with ⟨hr, hl⟩ | ⟨hr, hs, hi⟩
      · exact Bool.or_eq_true_iff.mpr (Or.inl (hkill_of_end U V hr hl hx hny hv))
      · refine Bool.or_eq_true_iff.mpr (Or.inr ?_)
        rw [hr]
        have ex : x = (x.1, 0) := Prod.ext rfl hr
        have ey : y = (x.1, 1) := Prod.ext hi.symm hs
        exact vkill_of_end U V x.1 (ex ▸ hx) (ey ▸ hny) (ey ▸ hv)
    rw [rowBasis_label U V y, ite_eq_right hy]
    exact (rowBasis_none U V x hx).mpr (by simp [rowAlive, hkill'])
  · have hnx : x ∉ V.support.set := fun h => hx ⟨hu, h⟩
    have hkill' : killed U V y.2 = true := by
      rcases successor_cases hxy with ⟨hr, hl⟩ | ⟨hr, hs, hi⟩
      · exact Bool.or_eq_true_iff.mpr (Or.inl (hkill_of_start U V hr hl hnx hu hy))
      · refine Bool.or_eq_true_iff.mpr (Or.inr ?_)
        rw [hs]
        have ex : x = (x.1, 0) := Prod.ext rfl hr
        have ey : y = (x.1, 1) := Prod.ext hi.symm hs
        exact vkill_of_start U V x.1 (ex ▸ hnx) (ex ▸ hu) (ey ▸ hy)
    rw [rowBasis_label U V x, ite_eq_right hx]
    exact ((rowBasis_none U V y hy).mpr (by simp [rowAlive, hkill'])).symm
  · rw [rowBasis_label U V x, rowBasis_label U V y, ite_eq_right hx, ite_eq_right hy]


def rowComponents [NeZero n] (U V : Shape n) :
    ComponentLabels U.support V.support (Fin (rowBasis U V).count) := by
  refine ⟨(rowBasis U V).label, (rowBasis U V).rep, rowBasis_atRep U V, ?_,
    rowBasis_edge U V, ?_, ?_⟩
  · intro x hx
    rw [rowBasis_label, ite_eq_right (show ¬ Common U V x from hx)]
    rfl
  · intro x hx
    by_cases hc : Common U V x
    · have hn := (rowBasis_none U V x hc).mp hx
      rw [rowAlive_of_common U V hc] at hn
      have hh : killed U V x.2 = true ∨
          (link U V = true ∧ (killed U V 0 = true ∨ killed U V 1 = true)) := by
        rw [Bool.not_eq_false'] at hn
        rcases Bool.or_eq_true_iff.mp hn with hk | hk
        · exact Or.inl hk
        · obtain ⟨hl, hs⟩ := Bool.and_eq_true_iff.mp hk
          exact Or.inr ⟨hl, Bool.or_eq_true_iff.mp hs⟩
      rcases hh with hk | ⟨hl, h0 | h1⟩
      · obtain ⟨z, y, he, hz, hy, hzy⟩ := killed_witness U V x.2 hk
        exact ⟨y, hy, (shared_same_row U V he.symm hc hz).trans hzy⟩
      · obtain ⟨z, y, _, hz, hy, hzy⟩ := killed_witness U V 0 h0
        exact ⟨y, hy, (shared_linked U V hl hc hz).trans hzy⟩
      · obtain ⟨z, y, _, hz, hy, hzy⟩ := killed_witness U V 1 h1
        exact ⟨y, hy, (shared_linked U V hl hc hz).trans hzy⟩
    · exact ⟨x, hc, .refl⟩
  · intro x i hi
    rw [rowBasis_label] at hi
    split at hi
    · rename_i hc
      obtain ⟨hrep, _⟩ := rowBasis_rep_spec U V i
      by_cases hl : link U V = true
      · exact shared_linked U V hl hc hrep
      · change (rowKeys U V).finIdxOf? _ = some (show Fin (rowKeys U V).size from i) at hi
        have he := (Array.finIdxOf?_eq_some_iff.mp hi).1
        have he' : ((rowBasis U V).rep i).2 = rowRoot U V x.2 := he
        exact shared_same_row U V (by simpa [rowRoot, hl] using he'.symm) hc hrep
    · simp at hi



end P2506_01828.LadderCertificate.WidthNine


open CategoryTheory Matrix P2208_00300


namespace P2506_01828.LadderCertificate.WidthNine


variable {n : ℕ} [NeZero n]


theorem rowInduced_entry (src dst : Array (RowBasis n)) (direct : Array (Array (RowBasis n)))
    (columns : Array (List SparseTerm)) (i : Fin (rowIndices dst).size)
    (j : Fin (rowIndices src).size) :
    (rowInduced src dst direct columns).toMatrix i j =
      let (u, q) := (rowIndices dst)[i.val]
      let (v, p) := (rowIndices src)[j.val]
      (rowRep? dst[u]! q).elim 0 (fun x => rowEntry src[v]! (direct[v]!)[u]! columns[v]! p u x) := by
  unfold DenseInt.toMatrix literal rowInduced
  simp (disch := simp [Array.size_map, i.isLt, j.isLt]) only [getElem!_pos, Array.getElem_map]


noncomputable def rowHomBasis {k : Type} [Field k] (U S : Shape n) (p : Fin (rowBasis U S).count) :
    U.support.module k ⟶ S.support.module k :=
  (coordinatesEquiv (rowComponents U S)).symm (fun j => if j = p then 1 else 0)


noncomputable def rowHomCell {k : Type} [Field k] (S T : Shape n)
    (col : List SparseTerm) (dst : ℕ) : S.support.module k ⟶ T.support.module k :=
  (coordinatesEquiv (rowComponents S T)).symm (fun j => componentCoeff col dst j.val)


theorem rowEntry_coordinate {k : Type} [Field k] (U S T : Shape n) (col : List SparseTerm)
    (dst : ℕ) (p : Fin (rowBasis U S).count) (q : Fin (rowBasis U T).count) :
    (rowEntry (rowBasis U S) (rowBasis S T) col p.val dst ((rowBasis U T).rep q) : k) =
    coordinatesEquiv (rowComponents U T) (rowHomBasis U S p ≫ rowHomCell S T col dst) q := by
  let x := (rowBasis U T).rep q
  change (rowEntry (rowBasis U S) (rowBasis S T) col p.val dst x : k) =
    coordinate U.support T.support (rowHomBasis U S p ≫ rowHomCell S T col dst) x
  rw [coordinate_comp, rowHomBasis, rowHomCell, coordinate_coordinatesEquiv_symm,
    coordinate_coordinatesEquiv_symm]
  change (rowEntry (rowBasis U S) (rowBasis S T) col p.val dst x : k) =
    ((rowBasis U S).label x).elim 0 (fun j => if j = p then 1 else 0) *
      ((rowBasis S T).label x).elim 0 (fun j => (componentCoeff col dst j.val : k))
  cases e : (rowBasis U S).label x with
  | none => simp [rowEntry, e]
  | some j =>
    cases f : (rowBasis S T).label x <;> simp [rowEntry, e, f, Fin.ext_iff]


theorem verifyFastWindow_exact (k : Type) [Field k]
    (ps : List (DenseInt × DenseInt)) (bs : List ContractData) (h : verifyFastWindows ps bs = true)
    (ok : ∀ b ∈ bs, b.check = true)
    (p : DenseInt × DenseInt) (hp : p ∈ ps) : denseExact k p.1 p.2 := by
  induction ps generalizing bs with
  | nil => simp at hp
  | cons q qs ih =>
    cases bs with
    | nil => simp [verifyFastWindows] at h
    | cons b bs =>
      simp only [verifyFastWindows, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hp with rfl | hp
      · have hm : b.D = p.1 ∧ b.E = p.2 := of_decide_eq_true h.1
        rw [← hm.1, ← hm.2]
        exact (CheckedBlock.mk b (ok _ (List.mem_cons_self ..))).denseExact k
      · exact ih bs h.2 (fun _ hm => ok _ (List.mem_cons_of_mem _ hm)) hp




end P2506_01828.LadderCertificate.WidthNine
