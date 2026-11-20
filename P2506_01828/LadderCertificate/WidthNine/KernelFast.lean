import Init.Data.Array.Find

namespace P2506_01828.LadderCertificate.WidthNine
variable {n : Nat}

abbrev Grade (n : Nat) := Fin n × Fin 2


inductive Shape (n : Nat) where
  | single (r : Fin 2) (a b : Fin n) : Shape n
  | double (a b c d : Fin n) : Shape n
  deriving DecidableEq


def Shape.Valid : Shape n → Prop
  | .single _ a b => a ≤ b
  | .double a b c d => a ≤ b ∧ b ≤ c ∧ c ≤ d


instance (s : Shape n) : Decidable s.Valid :=
  match s with
  | .single _ _ _ => inferInstanceAs (Decidable (_ ≤ _))
  | .double _ _ _ _ => inferInstanceAs (Decidable (_ ≤ _ ∧ _ ≤ _ ∧ _ ≤ _))


def Shape.contains : Shape n → Grade n → Bool
  | .single r a b, x => decide (x.2 = r ∧ a ≤ x.1 ∧ x.1 ≤ b)
  | .double a b c d, x => decide (a ≤ b ∧ b ≤ c ∧ c ≤ d) &&
    (if x.2 = 0 then decide (b ≤ x.1 ∧ x.1 ≤ d) else decide (a ≤ x.1 ∧ x.1 ≤ c))


structure SparseTerm where
  dst : Nat
  component : Nat
  mask : Nat
  coefficient : Int


def componentCoeff (col : List SparseTerm) (dst component : Nat) : Int :=
  (col.map fun t => if t.dst = dst ∧ t.component = component then t.coefficient else 0).sum


structure DenseInt where
  rows : Nat
  cols : Nat
  entries : Array (Array Int)
  deriving DecidableEq


def DenseInt.zero (rows cols : Nat) : DenseInt :=
  ⟨rows, cols, Array.replicate rows (Array.replicate cols 0)⟩


def DenseInt.identity (n : Nat) : DenseInt :=
  ⟨n, n, (Array.range n).map fun i => (Array.range n).map fun j => if i = j then 1 else 0⟩


structure ContractData where
  a : Nat
  b : Nat
  c : Nat
  d : Array (Array Int)
  e : Array (Array Int)
  h : Array (Array Int)
  j : Array (Array Int)


def ContractData.D (w : ContractData) : DenseInt := ⟨w.a, w.b, w.d⟩

def ContractData.E (w : ContractData) : DenseInt := ⟨w.b, w.c, w.e⟩

structure Span where
  lo : Nat
  hi : Nat


def Span.Has (s : Span) (i : Nat) : Prop := s.lo ≤ i ∧ i < s.hi

instance (s : Span) (i : Nat) : Decidable (s.Has i) := inferInstanceAs (Decidable (_ ∧ _))


def Span.cap (s t : Span) : Span := ⟨max s.lo t.lo, min s.hi t.hi⟩

def Span.live (s : Span) : Bool := decide (s.lo < s.hi)

def Span.leaks (s t : Span) : Bool := s.live && decide (s.lo < t.lo ∨ t.hi < s.hi)


def Shape.span : Shape n → Fin 2 → Span
  | .single r a b, q => if q = r then ⟨a.val, b.val + 1⟩ else ⟨0, 0⟩
  | .double a b c d, q => if a ≤ b ∧ b ≤ c ∧ c ≤ d then
      if q = 0 then ⟨b.val, d.val + 1⟩ else ⟨a.val, c.val + 1⟩ else ⟨0, 0⟩


def shared (U V : Shape n) (r : Fin 2) : Span := (U.span r).cap (V.span r)


def link (U V : Shape n) : Bool := ((shared U V 0).cap (shared U V 1)).live


def hkill (U V : Shape n) (r : Fin 2) : Bool :=
  (shared U V r).live && decide ((U.span r).lo < (V.span r).lo ∨ (U.span r).hi < (V.span r).hi)


def vkill (U V : Shape n) (r : Fin 2) : Bool :=
  if r = 0 then ((shared U V 0).cap (V.span 1)).leaks (U.span 1)
  else ((shared U V 1).cap (U.span 0)).leaks (V.span 0)


def killed (U V : Shape n) (r : Fin 2) : Bool := hkill U V r || vkill U V r


def rowAlive (U V : Shape n) (r : Fin 2) : Bool :=
  (shared U V r).live && !(killed U V r || (link U V && (killed U V 0 || killed U V 1)))


def rowRoot (U V : Shape n) (r : Fin 2) : Fin 2 := if link U V then 0 else r


def rowKeys (U V : Shape n) : Array (Fin 2) :=
  if rowAlive U V 0 then
    if !link U V && rowAlive U V 1 then #[0, 1] else #[0]
  else if !link U V && rowAlive U V 1 then #[1] else #[]


instance : Inhabited Span := ⟨⟨0, 0⟩⟩


structure RowBasis (n : Nat) where
  lower : Span
  upper : Span
  linked : Bool
  rows : Array (Fin 2)
  deriving Inhabited


def rowBasis (U V : Shape n) : RowBasis n :=
  ⟨shared U V 0, shared U V 1, link U V, rowKeys U V⟩


def RowBasis.count (b : RowBasis n) : Nat := b.rows.size


def RowBasis.span (b : RowBasis n) (r : Fin 2) : Span := if r = 0 then b.lower else b.upper


def RowBasis.label (b : RowBasis n) (x : Grade n) : Option (Fin b.count) :=
  if (b.span x.2).Has x.1.val then b.rows.finIdxOf? (if b.linked then 0 else x.2) else none


def RowBasis.rep [NeZero n] (b : RowBasis n) (i : Fin b.count) : Grade n :=
  let r := b.rows[i.val]'i.isLt
  (Fin.ofNat n (b.span r).lo, r)


def rowIndices (d : Array (RowBasis n)) : Array (Nat × Nat) :=
  (Array.range d.size).flatMap fun i => (Array.range (d[i]!).count).map fun j => (i, j)


def rowEntry (src direct : RowBasis n) (col : List SparseTerm) (p dst : Nat) (x : Grade n) : Int :=
  if (src.label x).any (fun j => j.val == p) then
    (direct.label x).elim 0 (fun j => componentCoeff col dst j.val)
  else 0


variable [NeZero n]

def rowRep? (b : RowBasis n) (q : Nat) : Option (Grade n) :=
  if h : q < b.count then some (b.rep ⟨q, h⟩) else none


def rowInduced (src dst : Array (RowBasis n)) (direct : Array (Array (RowBasis n)))
    (columns : Array (List SparseTerm)) : DenseInt :=
  let cols := rowIndices src
  let rows := rowIndices dst
  ⟨rows.size, cols.size, rows.map fun (i, q) =>
    cols.map fun (j, p) => (rowRep? dst[i]! q).elim 0
      (fun x => rowEntry src[j]! (direct[j]!)[i]! columns[j]! p i x)⟩


structure FastStep (n : Nat) where
  summands : Array (Shape n)
  columns : Array (List SparseTerm)


def familyBases (U : Shape n) (ss : Array (Shape n)) : Array (RowBasis n) := ss.map (rowBasis U)


def FastStep.direct (s : FastStep n) (target : Array (Shape n)) : Array (Array (RowBasis n)) :=
  s.summands.map fun S => familyBases S target


def FastStep.matrix (s : FastStep n) (source : Shape n) (target : Array (Shape n)) : DenseInt :=
  rowInduced (familyBases source s.summands) (familyBases source target) (s.direct target) s.columns


structure FastSeries (n : Nat) where
  target : Shape n
  steps : List (FastStep n)


def FastSeries.evalMatrices (series : FastSeries n) (U : Shape n) : List DenseInt :=
  (series.steps.zip (#[series.target] :: series.steps.map FastStep.summands)).map fun (s, t) => s.matrix U t


def FastSeries.augmentation (series : FastSeries n) (U : Shape n) : DenseInt :=
  if U = series.target then DenseInt.identity 1 else DenseInt.zero 0 (rowBasis U series.target).count


def FastSeries.windows (series : FastSeries n) (U : Shape n) : List (DenseInt × DenseInt) :=
  let aug := series.augmentation U
  let ds := aug :: series.evalMatrices U
  let last := ds.getLastD aug
  (DenseInt.zero 0 aug.rows :: ds).zip (ds ++ [DenseInt.zero last.cols 0])


def verifyFastWindows : List (DenseInt × DenseInt) → List ContractData → Bool
  | [], [] => true
  | p :: ps, b :: bs => decide (b.D = p.1 ∧ b.E = p.2) && verifyFastWindows ps bs
  | _, _ => false


end P2506_01828.LadderCertificate.WidthNine
