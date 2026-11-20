import P2506_01828.LadderCertificate.WidthNine.UpperBridge
import P2506_01828.LadderCertificate.WidthNine.HomEndpoints
import P2506_01828.LadderCertificate.WidthFour.SpreadAugmentation

open P2506_01828.LadderCertificate.WidthFour (radical_spread_end_iff_zero radical_spread_of_ne)


open CategoryTheory CategoryTheory.Limits P2506_01828 P2208_00300 P2410_22242

noncomputable section

namespace P2506_01828.LadderCertificate.WidthNine

open private spreadPFD from P2506_01828.FiniteSpread

variable {n : ℕ} {k : Type} [Field k]

private theorem single_mem {r : Fin 2} {a b x : Fin n} {i : Fin 2} :
    (x, i) ∈ (Shape.single r a b).support.set ↔ i = r ∧ a ≤ x ∧ x ≤ b := by
  simp [Shape.support, Shape.contains]

private theorem double_mem0 {a b c d x : Fin n} (h : (Shape.double a b c d).Valid) :
    (x, (0 : Fin 2)) ∈ (Shape.double a b c d).support.set ↔ b ≤ x ∧ x ≤ d := by
  simp only [Shape.Valid] at h
  simp [Shape.support, Shape.contains, h]

private theorem double_mem1 {a b c d x : Fin n} (h : (Shape.double a b c d).Valid) :
    (x, (1 : Fin 2)) ∈ (Shape.double a b c d).support.set ↔ a ≤ x ∧ x ≤ c := by
  simp only [Shape.Valid] at h
  simp [Shape.support, Shape.contains, h, show (1 : Fin 2) ≠ 0 by decide]

private theorem single_support_ne_double {i : Fin 2} {l r a b c d : Fin n}
    (h : (Shape.double a b c d).Valid) :
    (Shape.single i l r).support ≠ (Shape.double a b c d).support := by
  intro e
  have h0 := (double_mem0 h).mpr (show b ≤ b ∧ b ≤ d from ⟨le_rfl, h.2.1.trans h.2.2⟩)
  have h1 := (double_mem1 h).mpr (show a ≤ b ∧ b ≤ c from ⟨h.1, h.2.1⟩)
  rw [← e] at h0 h1
  exact (show (0 : Fin 2) ≠ 1 by decide) ((single_mem.mp h0).1.trans (single_mem.mp h1).1.symm)

theorem Shape.eq_of_support_eq {U V : Shape n} (hu : U.Valid) (hv : V.Valid)
    (e : U.support = V.support) : U = V := by
  cases U with
  | single u l r =>
    cases V with
    | single v a b =>
      have h1 := single_mem.mpr (show u = u ∧ l ≤ l ∧ l ≤ r from ⟨rfl, le_rfl, hu⟩)
      have h2 := single_mem.mpr (show u = u ∧ l ≤ r ∧ r ≤ r from ⟨rfl, hu, le_rfl⟩)
      have h3 := single_mem.mpr (show v = v ∧ a ≤ a ∧ a ≤ b from ⟨rfl, le_rfl, hv⟩)
      have h4 := single_mem.mpr (show v = v ∧ a ≤ b ∧ b ≤ b from ⟨rfl, hv, le_rfl⟩)
      rw [e] at h1 h2
      rw [← e] at h3 h4
      have er := (single_mem.mp h1).1
      have el := le_antisymm (single_mem.mp h3).2.1 (single_mem.mp h1).2.1
      have eu := le_antisymm (single_mem.mp h2).2.2 (single_mem.mp h4).2.2
      rw [er, el, eu]
    | double a b c d => exact False.elim (single_support_ne_double hv e)
  | double a b c d =>
    cases V with
    | single u l r => exact False.elim (single_support_ne_double hu e.symm)
    | double p q t z =>
      have cmp (x : Fin n) (i : Fin 2) :
          (x, i) ∈ (Shape.double a b c d).support.set ↔
            (x, i) ∈ (Shape.double p q t z).support.set := by rw [e]
      have top (x : Fin n) : (a ≤ x ∧ x ≤ c) ↔ (p ≤ x ∧ x ≤ t) :=
        (double_mem1 hu).symm.trans ((cmp x 1).trans (double_mem1 hv))
      have bot (x : Fin n) : (b ≤ x ∧ x ≤ d) ↔ (q ≤ x ∧ x ≤ z) :=
        (double_mem0 hu).symm.trans ((cmp x 0).trans (double_mem0 hv))
      have htop := hu.1.trans hu.2.1
      have htop' := hv.1.trans hv.2.1
      have hbot := hu.2.1.trans hu.2.2
      have hbot' := hv.2.1.trans hv.2.2
      have ea := le_antisymm ((top p).mpr ⟨le_rfl, htop'⟩).1 ((top a).mp ⟨le_rfl, htop⟩).1
      have eb := le_antisymm ((bot q).mpr ⟨le_rfl, hbot'⟩).1 ((bot b).mp ⟨le_rfl, hbot⟩).1
      have ec := le_antisymm ((top c).mp ⟨htop, le_rfl⟩).2 ((top t).mpr ⟨htop', le_rfl⟩).2
      have ed := le_antisymm ((bot d).mp ⟨hbot, le_rfl⟩).2 ((bot z).mpr ⟨hbot', le_rfl⟩).2
      rw [ea, eb, ec, ed]

def Shape.asSpread (s : Shape n) (h : s.Valid) : Spread (Grade n) :=
  ⟨s.support, s.nonempty h, s.connected h⟩

private theorem asSpread_eq_of_support_eq {s : Shape n} (h : s.Valid) {S : Spread (Grade n)}
    (he : s.support = S.toConvexSupport) : s.asSpread h = S := by
  cases S
  cases he
  rfl

private theorem asSpread_eq_iff {s t : Shape n} (hs : s.Valid) (ht : t.Valid) :
    s.asSpread hs = t.asSpread ht ↔ s = t := by
  constructor
  · intro h
    exact Shape.eq_of_support_eq hs ht (congrArg Spread.toConvexSupport h)
  · intro h
    subst t
    rfl

local instance : HasFiniteBiproducts (PMod (Grade n) k) := HasFiniteBiproducts.of_hasFiniteProducts

private theorem spreadDecomposable_family (ss : Array (Shape n)) (h : ∀ t ∈ ss, t.Valid) :
    SpreadDecomposable (⨁ familyModule (k := k) ss) := by
  let S (i : Fin ss.size) : Spread (Grade n) :=
    (ShapeArray.at ss i).asSpread (h _ (Array.getElem_mem i.isLt))
  let T (i : Fin ss.size) : FPSpread (Grade n) k :=
    ⟨S i, (finite_fp_iff_pfd _).mpr (spreadPFD _)⟩
  exact (spreadDecomposable_iff_spreadSum _).mpr ⟨ss.size, T, ⟨biproduct.isoCoproduct _⟩⟩

private theorem homTail_postIso {P : Type} [PartialOrder P]
    {X Y Z : PMod P k} {f : X ⟶ Y} {j : ℕ} (h : HomTail f j) (i : Y ≅ Z) :
    HomTail (f ≫ i.hom) j := by
  cases h with
  | last f p h =>
    refine HomTail.last _ p (fun S a b e => h S ?_)
    apply (cancel_mono i.hom).mp
    simpa only [Category.assoc] using e
  | next f g p j h t =>
    refine HomTail.next _ g p j (fun S a => ?_) t
    change a ≫ f ≫ i.hom = 0 ↔ _
    rw [← Category.assoc, ← show (0 : S.module k ⟶ Y) ≫ i.hom = 0 from zero_comp]
    exact ((cancel_mono i.hom).trans (h S a))

private theorem lastFamily_snoc (base : Array (Shape n)) (xs : List (FastStep n)) (s : FastStep n) :
    lastFamily base (xs ++ [s]) = s.summands := by
  induction xs generalizing base with
  | nil => rfl
  | cons t xs ih => exact ih t.summands

variable [NeZero n]

private theorem fastTail (r : FastSeries n)
    (hvalid : ∀ s ∈ r.steps, ∀ t ∈ s.summands, t.Valid)
    (hex : ∀ U : Shape n, U.Valid → r.HomExact U k)
    (ys xs : List (FastStep n)) (s : FastStep n) (hsteps : r.steps = xs ++ s :: ys) :
    HomTail (s.hom (k := k) (lastFamily #[r.target] xs)) ys.length := by
  have p (xs ys : List (FastStep n)) (s : FastStep n) (hs : r.steps = xs ++ s :: ys) :
      SpreadDecomposable (⨁ familyModule (k := k) s.summands) :=
    spreadDecomposable_family s.summands (hvalid s (hs.symm ▸ List.mem_append_right xs (by simp)))
  induction ys generalizing xs s with
  | nil =>
    exact HomTail.last _ (p xs [] s hsteps) (fun S => by
      obtain ⟨⟨U, hU⟩, _, e⟩ := support_exhaustive S.toConvexSupport S.connected.1 S.connected.2
      rw [← asSpread_eq_of_support_eq hU e]
      exact (hex U hU).terminal s xs hsteps)
  | cons t ys ih =>
    refine HomTail.next _ (t.hom s.summands) (p xs (t :: ys) s hsteps) ys.length ?_ ?_
    · intro S
      obtain ⟨⟨U, hU⟩, _, e⟩ := support_exhaustive S.toConvexSupport S.connected.1 S.connected.2
      rw [← asSpread_eq_of_support_eq hU e]
      exact (hex U hU).interior s t xs ys hsteps
    · have e : r.steps = (xs ++ [s]) ++ t :: ys := by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hsteps
      let Q (ds : Array (Shape n)) := HomTail (t.hom (k := k) ds) ys.length
      have hQ : Q (lastFamily #[r.target] (xs ++ [s])) := ih (xs ++ [s]) t e
      exact Eq.mp (congrArg Q (lastFamily_snoc #[r.target] xs s)) hQ

private def targetBiproductIso (r : FastSeries n) (hr : r.target.Valid) :
    (⨁ familyModule (k := k) #[r.target]) ≅ (r.target.asSpread hr).module k := by
  let f : Fin 1 → PMod (Grade n) k := familyModule #[r.target]
  have hi (i : Fin 1) : ShapeArray.at #[r.target] i = r.target := by
    have e : i = 0 := Subsingleton.elim _ _
    rw [e]
    rfl
  exact biproductUniqueIso f ≪≫ eqToIso (congrArg (fun s : Shape n => s.support.module k) (hi default))

theorem FastSeries.ambientSimpleResolution (r : FastSeries n) (hr : r.target.Valid)
    (hn : r.steps ≠ []) (hvalid : ∀ s ∈ r.steps, ∀ t ∈ s.summands, t.Valid)
    (hex : ∀ U : Shape n, U.Valid → r.HomExact U k) :
    AmbientSimpleResolution (k := k) (r.target.asSpread hr) r.steps.length := by
  obtain ⟨s, xs, hsteps⟩ := List.exists_cons_of_ne_nil hn
  let q := targetBiproductIso (k := k) r hr
  have ht := fastTail r hvalid hex xs [] s hsteps
  refine ⟨⟨_, s.hom #[r.target] ≫ q.hom, xs.length, by simp [hsteps], homTail_postIso ht q, ?_⟩⟩
  intro S g
  obtain ⟨⟨U, hU⟩, _, e⟩ := support_exhaustive S.toConvexSupport S.connected.1 S.connected.2
  revert g
  rw [← asSpread_eq_of_support_eq hU e]
  intro g
  have hl : (∃ a : (U.asSpread hU).module k ⟶ ⨁ familyModule s.summands,
      a ≫ s.hom #[r.target] = g ≫ q.inv) ↔ U ≠ r.target ∨ g ≫ q.inv = 0 :=
    (hex U hU).head s xs hsteps (g ≫ q.inv)
  have he : (∃ a, a ≫ s.hom #[r.target] ≫ q.hom = g) ↔ U ≠ r.target ∨ g = 0 := by
    have hzero : g ≫ q.inv = 0 ↔ g = 0 := by simp
    refine (Iff.trans ?_ hl).trans (or_congr Iff.rfl hzero)
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a, by simpa [Category.assoc] using congrArg (· ≫ q.inv) ha⟩
    · rintro ⟨a, ha⟩
      exact ⟨a, by simpa [Category.assoc] using congrArg (· ≫ q.hom) ha⟩
  rw [he]
  by_cases h : U = r.target
  · subst U
    simpa using radical_spread_end_iff_zero (r.target.asSpread hr) g
  · have hn' : U.asSpread hU ≠ r.target.asSpread hr := fun h' => h ((asSpread_eq_iff hU hr).mp h')
    simp [h, radical_spread_of_ne hn' g]

theorem FastSeries.ambientSimpleResolution_of_length_le (r : FastSeries n) (hr : r.target.Valid)
    (hn : r.steps ≠ []) (hvalid : ∀ s ∈ r.steps, ∀ t ∈ s.summands, t.Valid)
    (hex : ∀ U : Shape n, U.Valid → r.HomExact U k) (m : ℕ) (hm : r.steps.length ≤ m) :
    AmbientSimpleResolution (k := k) (r.target.asSpread hr) m := by
  obtain ⟨X, f, j, hj, t, h⟩ := (r.ambientSimpleResolution hr hn hvalid hex).exists_head
  exact ⟨⟨X, f, j, hj.trans hm, t, h⟩⟩

theorem spreadGlobalDim_le_of_fastSeries (d : ℕ)
    (h : ∀ T : Shape n, T.Valid → ∃ r : FastSeries n,
      r.target = T ∧ r.steps ≠ [] ∧ r.steps.length ≤ d + 2 ∧
      (∀ s ∈ r.steps, ∀ t ∈ s.summands, t.Valid) ∧
      (∀ U : Shape n, U.Valid → r.HomExact U k)) : spreadGlobalDim (Grade n) k ≤ d := by
  apply spreadGlobalDim_le_of_ambient
  intro S
  obtain ⟨⟨T, hT⟩, _, e⟩ := support_exhaustive S.toConvexSupport S.connected.1 S.connected.2
  rw [← asSpread_eq_of_support_eq hT e]
  obtain ⟨r, hr, hn, hm, hvalid, hex⟩ := h T hT
  subst T
  exact r.ambientSimpleResolution_of_length_le hT hn hvalid hex (d + 2) hm

end P2506_01828.LadderCertificate.WidthNine
