import P2506_01828.LadderCertificate.WidthFour.Masks

open CategoryTheory P2208_00300

namespace P2506_01828.LadderCertificate.WidthFour

def maskEdge (s t : ℕ) (a b : Grade) : Prop :=
  (a ≤ b ∧ hasGrade s a ∧ hasGrade t b) ∨ (b ≤ a ∧ hasGrade s b ∧ hasGrade t a)

instance (s t : ℕ) (a b : Grade) : Decidable (maskEdge s t a b) :=
  inferInstanceAs (Decidable ((a ≤ b ∧ hasGrade s a ∧ hasGrade t b) ∨
    (b ≤ a ∧ hasGrade s b ∧ hasGrade t a)))

def outsideIntersection (s t : ℕ) (a : Grade) : Prop := ¬ (hasGrade s a ∧ hasGrade t a)

instance (s t : ℕ) (a : Grade) : Decidable (outsideIntersection s t a) :=
  inferInstanceAs (Decidable (¬ (hasGrade s a ∧ hasGrade t a)))

structure LabelData (n : ℕ) where
  index : Grade → Option (Fin n)
  representative : Fin n → Grade
  next : Grade → Grade
  depth : Grade → ℕ

def rootOK {n : ℕ} (s t : ℕ) (l : LabelData n) (a : Grade) : Prop :=
  (l.index a).elim (outsideIntersection s t a) (fun i => a = l.representative i)

instance {n : ℕ} (s t : ℕ) (l : LabelData n) (a : Grade) : Decidable (rootOK s t l a) := by
  unfold rootOK
  cases l.index a with
  | none => exact inferInstanceAs (Decidable (outsideIntersection s t a))
  | some i => exact inferInstanceAs (Decidable (a = l.representative i))

def ValidateLabels {n : ℕ} (s t : ℕ) (l : LabelData n) : Prop :=
  (∀ i, l.index (l.representative i) = some i) ∧
  (∀ a, outsideIntersection s t a → l.index a = none) ∧
  (∀ a b, maskEdge s t a b → l.index a = l.index b) ∧
  (∀ a, rootOK s t l a ∨ (maskEdge s t a (l.next a) ∧ l.depth (l.next a) < l.depth a))

instance {n : ℕ} (s t : ℕ) (l : LabelData n) : Decidable (ValidateLabels s t l) :=
  inferInstanceAs (Decidable ((∀ i, l.index (l.representative i) = some i) ∧
    (∀ a, outsideIntersection s t a → l.index a = none) ∧
    (∀ a b, maskEdge s t a b → l.index a = l.index b) ∧
    (∀ a, rootOK s t l a ∨ (maskEdge s t a (l.next a) ∧ l.depth (l.next a) < l.depth a))))

theorem reachesRoot {n s t : ℕ} {l : LabelData n} (h : ValidateLabels s t l) (a : Grade) :
    ∃ b, rootOK s t l b ∧ l.index a = l.index b ∧ Relation.ReflTransGen (maskEdge s t) a b := by
  induction hd : l.depth a using Nat.strong_induction_on generalizing a with
  | ind d ih =>
    rcases h.2.2.2 a with hr | ⟨he, hl⟩
    · exact ⟨a, hr, rfl, .refl⟩
    · obtain ⟨b, hr, hi, hb⟩ := ih _ (hd ▸ hl) (l.next a) rfl
      exact ⟨b, hr, (h.2.2.1 a (l.next a) he).trans hi, Relation.ReflTransGen.head he hb⟩

def checkedLabels {n s t : ℕ} (hs : ConvexMask s) (ht : ConvexMask t)
    (l : LabelData n) (h : ValidateLabels s t l) :
    ComponentLabels (maskSupport s hs) (maskSupport t ht) (Fin n) where
  label := l.index
  representative := l.representative
  at_rep := h.1
  outside := h.2.1
  edge := h.2.2.1
  reach_zero := by
    intro a ha
    obtain ⟨b, hr, hi, hb⟩ := reachesRoot h a
    have eq : l.index b = none := hi.symm.trans ha
    refine ⟨b, ?_, hb⟩
    change outsideIntersection s t b
    simpa only [rootOK, eq, Option.elim] using hr
  reach_rep := by
    intro a i ha
    obtain ⟨b, hr, hi, hb⟩ := reachesRoot h a
    have eq : l.index b = some i := hi.symm.trans ha
    have et : b = l.representative i := by simpa only [rootOK, eq, Option.elim] using hr
    change Relation.ReflTransGen (maskEdge s t) a (l.representative i)
    exact et ▸ hb

end P2506_01828.LadderCertificate.WidthFour
