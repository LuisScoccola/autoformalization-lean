import P2005_09048.Defs

/-!
# Section 5 and Appendix A.4 of 2005.09048: structure of one-parameter hierarchical clusterings

Theorem 113 (Crawley-Boevey) and Lemmas 114–117 concern the persistence module `FH`; they are
not stated. Proposition 71 (barcode by minimal-leaf removal) is not stated; Corollary 118
records its consequence used later.
-/

open MeasureTheory Topology Filter Set
open scoped NNReal ENNReal Classical

noncomputable section

namespace P2005_09048

open Clustering

variable {X Y : Type}

private theorem cluster_eq_of_point {K : Clustering X} {A B : Set X}
    (ha : A ∈ K.clusters) (hb : B ∈ K.clusters) {x : X} (hxa : x ∈ A) (hxb : x ∈ B) : A = B := by
  by_contra h
  exact Set.disjoint_left.mp (K.disjoint A ha B hb h) hxa hxb

private theorem cluster_eq_of_subsets {K : Clustering X} {A B C : Set X}
    (ha : A ∈ K.clusters) (hb : B ∈ K.clusters) (hc : C.Nonempty)
    (hca : C ⊆ A) (hcb : C ⊆ B) : A = B := by
  obtain ⟨x, hx⟩ := hc
  exact cluster_eq_of_point ha hb (hca hx) (hcb hx)

private theorem nodeLe_refl {H : ℝ → Clustering X} (a : Cl H) : (a.1 ≤ a.1 ∧ a.2.1 ⊆ a.2.1) :=
  ⟨le_rfl, subset_rfl⟩

private theorem nodeLe_trans {H : ℝ → Clustering X} {a b c : Cl H}
    (hab : (a.1 ≤ b.1 ∧ a.2.1 ⊆ b.2.1)) (hbc : (b.1 ≤ c.1 ∧ b.2.1 ⊆ c.2.1)) : (a.1 ≤ c.1 ∧ a.2.1 ⊆ c.2.1) :=
  ⟨hab.1.trans hbc.1, hab.2.trans hbc.2⟩

private theorem node_eq_of_upper {H : ℝ → Clustering X} {a b c : Cl H}
    (hab : (a.1 ≤ b.1 ∧ a.2.1 ⊆ b.2.1)) (hac : (a.1 ≤ c.1 ∧ a.2.1 ⊆ c.2.1)) (he : b.1 = c.1) : b = c := by
  rcases b with ⟨s, B⟩
  rcases c with ⟨t, C⟩
  cases he
  have hBC : B.val = C.val := cluster_eq_of_subsets B.2 C.2 ((H a.1).nonempty _ a.2.2) hab.2 hac.2
  cases Subtype.ext hBC
  rfl

private theorem nodeUp_exists {H : ℝ → Clustering X} (hH : Monotone H)
    (a : Cl H) (r : ℝ) (hr : a.1 ≤ r) : ∃ C : (H r).clusters, a.2.1 ⊆ C.1 := by
  obtain ⟨B, hB, hAB⟩ := hH hr _ a.2.2
  exact ⟨⟨B, hB⟩, hAB⟩

private theorem nodeUp_le {H : ℝ → Clustering X} (hH : Monotone H)
    (a : Cl H) (r : ℝ) (hr : a.1 ≤ r) : (a.1 ≤ ((⟨r, (nodeUp_exists hH a r hr).choose⟩ : Cl H)).1 ∧ a.2.1 ⊆ ((⟨r, (nodeUp_exists hH a r hr).choose⟩ : Cl H)).2.1) :=
  ⟨hr, (nodeUp_exists hH a r hr).choose_spec⟩

private theorem nodeLe_of_common {H : ℝ → Clustering X} (hH : Monotone H)
    {a b c : Cl H} (hab : (a.1 ≤ b.1 ∧ a.2.1 ⊆ b.2.1)) (hac : (a.1 ≤ c.1 ∧ a.2.1 ⊆ c.2.1)) (hbc : b.1 ≤ c.1) : (b.1 ≤ c.1 ∧ b.2.1 ⊆ c.2.1) := by
  have h := nodeUp_le hH b c.1 hbc
  rwa [node_eq_of_upper (nodeLe_trans hab h) hac rfl] at h

private theorem nodeLe_of_point {H : ℝ → Clustering X} (hH : Monotone H)
    {a b : Cl H} (hr : a.1 ≤ b.1) {x : X} (ha : x ∈ a.2.1) (hb : x ∈ b.2.1) : (a.1 ≤ b.1 ∧ a.2.1 ⊆ b.2.1) := by
  have h := nodeUp_le hH a b.1 hr
  have he : ((⟨b.1, (nodeUp_exists hH a b.1 hr).choose⟩ : Cl H)).2.1 = b.2.1 :=
    cluster_eq_of_point ((⟨b.1, (nodeUp_exists hH a b.1 hr).choose⟩ : Cl H)).2.2 b.2.2 (h.2 ha) hb
  exact ⟨hr, he ▸ h.2⟩

private theorem pcRel_intro {H : ℝ → Clustering X} (hH : Monotone H) {a b : Cl H}
    (hab : (a.1 ≤ b.1 ∧ a.2.1 ⊆ b.2.1))
    (uniq : ∀ c d : Cl H, a.1 ≤ c.1 → c.1 = d.1 → (c.1 ≤ b.1 ∧ c.2.1 ⊆ b.2.1) → (d.1 ≤ b.1 ∧ d.2.1 ⊆ b.2.1) → c = d) :
    pcRel H a b := by
  refine ⟨hab.1, hab.2, ?_⟩
  intro r hr
  let c := (⟨r, (nodeUp_exists hH a r hr.1).choose⟩ : Cl H)
  have hcb := nodeLe_of_common hH (nodeUp_le hH a r hr.1) hab hr.2
  refine ⟨c.2.1, ⟨c.2.2, hcb.2⟩, ?_⟩
  rintro D ⟨hD, hDb⟩
  let d : Cl H := ⟨r, D, hD⟩
  exact congrArg (fun e : Cl H => e.2.1) (uniq d c hr.1 rfl ⟨hr.2, hDb⟩ hcb)

private theorem pcRel_uniq {H : ℝ → Clustering X} {a b c d : Cl H} (hab : pcRel H a b)
    (hr : a.1 ≤ c.1) (he : c.1 = d.1) (hc : (c.1 ≤ b.1 ∧ c.2.1 ⊆ b.2.1)) (hd : (d.1 ≤ b.1 ∧ d.2.1 ⊆ b.2.1)) : c = d := by
  rcases c with ⟨r, C⟩
  rcases d with ⟨s, D⟩
  cases he
  obtain ⟨A, _, hu⟩ := hab.2.2 r ⟨hr, hc.1⟩
  have he' : C = D := Subtype.ext ((hu C.1 ⟨C.2, hc.2⟩).trans (hu D.1 ⟨D.2, hd.2⟩).symm)
  cases he'
  rfl

private theorem pcRel_sub {H : ℝ → Clustering X} (hH : Monotone H) {a b c d : Cl H}
    (had : pcRel H a d) (hab : (a.1 ≤ b.1 ∧ a.2.1 ⊆ b.2.1)) (hbc : (b.1 ≤ c.1 ∧ b.2.1 ⊆ c.2.1)) (hcd : (c.1 ≤ d.1 ∧ c.2.1 ⊆ d.2.1)) :
    pcRel H b c := by
  apply pcRel_intro hH hbc
  intro e f he hef hec hfc
  exact pcRel_uniq had (hab.1.trans he) hef (nodeLe_trans hec hcd) (nodeLe_trans hfc hcd)

private theorem pcRel_trans {H : ℝ → Clustering X} (hH : Monotone H) {a b c : Cl H}
    (hab : pcRel H a b) (hbc : pcRel H b c) : pcRel H a c := by
  apply pcRel_intro hH (nodeLe_trans ⟨hab.1, hab.2.1⟩ ⟨hbc.1, hbc.2.1⟩)
  intro d e hd hde hdc hec
  by_cases hbd : b.1 ≤ d.1
  · exact pcRel_uniq hbc hbd hde hdc hec
  · have hdb := le_of_not_ge hbd
    have heb : e.1 ≤ b.1 := hde ▸ hdb
    have aux (f : Cl H) (hfb : f.1 ≤ b.1) (hfc : (f.1 ≤ c.1 ∧ f.2.1 ⊆ c.2.1)) : (f.1 ≤ b.1 ∧ f.2.1 ⊆ b.2.1) := by
      have hf := nodeUp_le hH f b.1 hfb
      have hgc := nodeLe_of_common hH hf hfc hbc.1
      have key : ((⟨b.1, (nodeUp_exists hH f b.1 hfb).choose⟩ : Cl H)).1 = b.1 := rfl
      have e := pcRel_uniq hbc key.ge key hgc ⟨hbc.1, hbc.2.1⟩
      exact e ▸ hf
    exact pcRel_uniq hab hd hde (aux d hdb hdc) (aux e heb hec)

private theorem pcRel_of_quot_eq {H : ℝ → Clustering X} (hH : Monotone H) {a b : Cl H}
    (h : Quot.mk (pcRel H) a = Quot.mk (pcRel H) b) : pcRel H a b ∨ pcRel H b a := by
  have he := Quot.eqvGen_exact h
  clear h
  induction he with
  | rel _ _ h => exact Or.inl h
  | refl a =>
    left
    apply pcRel_intro hH (nodeLe_refl a)
    intro c d hc he hca hda
    have h' : c.1 = a.1 := hca.1.antisymm hc
    have ec := node_eq_of_upper (nodeLe_refl c) hca h'
    have ed := node_eq_of_upper (nodeLe_refl d) hda (he.symm.trans h')
    exact ec.trans ed.symm
  | symm _ _ _ ih => exact ih.symm
  | trans a b c _ _ ih ih' =>
    rcases ih with hab | hba <;> rcases ih' with hbc | hcb
    · exact Or.inl (pcRel_trans hH hab hbc)
    · rcases le_total a.1 c.1 with hac | hca
      · have h := nodeUp_le hH a c.1 hac
        have h' := nodeLe_of_common hH h ⟨hab.1, hab.2.1⟩ hcb.1
        have e : (⟨c.1, (nodeUp_exists hH a c.1 hac).choose⟩ : Cl H) = c := pcRel_uniq hab hac rfl h' ⟨hcb.1, hcb.2.1⟩
        rw [e] at h
        exact Or.inl (pcRel_sub hH hab (nodeLe_refl _) h ⟨hcb.1, hcb.2.1⟩)
      · have h := nodeUp_le hH c a.1 hca
        have h' := nodeLe_of_common hH h ⟨hcb.1, hcb.2.1⟩ hab.1
        have e : (⟨a.1, (nodeUp_exists hH c a.1 hca).choose⟩ : Cl H) = a := pcRel_uniq hcb hca rfl h' ⟨hab.1, hab.2.1⟩
        rw [e] at h
        exact Or.inr (pcRel_sub hH hcb (nodeLe_refl _) h ⟨hab.1, hab.2.1⟩)
    · rcases le_total a.1 c.1 with hac | hca
      · have h := nodeLe_of_common hH ⟨hba.1, hba.2.1⟩ ⟨hbc.1, hbc.2.1⟩ hac
        exact Or.inl (pcRel_sub hH hbc ⟨hba.1, hba.2.1⟩ h (nodeLe_refl _))
      · have h := nodeLe_of_common hH ⟨hbc.1, hbc.2.1⟩ ⟨hba.1, hba.2.1⟩ hca
        exact Or.inr (pcRel_sub hH hba ⟨hbc.1, hbc.2.1⟩ h (nodeLe_refl _))
    · exact Or.inr (pcRel_trans hH hcb hba)

private theorem pcRel_of_quot_eq_le {H : ℝ → Clustering X} (hH : Monotone H) {a b : Cl H}
    (h : Quot.mk (pcRel H) a = Quot.mk (pcRel H) b) (hab : a.1 ≤ b.1) : pcRel H a b := by
  rcases pcRel_of_quot_eq hH h with h' | h'
  · exact h'
  · have he := node_eq_of_upper (nodeLe_refl b) ⟨h'.1, h'.2.1⟩ (h'.1.antisymm hab)
    subst b
    exact h'

/-- Lemma 110. Persistent clusters with intersecting underlying sets are nested, and equal
underlying sets give equal persistent clusters. -/
theorem lemma110 (H : ℝ → Clustering X) (hH : Monotone H) (C D : PC H) :
    ((C.U ∩ D.U).Nonempty → C.U ⊆ D.U ∨ D.U ⊆ C.U) ∧ (C.U = D.U → C = D) := by
  have ordered {C D : PC H} {a b : Cl H} (ha : Quot.mk (pcRel H) a = C)
      (hb : Quot.mk (pcRel H) b = D) (hab : (a.1 ≤ b.1 ∧ a.2.1 ⊆ b.2.1)) : C.U ⊆ D.U := by
    rintro y ⟨c, hc, hy⟩
    rcases le_total c.1 a.1 with hca | hac
    · have h := pcRel_of_quot_eq_le hH (hc.trans ha.symm) hca
      exact ⟨b, hb, hab.2 (h.2.1 hy)⟩
    · have h := pcRel_of_quot_eq_le hH (ha.trans hc.symm) hac
      by_cases hcb : c.1 ≤ b.1
      · exact ⟨b, hb, (nodeLe_of_common hH ⟨h.1, h.2.1⟩ hab hcb).2 hy⟩
      · let d := (⟨b.1, (nodeUp_exists hH a b.1 hab.1).choose⟩ : Cl H)
        have had := nodeUp_le hH a b.1 hab.1
        have hdc := nodeLe_of_common hH had ⟨h.1, h.2.1⟩ (le_of_not_ge hcb)
        have he : d = b := node_eq_of_upper had hab rfl
        have hd := pcRel_sub hH h (nodeLe_refl a) had hdc
        change pcRel H a d at hd
        rw [he] at hd
        have hCD : C = D := ha.symm.trans ((Quot.sound hd).trans hb)
        simpa only [← hCD] using (show y ∈ C.U from ⟨c, hc, hy⟩)
  have eq_ordered {C D : PC H} {a b : Cl H} (ha : Quot.mk (pcRel H) a = C)
      (hb : Quot.mk (pcRel H) b = D) (hab : (a.1 ≤ b.1 ∧ a.2.1 ⊆ b.2.1)) (hu : D.U ⊆ C.U) : C = D := by
    suffices h : pcRel H a b from ha.symm.trans ((Quot.sound h).trans hb)
    apply pcRel_intro hH hab
    intro c d hr hcd hcb hdb
    let u := (⟨c.1, (nodeUp_exists hH a c.1 hr).choose⟩ : Cl H)
    have hau := nodeUp_le hH a c.1 hr
    have identify (e : Cl H) (het : e.1 = c.1) (heb : (e.1 ≤ b.1 ∧ e.2.1 ⊆ b.2.1)) : u = e := by
      obtain ⟨y, hy⟩ := (H e.1).nonempty _ e.2.2
      obtain ⟨f, hf, hyf⟩ := hu ⟨b, hb, heb.2 hy⟩
      by_cases hfe : f.1 ≤ e.1
      · have hfle := nodeLe_of_point hH hfe hyf hy
        rcases le_total f.1 a.1 with hfa | haf
        · have hfa' := pcRel_of_quot_eq_le hH (hf.trans ha.symm) hfa
          exact node_eq_of_upper (nodeLe_trans ⟨hfa'.1, hfa'.2.1⟩ hau) hfle het.symm
        · have haf' := pcRel_of_quot_eq_le hH (ha.trans hf.symm) haf
          exact node_eq_of_upper hau (nodeLe_trans ⟨haf'.1, haf'.2.1⟩ hfle) het.symm
      · have hef := nodeLe_of_point hH (le_of_not_ge hfe) hy hyf
        have haf := hr.trans (het ▸ hef.1)
        have hrel := pcRel_of_quot_eq_le hH (ha.trans hf.symm) haf
        have huf := nodeLe_of_common hH hau ⟨hrel.1, hrel.2.1⟩ (het ▸ hef.1)
        exact pcRel_uniq hrel hr het.symm huf hef
    exact (identify c rfl hcb).symm.trans (identify d hcd.symm hdb)
  have both {C D : PC H} (hn : (C.U ∩ D.U).Nonempty) :
      (C.U ⊆ D.U ∨ D.U ⊆ C.U) ∧ (C.U = D.U → C = D) := by
    obtain ⟨x, ⟨a, ha, hxa⟩, ⟨b, hb, hxb⟩⟩ := hn
    rcases le_total a.1 b.1 with hab | hba
    · have h := nodeLe_of_point hH hab hxa hxb
      exact ⟨Or.inl (ordered ha hb h), fun he => eq_ordered ha hb h he.ge⟩
    · have h := nodeLe_of_point hH hba hxb hxa
      exact ⟨Or.inr (ordered hb ha h), fun he => (eq_ordered hb ha h he.le).symm⟩
  refine ⟨fun hn => (both hn).1, fun he => ?_⟩
  have hn (E : PC H) : E.U.Nonempty := by
    induction E using Quot.inductionOn with
    | _ b =>
      obtain ⟨x, hx⟩ := (H b.1).nonempty _ b.2.2
      exact ⟨x, b, rfl, hx⟩
  exact (both (by rw [he, inter_self]; exact hn D)).2 he

/-- Lemma 111. The persistent clusters above `C` are linearly ordered. -/
theorem lemma111 (H : ℝ → Clustering X) (hH : Monotone H) (C D D' : PC H) (hD : C.U ⊆ D.U)
    (hD' : C.U ⊆ D'.U) : D.U ⊆ D'.U ∨ D'.U ⊆ D.U := by
  apply (lemma110 H hH D D').1
  induction C using Quot.inductionOn with
  | _ a =>
    obtain ⟨x, hx⟩ := (H a.1).nonempty _ a.2.2
    have hxU : x ∈ PC.U (Quot.mk (pcRel H) a) := ⟨a, rfl, hx⟩
    exact ⟨x, hD hxU, hD' hxU⟩

/-- Example 65. Every hierarchical clustering of a finite set is finite. -/
theorem example65 [Finite X] (H : ℝ → Clustering X) (hH : Monotone H) : IsFiniteHC H := by
  exact Finite.of_injective PC.U fun C D h => (lemma110 H hH C D).2 h

private theorem thread_at_node {H : ℝ → Clustering X} (hH : Monotone H)
    (hpf : IsPointwiseFinite H) (a : Cl H) :
    ∃ T : Set (Cl H), ((∀ a ∈ T, ∀ b ∈ T, a.1 ≤ b.1 → (a.1 ≤ b.1 ∧ a.2.1 ⊆ b.2.1)) ∧
      ∀ a ∈ T, ∀ r, a.1 ≤ r → ∃ b ∈ T, b.1 = r) ∧ a ∈ T ∧
      ∀ b : Cl H, (b.1 ≤ a.1 ∧ b.2.1 ⊆ a.2.1) → b.1 ∈ ((fun a : Cl H => a.1) '' T) := by
  let I := {r : ℝ // r ≤ a.1 ∧ ∃ B ∈ (H r).clusters, B ⊆ a.2.1}
  let A (r : I) := {B : Set X // B ∈ (H r.1).clusters ∧ B ⊆ a.2.1}
  let pack (r : I) (B : A r) : Cl H := ⟨r.1, ⟨B.1, B.2.1⟩⟩
  let initial (r : I) : A r := ⟨r.2.2.choose, r.2.2.choose_spec⟩
  let lift (r s : I) (hrs : r.1 ≤ s.1) (B : A r) : A s := by
    let c := (⟨s.1, (nodeUp_exists hH (pack r B) s.1 hrs).choose⟩ : Cl H)
    have hbc : ((pack r B).1 ≤ c.1 ∧ (pack r B).2.1 ⊆ c.2.1) := nodeUp_le hH _ _ hrs
    have hba : ((pack r B).1 ≤ a.1 ∧ (pack r B).2.1 ⊆ a.2.1) := ⟨r.2.1, B.2.2⟩
    exact ⟨c.2.1, c.2.2, (nodeLe_of_common hH hbc hba s.2.1).2⟩
  have lift_spec (r s : I) (hrs : r.1 ≤ s.1) (B : A r) :
      ((pack r B).1 ≤ (pack s (lift r s hrs B)).1 ∧ (pack r B).2.1 ⊆ (pack s (lift r s hrs B)).2.1) := nodeUp_le hH _ _ hrs
  have lift_eq (r s : I) (hrs : r.1 ≤ s.1) (B : A r) (C : A s)
      (h : ((pack r B).1 ≤ (pack s C).1 ∧ (pack r B).2.1 ⊆ (pack s C).2.1)) : lift r s hrs B = C := by
    have he := node_eq_of_upper (lift_spec r s hrs B) h rfl
    exact Subtype.ext (congrArg (fun k : Cl H => k.2.1) he)
  letI (r : I) : Finite (A r) := by
    letI : Finite ↥(H r.1).clusters := (hpf r.1).to_subtype
    exact Finite.of_injective (fun B : A r => (⟨B.1, B.2.1⟩ : (H r.1).clusters))
      (fun B C he => Subtype.ext (congrArg (fun z : (H r.1).clusters => z.1) he))
  letI (r : I) : TopologicalSpace (A r) := ⊥
  letI (r : I) : DiscreteTopology (A r) := discreteTopology_bot _
  let S (q : I) : Set (∀ r : I, A r) :=
    {v | ∀ r s : I, q.1 ≤ r.1 → ∀ hrs : r.1 ≤ s.1, lift r s hrs (v r) = v s}
  have closed (q : I) : IsClosed (S q) := by
    have he : S q = ⋂ (r : I) (s : I) (_ : q.1 ≤ r.1) (hrs : r.1 ≤ s.1),
        {v | lift r s hrs (v r) = v s} := by ext v; simp [S]
    rw [he]
    refine isClosed_iInter fun r => isClosed_iInter fun s => isClosed_iInter fun _ =>
      isClosed_iInter fun hrs => isClosed_eq ?_ (continuous_apply s)
    have hl : Continuous (lift r s hrs) := continuous_of_discreteTopology
    exact hl.comp (continuous_apply r)
  have nonempty (q : I) : (S q).Nonempty := by
    refine ⟨fun r => if hr : q.1 ≤ r.1 then lift q r hr (initial q) else initial r, ?_⟩
    intro r s hqr hrs
    simp only [dite_eq_left hqr, dite_eq_left (hqr.trans hrs)]
    exact lift_eq r s hrs (lift q r hqr (initial q)) (lift q s (hqr.trans hrs) (initial q))
      (nodeLe_of_common hH (lift_spec q r hqr (initial q))
        (lift_spec q s (hqr.trans hrs) (initial q)) hrs)
  have directed : Directed (· ⊇ ·) S := by
    intro q q'
    rcases le_total q.1 q'.1 with h | h
    · exact ⟨q, subset_rfl, fun _ hv r s hr hrs => hv r s (h.trans hr) hrs⟩
    · exact ⟨q', (fun _ hv r s hr hrs => hv r s (h.trans hr) hrs), subset_rfl⟩
  let aidx : I := ⟨a.1, le_rfl, a.2.1, a.2.2, subset_rfl⟩
  letI : Nonempty I := ⟨aidx⟩
  obtain ⟨v, hv⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S
    directed nonempty (fun q => (closed q).isCompact) closed
  have hv' (r s : I) (hrs : r.1 ≤ s.1) : ((pack r (v r)).1 ≤ (pack s (v s)).1 ∧ (pack r (v r)).2.1 ⊆ (pack s (v s)).2.1) := by
    have hw : lift r s hrs (v r) = v s := (mem_iInter.mp hv r) r s le_rfl hrs
    have hz := (lift_spec r s hrs (v r)).2
    rw [hw] at hz
    exact ⟨hrs, hz⟩
  let T : Set (Cl H) := (range fun r : I => pack r (v r)) ∪ {b | (a.1 ≤ b.1 ∧ a.2.1 ⊆ b.2.1)}
  have hT : ∀ b ∈ T, (b.1 ≤ a.1 ∧ b.2.1 ⊆ a.2.1) ∨ (a.1 ≤ b.1 ∧ a.2.1 ⊆ b.2.1) := by
    rintro b (⟨r, rfl⟩ | hb)
    · exact Or.inl ⟨r.2.1, (v r).2.2⟩
    · exact Or.inr hb
  refine ⟨T, ⟨?_, ?_⟩, Or.inr (nodeLe_refl a), ?_⟩
  · intro b hb c hc hbc
    rcases hb with (⟨r, rfl⟩ | hb)
    · rcases hc with (⟨s, rfl⟩ | hc)
      · exact hv' r s hbc
      · exact nodeLe_trans ⟨r.2.1, (v r).2.2⟩ hc
    · rcases hT c hc with hca | hac
      · have he : c = a := node_eq_of_upper (nodeLe_refl c) hca (hca.1.antisymm (hb.1.trans hbc))
        have hba := hbc.trans hca.1
        have he' : b = a := node_eq_of_upper hb (nodeLe_refl a) (hba.antisymm hb.1)
        rw [he, he']
        exact nodeLe_refl a
      · exact nodeLe_of_common hH hb hac hbc
  · intro b hb r hbr
    by_cases hr : a.1 ≤ r
    · exact ⟨(⟨r, (nodeUp_exists hH a r hr).choose⟩ : Cl H), Or.inr (nodeUp_le hH a r hr), rfl⟩
    · rcases hT b hb with hba | hab
      · let c := (⟨r, (nodeUp_exists hH b r hbr).choose⟩ : Cl H)
        have hca := nodeLe_of_common hH (nodeUp_le hH b r hbr) hba (le_of_not_ge hr)
        let i : I := ⟨r, hca.1, c.2.1, c.2.2, hca.2⟩
        exact ⟨pack i (v i), Or.inl ⟨i, rfl⟩, rfl⟩
      · exact (hr (hab.1.trans hbr)).elim
  · intro b hba
    let i : I := ⟨b.1, hba.1, b.2.1, b.2.2, hba.2⟩
    exact ⟨pack i (v i), Or.inl ⟨i, rfl⟩, rfl⟩

/-- Theorem 67, existence. A pointwise finite hierarchical clustering has a barcode. -/
theorem theorem67_exists (H : ℝ → Clustering X) (hH : Monotone H) (hpf : IsPointwiseFinite H) :
    ∃ (J : Type) (b : J → Set ℝ), IsBarcode H J b := by
  let Best (a : Cl H) : Set (Set (Cl H)) := {T | ((∀ a ∈ T, ∀ b ∈ T, a.1 ≤ b.1 → (a.1 ≤ b.1 ∧ a.2.1 ⊆ b.2.1)) ∧
      ∀ a ∈ T, ∀ r, a.1 ≤ r → ∃ b ∈ T, b.1 = r) ∧ a ∈ T ∧
    ∀ b : Cl H, (b.1 ≤ a.1 ∧ b.2.1 ⊆ a.2.1) → b.1 ∈ ((fun a : Cl H => a.1) '' T)}
  let R := fun _ _ : Set (Cl H) => False
  letI : WellFounded R := ⟨fun a => Acc.intro a fun _ h => False.elim h⟩
  let O : LinearOrder (Set (Cl H)) := WellFounded.wellOrderExtension R
  have hwf : WellFounded O.lt := WellFounded.wellOrderExtension.wellFounded_lt R
  have exists_win (a : Cl H) : ∃ T ∈ Best a, ∀ S ∈ Best a, O.le T S := by
    obtain ⟨T, hT, hmin⟩ := hwf.has_min (Best a) (thread_at_node hH hpf a)
    exact ⟨T, hT, fun S hS => @le_of_not_gt _ O _ _ (hmin S hS)⟩
  choose win hwin hmin using exists_win
  have agree {a b : Cl H} (hab : (a.1 ≤ b.1 ∧ a.2.1 ⊆ b.2.1)) (ha : a ∈ win b) : win a = win b := by
    have hb := hwin b
    have ha' := hwin a
    have hB : win b ∈ Best a := ⟨hb.1, ha, fun c hca => hb.2.2 c (nodeLe_trans hca hab)⟩
    have hA : win a ∈ Best b := by
      refine ⟨ha'.1, ?_, ?_⟩
      · obtain ⟨c, hc, hcb⟩ := ha'.1.2 a ha'.2.1 b.1 hab.1
        have he := node_eq_of_upper (ha'.1.1 a ha'.2.1 c hc (hcb.symm ▸ hab.1)) hab hcb
        exact he ▸ hc
      · intro c hcb
        by_cases hca : c.1 ≤ a.1
        · obtain ⟨d, hd, hdc⟩ := hb.2.2 c hcb
          change d.1 = c.1 at hdc
          have hda := hb.1.1 d hd a ha (hdc.symm ▸ hca)
          simpa only [hdc] using ha'.2.2 d hda
        · exact ha'.1.2 a ha'.2.1 c.1 (le_of_not_ge hca)
    exact @le_antisymm _ O.toPartialOrder _ _ (hmin a _ hB) (hmin b _ hA)
  let J := range win
  let b (j : J) : Set ℝ := (fun a => a.1) '' {a : Cl H | win a = j.1}
  refine ⟨J, b, ⟨?_, ?_⟩⟩
  · rintro ⟨T, a, rfl⟩
    refine ⟨⟨a.1, a, rfl, rfl⟩, ⟨?_⟩⟩
    rintro r ⟨c, hc, rfl⟩ s ⟨d, hd, rfl⟩ t ⟨hct, htd⟩
    change win c = win a at hc
    change win d = win a at hd
    have hcm : c ∈ win d := by rw [hd, ← hc]; exact (hwin c).2.1
    have hdm : d ∈ win d := (hwin d).2.1
    obtain ⟨e, he, het⟩ := (hwin d).1.2 c hcm t hct
    have hed := (hwin d).1.1 e he d hdm (het.symm ▸ htd)
    exact ⟨e, (agree hed he).trans hd, het⟩
  · intro r s hrs
    unfold rk
    let F : {C : Set X // C ∈ (H s).clusters ∧ ∃ D ∈ (H r).clusters, D ⊆ C} →
        {j : J // r ∈ b j ∧ s ∈ b j} := fun C => by
      let d : Cl H := ⟨s, ⟨C.1, C.2.1⟩⟩
      refine ⟨⟨win d, d, rfl⟩, ?_, ⟨d, rfl, rfl⟩⟩
      obtain ⟨D, hD, hDC⟩ := C.2.2
      let c : Cl H := ⟨r, D, hD⟩
      obtain ⟨e, he, her⟩ := (hwin d).2.2 c ⟨hrs, hDC⟩
      change e.1 = r at her
      exact ⟨e, agree ((hwin d).1.1 e he d (hwin d).2.1 (her.symm ▸ hrs)) he, her⟩
    apply Set.encard_congr (Equiv.ofBijective F ⟨?_, ?_⟩)
    · intro C C' hCC
      let d : Cl H := ⟨s, ⟨C.1, C.2.1⟩⟩
      let d' : Cl H := ⟨s, ⟨C'.1, C'.2.1⟩⟩
      have hm : win d = win d' := congrArg (fun j => j.1.1) hCC
      have hd' : d' ∈ win d := hm.symm ▸ (hwin d').2.1
      have he := node_eq_of_upper (nodeLe_refl d)
        ((hwin d).1.1 d (hwin d).2.1 d' hd' le_rfl) rfl
      exact Subtype.ext (congrArg (fun k : Cl H => k.2.1) he)
    · rintro ⟨⟨T, hT⟩, ⟨c, hc, hcr⟩, ⟨d, hd, hds⟩⟩
      change win c = T at hc
      change win d = T at hd
      subst r
      subst s
      have hcd := (hwin d).1.1 c (hd.symm ▸ (hc ▸ (hwin c).2.1)) d (hwin d).2.1 hrs
      refine ⟨⟨d.2.1, d.2.2, c.2.1, c.2.2, hcd.2⟩, ?_⟩
      exact Subtype.ext (Subtype.ext (by rcases d with ⟨s, D⟩; exact hd))

private theorem barcode_finite_at {H : ℝ → Clustering X} (hpf : IsPointwiseFinite H)
    {J : Type} {b : J → Set ℝ} (hb : IsBarcode H J b) (r : ℝ) : {j | r ∈ b j}.Finite := by
  have h : {j | r ∈ b j}.encard = rk H r r := by simpa using (hb.2 r r le_rfl).symm
  rw [← encard_lt_top_iff, h]
  exact ((hpf r).subset (show {C | C ∈ (H r).clusters ∧ ∃ D ∈ (H r).clusters, D ⊆ C}
    ⊆ (H r).clusters from fun _ h => h.1)).encard_lt_top

private theorem barcodeTests_card {H : ℝ → Clustering X} (hpf : IsPointwiseFinite H)
    {J J' : Type} {b : J → Set ℝ} {b' : J' → Set ℝ}
    (hb : IsBarcode H J b) (hb' : IsBarcode H J' b') (P N : Finset ℝ) (hP : P.Nonempty) :
    ({j | (∀ t ∈ P, t ∈ b j) ∧ (∀ t ∈ N, t ∉ b j)}).encard = ({j | (∀ t ∈ P, t ∈ b' j) ∧ (∀ t ∈ N, t ∉ b' j)}).encard := by
  induction N using Finset.induction_on generalizing P with
  | empty =>
    have reduce {L : Type} {f : L → Set ℝ} (hf : IsBarcode H L f) :
        {j | (∀ t ∈ P, t ∈ f j) ∧ (∀ t ∈ (∅ : Finset ℝ), t ∉ f j)} = {j | P.min' hP ∈ f j ∧ P.max' hP ∈ f j} := by
      ext j
      constructor
      · intro hj
        exact ⟨hj.1 _ (Finset.min'_mem _ _), hj.1 _ (Finset.max'_mem _ _)⟩
      · intro hj
        refine ⟨fun x hx => (hf.1 j).2.out hj.1 hj.2
          ⟨Finset.min'_le _ _ hx, Finset.le_max' _ _ hx⟩, by simp⟩
    rw [reduce hb, reduce hb']
    have h := Finset.min'_le P (P.max' hP) (Finset.max'_mem _ _)
    rw [← hb.2 _ _ h, ← hb'.2 _ _ h]
  | insert x N hx ih =>
    have diff {L : Type} {f : L → Set ℝ} (hf : IsBarcode H L f) :
        ({j | (∀ t ∈ P, t ∈ f j) ∧ (∀ t ∈ (insert x N), t ∉ f j)}).encard =
          ({j | (∀ t ∈ P, t ∈ f j) ∧ (∀ t ∈ N, t ∉ f j)}).encard - ({j | (∀ t ∈ (insert x P), t ∈ f j) ∧ (∀ t ∈ N, t ∉ f j)}).encard := by
      have hsub : {j | (∀ t ∈ (insert x P), t ∈ f j) ∧ (∀ t ∈ N, t ∉ f j)} ⊆ {j | (∀ t ∈ P, t ∈ f j) ∧ (∀ t ∈ N, t ∉ f j)} := by
        intro j hj
        exact ⟨fun y hy => hj.1 y (Finset.mem_insert_of_mem hy), hj.2⟩
      have hfin : ({j | (∀ t ∈ (insert x P), t ∈ f j) ∧ (∀ t ∈ N, t ∉ f j)}).Finite :=
        (barcode_finite_at hpf hf x).subset (fun j hj => hj.1 x (Finset.mem_insert_self _ _))
      rw [← Set.encard_sdiff hsub hfin]
      congr 1
      ext j
      simp
      tauto
    rw [diff hb, diff hb', ih P hP, ih (insert x P) (Finset.insert_nonempty _ _)]

private theorem barcode_fibers_equiv {H : ℝ → Clustering X} (hpf : IsPointwiseFinite H)
    {J J' : Type} {b : J → Set ℝ} {b' : J' → Set ℝ}
    (hb : IsBarcode H J b) (hb' : IsBarcode H J' b') (I : Set ℝ) :
    Nonempty ({j // b j = I} ≃ {j // b' j = I}) := by
  by_cases hn : I.Nonempty
  · obtain ⟨r, hr⟩ := hn
    let A := b '' {j | r ∈ b j} ∪ b' '' {j | r ∈ b' j}
    have hA : A.Finite := ((barcode_finite_at hpf hb r).image b).union
      ((barcode_finite_at hpf hb' r).image b')
    have chooseTest (L : Set ℝ) : ∃ x, L ≠ I → ¬ (x ∈ L ↔ x ∈ I) := by
      by_cases he : L = I
      · exact ⟨r, fun h => (h he).elim⟩
      · have hw : ∃ x, ¬ (x ∈ L ↔ x ∈ I) := by
          by_contra! h
          exact he (Set.ext h)
        obtain ⟨x, hx⟩ := hw
        exact ⟨x, fun _ => hx⟩
    choose test htest using chooseTest
    let s := insert r (hA.toFinset.image test)
    let P := s.filter (· ∈ I)
    let N := s.filter (· ∉ I)
    have hPr : r ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hr⟩
    have fiber {L : Type} (f : L → Set ℝ) (hLf : ∀ j, r ∈ f j → f j ∈ A) :
        {j | f j = I} = {j | (∀ t ∈ P, t ∈ f j) ∧ (∀ t ∈ N, t ∉ f j)} := by
      ext j
      constructor
      · intro hj
        change f j = I at hj
        exact ⟨fun x hx => hj ▸ (Finset.mem_filter.mp hx).2,
          fun x hx => hj ▸ (Finset.mem_filter.mp hx).2⟩
      · intro hj
        change f j = I
        by_contra hne
        have hmem : f j ∈ A := hLf j (hj.1 r hPr)
        have htestmem : test (f j) ∈ s := Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨f j, hA.mem_toFinset.mpr hmem, rfl⟩)
        apply htest (f j) hne
        by_cases ht : test (f j) ∈ I
        · exact iff_of_true (hj.1 _ (Finset.mem_filter.mpr ⟨htestmem, ht⟩)) ht
        · exact iff_of_false (hj.2 _ (Finset.mem_filter.mpr ⟨htestmem, ht⟩)) ht
    have h₁ := fiber b (fun j hj => Or.inl ⟨j, hj, rfl⟩)
    have h₂ := fiber b' (fun j hj => Or.inr ⟨j, hj, rfl⟩)
    have he : {j | b j = I}.encard = {j | b' j = I}.encard := by
      rw [h₁, h₂, barcodeTests_card hpf hb hb' P N ⟨r, hPr⟩]
    have hf : {j | b j = I}.Finite := (barcode_finite_at hpf hb r).subset
      (fun j hj => show r ∈ b j from (show b j = I from hj) ▸ hr)
    have hf' : {j | b' j = I}.Finite := (barcode_finite_at hpf hb' r).subset
      (fun j hj => show r ∈ b' j from (show b' j = I from hj) ▸ hr)
    letI : Fintype {j // b j = I} := hf.fintype
    letI : Fintype {j // b' j = I} := hf'.fintype
    change ENat.card {j // b j = I} = ENat.card {j // b' j = I} at he
    exact ⟨Fintype.equivOfCardEq (by simpa only [ENat.card_eq_coe_fintype_card,
      Nat.cast_inj] using he)⟩
  · haveI : IsEmpty {j // b j = I} := ⟨fun j => hn (j.2 ▸ (hb.1 j.1).1)⟩
    haveI : IsEmpty {j // b' j = I} := ⟨fun j => hn (j.2 ▸ (hb'.1 j.1).1)⟩
    exact ⟨Equiv.equivOfIsEmpty _ _⟩

private theorem barcode_equiv_aux {H : ℝ → Clustering X} (hpf : IsPointwiseFinite H)
    {J J' : Type} {b : J → Set ℝ} {b' : J' → Set ℝ} (hb : IsBarcode H J b)
    (hb' : IsBarcode H J' b') : ∃ e : J ≃ J', ∀ j, b' (e j) = b j := by
  let f (I : Set ℝ) := (barcode_fibers_equiv hpf hb hb' I).some
  let e := (Equiv.sigmaFiberEquiv b).symm.trans ((Equiv.sigmaCongrRight f).trans
    (Equiv.sigmaFiberEquiv b'))
  exact ⟨e, fun j => (f (b j) ⟨j, rfl⟩).2⟩

/-- Theorem 67, uniqueness. Two barcodes of `H` agree as multisets. -/
theorem theorem67_unique (H : ℝ → Clustering X) (hH : Monotone H) (hpf : IsPointwiseFinite H)
    {J J' : Type} (b : J → Set ℝ) (b' : J' → Set ℝ) (hb : IsBarcode H J b)
    (hb' : IsBarcode H J' b') : ∃ e : J ≃ J', ∀ j, b' (e j) = b j := by
  exact barcode_equiv_aux hpf hb hb'

set_option maxHeartbeats 4000000 in
/-- Proposition 69. An `ε`-interleaving with respect to a correspondence gives an `ε`-matching
of barcodes. -/
theorem proposition69 (H : ℝ → Clustering X) (E : ℝ → Clustering Y) (hH : Monotone H)
    (hE : Monotone E) (hHf : IsPointwiseFinite H) (hEf : IsPointwiseFinite E)
    (R : Set (X × Y)) (hR : IsCorr R) (ε : ℝ) (hε : 0 ≤ ε) (hI : InterleavedWrt H E R ε)
    {J J' : Type} (b : J → Set ℝ) (b' : J' → Set ℝ) (hb : IsBarcode H J b)
    (hb' : IsBarcode E J' b') : IsMatching b b' ε := by
  have p69_lo_le {I : Set ℝ} {r : ℝ} (hr : r ∈ I) : lo I ≤ (r : EReal) :=
    sInf_le ⟨r, hr, rfl⟩

  have p69_le_hi {I : Set ℝ} {r : ℝ} (hr : r ∈ I) : (r : EReal) ≤ hi I :=
    le_sSup ⟨r, hr, rfl⟩

  have p69_mem {I : Set ℝ} (hI : I.OrdConnected) {r : ℝ}
      (hl : lo I < (r : EReal)) (hh : (r : EReal) < hi I) : r ∈ I := by
    obtain ⟨_, ⟨s, hs, rfl⟩, hsr⟩ := sInf_lt_iff.mp hl
    obtain ⟨_, ⟨t, ht, rfl⟩, hrt⟩ := lt_sSup_iff.mp hh
    exact hI.out hs ht ⟨(EReal.coe_lt_coe_iff.mp hsr).le, (EReal.coe_lt_coe_iff.mp hrt).le⟩

  have p69_cut {L : Type} {S : Set L} (hf : S.Finite) (f : L → EReal)
      {a b : EReal} (hab : a < b) : ∃ t : ℝ, a < (t : EReal) ∧ (t : EReal) < b ∧
        ∀ j ∈ S, a < f j → (t : EReal) < f j := by
    induction S, hf using Set.Finite.induction_on generalizing b with
    | empty =>
      obtain ⟨t, ha, hb⟩ := EReal.exists_between_coe_real hab
      exact ⟨t, ha, hb, by simp⟩
    | @insert j S hj hf ih =>
      by_cases h : a < f j
      · obtain ⟨t, ha, ht, hs⟩ := ih (lt_min hab h)
        exact ⟨t, ha, (lt_min_iff.mp ht).1, fun k hk hk' =>
          (Set.mem_insert_iff.mp hk).elim (fun e => e ▸ (lt_min_iff.mp ht).2)
            (fun hmem => hs k hmem hk')⟩
      · obtain ⟨t, ha, ht, hs⟩ := ih hab
        exact ⟨t, ha, ht, fun k hk hk' =>
          (Set.mem_insert_iff.mp hk).elim (fun e => (h (e ▸ hk')).elim)
            (fun hmem => hs k hmem hk')⟩

  let p69_rect {L : Type} (b : L → Set ℝ) (s : Option ℝ) (u v : ℝ) : Set L :=
    {j | u ∈ b j ∧ v ∈ b j ∧ ∀ t ∈ s, t ∉ b j}

  let p69_tail {L : Type} (b : L → Set ℝ) (α : EReal) (t : ℝ) : Set L :=
    {j | lo (b j) = α ∧ (t : EReal) < hi (b j)}

  have p69_extract {L M : Type} (b : L → Set ℝ) (d : M → Set ℝ)
      (hb : ∀ j, (b j).OrdConnected) (hd : ∀ j, (d j).OrdConnected)
      (hf : ∀ r : ℝ, {j | r ∈ b j}.Finite) (hg : ∀ r : ℝ, {j | r ∈ d j}.Finite)
      {c c' : ℝ} (hc : 0 ≤ c) (hc' : 0 ≤ c')
      (h : ∀ (s : Option ℝ) (u v : ℝ), (∀ t ∈ s, t ≤ u) → u ≤ v →
        (p69_rect b s u (v + c)).encard ≤ (p69_rect d s u (v + c')).encard)
      {α : EReal} {t : ℝ} (ht : α < (t : EReal)) :
      (p69_tail b α (t + c)).encard ≤ (p69_tail d α (t + c')).encard := by
    obtain ⟨r, har, hrt⟩ := EReal.exists_between_coe_real ht
    let S : Set (L ⊕ M) := Sum.inl '' {j | r ∈ b j} ∪ Sum.inr '' {j | r ∈ d j}
    have hS : S.Finite := ((hf r).image _).union ((hg r).image _)
    let B : L ⊕ M → Set ℝ := Sum.elim b d
    let C : L ⊕ M → ℝ := Sum.elim (fun _ => c) (fun _ => c')
    obtain ⟨u, hau, hur, hu⟩ := p69_cut hS (fun j => lo (B j)) har
    obtain ⟨v, htv, _, hv⟩ := p69_cut hS (fun j => hi (B j) - (C j : EReal)) (EReal.coe_lt_top t)
    have hrual : u < r := EReal.coe_lt_coe_iff.mp hur
    have hrtal : r < t := EReal.coe_lt_coe_iff.mp hrt
    have htval : t < v := EReal.coe_lt_coe_iff.mp htv
    have hs : ∃ s : Option ℝ, (∀ w ∈ s, (w : EReal) < α) ∧
        ∀ j ∈ S, lo (B j) < α → ∃ w ∈ s, lo (B j) < (w : EReal) := by
      by_cases ha : α = ⊥
      · exact ⟨none, by simp, fun j hj hk => (not_lt_bot (ha ▸ hk)).elim⟩
      · obtain ⟨w, hw, _, hcut⟩ := p69_cut hS (fun j => -lo (B j))
            (lt_top_iff_ne_top.mpr (mt EReal.neg_eq_top_iff.mp ha))
        refine ⟨some (-w), ?_, fun j hj hk => ⟨-w, by simp, ?_⟩⟩
        · simp only [Option.mem_some_iff]
          rintro _ rfl
          simpa using (EReal.neg_lt_comm.mp hw)
        · have he := hcut j hj (EReal.neg_lt_neg_iff.mpr hk)
          simpa using (EReal.lt_neg_comm.mp he)
    obtain ⟨s, hs, hs'⟩ := hs
    have key (j : L ⊕ M) (hj' : (B j).OrdConnected) (hcj : 0 ≤ C j)
        (hm : r ∈ B j → j ∈ S) :
        (u ∈ B j ∧ v + C j ∈ B j ∧ ∀ w ∈ s, w ∉ B j) ↔
          lo (B j) = α ∧ ((t + C j : ℝ) : EReal) < hi (B j) := by
      constructor
      · rintro ⟨huj, hvj, hsj⟩
        have hj := hm (hj'.out huj hvj ⟨hrual.le, by linarith⟩)
        have he : ((t + C j : ℝ) : EReal) < hi (B j) :=
          (EReal.coe_lt_coe_iff.mpr (by linarith : t + C j < v + C j)).trans_le (p69_le_hi hvj)
        refine ⟨le_antisymm (le_of_not_gt fun hgt => (hu j hj hgt).not_ge (p69_lo_le huj)) ?_, he⟩
        by_contra! ha
        obtain ⟨w, hw, hjw⟩ := hs' j hj ha
        exact hsj w hw (p69_mem hj' hjw ((hs w hw).trans (ht.trans_le
          ((EReal.coe_le_coe_iff.mpr (by linarith : t ≤ t + C j)).trans he.le))))
      · rintro ⟨he, hh⟩
        have hj := hm (p69_mem hj' (he ▸ har) (hrt.trans_le
          ((EReal.coe_le_coe_iff.mpr (by linarith : t ≤ t + C j)).trans hh.le)))
        have hvj : ((v + C j : ℝ) : EReal) < hi (B j) := by
          rw [EReal.coe_add] at hh ⊢
          have heq := EReal.lt_sub_iff_add_lt (a := hi (B j)) (b := (C j : EReal))
            (c := (t : EReal)) (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))
          have heq' := EReal.lt_sub_iff_add_lt (a := hi (B j)) (b := (C j : EReal))
            (c := (v : EReal)) (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))
          exact heq'.mp (hv j hj (heq.mpr hh))
        refine ⟨p69_mem hj' (he ▸ hau) (hur.trans (hrt.trans_le
          ((EReal.coe_le_coe_iff.mpr (by linarith : t ≤ t + C j)).trans hh.le))),
          p69_mem hj' ?_ hvj, fun w hw hw' => ((hs w hw).trans_le (he ▸ p69_lo_le hw')).false⟩
        rw [he]
        exact ht.trans_le (EReal.coe_le_coe_iff.mpr (by linarith : t ≤ v + C j))
    have hb' : p69_rect b s u (v + c) = p69_tail b α (t + c) := by
      ext j
      exact key (.inl j) (hb j) hc (fun hj => Or.inl ⟨j, hj, rfl⟩)
    have hd' : p69_rect d s u (v + c') = p69_tail d α (t + c') := by
      ext j
      exact key (.inr j) (hd j) hc' (fun hj => Or.inr ⟨j, hj, rfl⟩)
    rw [← hb', ← hd']
    exact h s u v (fun w hw => (EReal.coe_lt_coe_iff.mp ((hs w hw).trans hau)).le) (by linarith)

  let p69_img {W : Type} (A B : Clustering W) : Clustering W :=
    B.sub (fun D => ∃ C ∈ A.clusters, C ⊆ D)

  let p69_up {W : Type} (B : Clustering W) (C : Set W) : Set W :=
    if h : ∃ D ∈ B.clusters, C ⊆ D then h.choose else ∅

  have p69_up_spec {W : Type} {A B : Clustering W} (h : A ≤ B)
      {C : Set W} (hC : C ∈ A.clusters) : p69_up B C ∈ B.clusters ∧ C ⊆ p69_up B C := by
    simpa only [p69_up, dif_pos (h C hC)] using (h C hC).choose_spec

  have p69_img_le {W : Type} (A B : Clustering W) : p69_img A B ≤ B :=
    fun D hD => ⟨D, hD.1, subset_rfl⟩

  have p69_le_img {W : Type} {A B : Clustering W} (h : A ≤ B) : A ≤ p69_img A B := by
    intro C hC
    obtain ⟨D, hD, hCD⟩ := h C hC
    exact ⟨D, ⟨hD, ⟨C, hC, hCD⟩⟩, hCD⟩

  have p69_img_start {W : Type} {A A' B : Clustering W} (h : A ≤ A') (h' : A' ≤ B) :
      (p69_img A B).clusters ⊆ (p69_img A' B).clusters := fun D hD => by
    obtain ⟨C, hC, hCD⟩ := hD.2
    obtain ⟨C', hC', hCC'⟩ := h C hC
    obtain ⟨D', hD', hC'D'⟩ := h' C' hC'
    have he := cluster_eq_of_subsets hD' hD.1 (A.nonempty _ hC) (hCC'.trans hC'D') hCD
    exact ⟨hD.1, C', hC', he ▸ hC'D'⟩

  have p69_img_target {W : Type} {A B C : Clustering W} (hab : A ≤ B)
      (hbc : B.clusters ⊆ C.clusters) : (p69_img A B).clusters = (p69_img A C).clusters := by
    ext D
    constructor
    · intro h
      exact ⟨hbc h.1, h.2⟩
    · rintro ⟨hD, A', hA', hAD⟩
      obtain ⟨B', hB', hAB⟩ := hab A' hA'
      have he := cluster_eq_of_subsets (hbc hB') hD (A.nonempty _ hA') hAB hAD
      exact ⟨he ▸ hB', A', hA', hAD⟩

  have p69_img_comp {W : Type} {A B C : Clustering W} (hab : A ≤ B) (hbc : B ≤ C) :
      (p69_img (p69_img A B) C).clusters = (p69_img A C).clusters := by
    ext D
    constructor
    · rintro ⟨hD, B', ⟨_, A', hA', hAB⟩, hBD⟩
      exact ⟨hD, A', hA', hAB.trans hBD⟩
    · rintro ⟨hD, A', hA', hAD⟩
      obtain ⟨B', hB', hAB⟩ := hab A' hA'
      obtain ⟨D', hD', hBD⟩ := hbc B' hB'
      have he := cluster_eq_of_subsets hD' hD (A.nonempty _ hA') (hAB.trans hBD) hAD
      exact ⟨hD, B', ⟨hB', A', hA', hAB⟩, he ▸ hBD⟩

  have p69_img_forward {W : Type} {A B C : Clustering W} (hab : A ≤ B) (hbc : B ≤ C) :
      p69_up C '' (p69_img A B).clusters = (p69_img A C).clusters := by
    rw [← p69_img_comp hab hbc]
    ext D
    constructor
    · rintro ⟨B', hB', rfl⟩
      obtain ⟨hD, hBD⟩ := p69_up_spec hbc hB'.1
      exact ⟨hD, B', hB', hBD⟩
    · rintro ⟨hD, B', hB', hBD⟩
      obtain ⟨hD', hBD'⟩ := p69_up_spec hbc hB'.1
      exact ⟨B', hB', cluster_eq_of_subsets hD' hD (B.nonempty _ hB'.1) hBD' hBD⟩

  have p69_image_diff {W Z : Type} (f : W → Z) (s t : Set W) :
      (f '' t \ f '' s).encard ≤ (t \ s).encard := by
    have hs : f '' t \ f '' s ⊆ f '' (t \ s) := by
      rintro _ ⟨⟨x, hx, rfl⟩, hn⟩
      exact ⟨x, ⟨hx, fun hs => hn ⟨x, hs, rfl⟩⟩, rfl⟩
    exact (Set.encard_mono hs).trans (Set.encard_image_le _ _)

  have p69_drop_mono {W Z : Type} (f : W → Z) {s t : Set W} (hst : s ⊆ t)
      (ht : t.Finite) : s.encard - (f '' s).encard ≤ t.encard - (f '' t).encard := by
    have hs := ht.subset hst
    have him := Set.image_mono (f := f) hst
    have h := p69_image_diff f s t
    rw [Set.encard_sdiff hst hs, Set.encard_sdiff him (hs.image f)] at h
    rw [← hs.cast_ncard_eq, ← ht.cast_ncard_eq, ← (hs.image f).cast_ncard_eq,
      ← (ht.image f).cast_ncard_eq, ← ENat.coe_sub, ← ENat.coe_sub, ENat.coe_le_coe] at h ⊢
    have ha : s.ncard ≤ t.ncard := Set.ncard_le_ncard hst ht
    have hb : (f '' s).ncard ≤ s.ncard := Set.ncard_image_le hs
    have hc : (f '' t).ncard ≤ t.ncard := Set.ncard_image_le ht
    omega

  have p69_rect_card {W L : Type} {H : ℝ → Clustering W} {b : L → Set ℝ}
      (hm : Monotone H) (hf : IsPointwiseFinite H) (hb : IsBarcode H L b)
      (s : Option ℝ) {u v : ℝ} (hs : ∀ t ∈ s, t ≤ u) (hu : u ≤ v) :
      (p69_rect b s u v).encard = rk H u v - (s.map (fun t => rk H t v)).getD 0 := by
    cases s with
    | none => simpa [p69_rect] using (hb.2 u v hu).symm
    | some t =>
      have htu := hs t (by simp)
      rw [show p69_rect b (some t) u v = {j | u ∈ b j ∧ v ∈ b j} \ {j | t ∈ b j ∧ v ∈ b j} by
        ext j
        simp [p69_rect]
        tauto]
      have hsub : {j | t ∈ b j ∧ v ∈ b j} ⊆ {j | u ∈ b j ∧ v ∈ b j} :=
        fun j hj => ⟨(hb.1 j).2.out hj.1 hj.2 ⟨htu, hu⟩, hj.2⟩
      have hfin : {j | t ∈ b j ∧ v ∈ b j}.Finite :=
        (barcode_finite_at hf hb t).subset (fun j hj => hj.1)
      rw [Set.encard_sdiff hsub hfin, ← hb.2 u v hu,
        ← hb.2 t v (htu.trans hu)]
      rfl

  have p69_rect_rev_card {W L : Type} {H : ℝ → Clustering W} {b : L → Set ℝ}
      (hf : IsPointwiseFinite H) (hb : IsBarcode H L b)
      (s : Option ℝ) {u v : ℝ} (hs : ∀ t ∈ s, t ≤ u) (hu : u ≤ v) :
      (p69_rect (fun j => Neg.neg ⁻¹' b j) s u v).encard =
        rk H (-v) (-u) - (s.map (fun t => rk H (-v) (-t))).getD 0 := by
    cases s with
    | none => simpa [p69_rect, and_comm] using (hb.2 (-v) (-u) (neg_le_neg hu)).symm
    | some t =>
      have htu := hs t (by simp)
      rw [show p69_rect (fun j => Neg.neg ⁻¹' b j) (some t) u v =
          {j | -v ∈ b j ∧ -u ∈ b j} \ {j | -v ∈ b j ∧ -t ∈ b j} by
        ext j
        simp [p69_rect]
        tauto]
      have hsub : {j | -v ∈ b j ∧ -t ∈ b j} ⊆ {j | -v ∈ b j ∧ -u ∈ b j} :=
        fun j hj => ⟨hj.1, (hb.1 j).2.out hj.1 hj.2 ⟨neg_le_neg hu, neg_le_neg htu⟩⟩
      have hfin : {j | -v ∈ b j ∧ -t ∈ b j}.Finite :=
        (barcode_finite_at hf hb (-v)).subset (fun j hj => hj.1)
      rw [Set.encard_sdiff hsub hfin, ← hb.2 _ _ (neg_le_neg hu), ← hb.2 _ _ (neg_le_neg (htu.trans hu))]
      rfl

  have p69_epi_rect {W L M : Type} {H K : ℝ → Clustering W} {b : L → Set ℝ}
      {d : M → Set ℝ} (hH : Monotone H) (hK : Monotone K) (hHf : IsPointwiseFinite H)
      (hKf : IsPointwiseFinite K) (hb : IsBarcode H L b) (hd : IsBarcode K M d)
      {s : Option ℝ} {u v w : ℝ} (hs : ∀ t ∈ s, t ≤ u) (huv : u ≤ v) (huw : u ≤ w)
      (h : ∀ t ≤ u, p69_up (K w) '' (p69_img (H t) (H v)).clusters =
        (p69_img (K t) (K w)).clusters) :
      (p69_rect d s u w).encard ≤ (p69_rect b s u v).encard := by
    rw [p69_rect_card hK hKf hd s hs huw, p69_rect_card hH hHf hb s hs huv]
    cases s with
    | none =>
      simp only [Option.map_none, Option.getD_none, tsub_zero]
      change (p69_img (K u) (K w)).clusters.encard ≤ (p69_img (H u) (H v)).clusters.encard
      rw [← h u le_rfl]
      exact Set.encard_image_le _ _
    | some t =>
      have htu := hs t (by simp)
      let P := (p69_img (H t) (H v)).clusters
      let Q := (p69_img (H u) (H v)).clusters
      change (p69_img (K u) (K w)).clusters.encard - (p69_img (K t) (K w)).clusters.encard ≤
        Q.encard - P.encard
      have hsub : P ⊆ Q := p69_img_start (hH htu) (hH huv)
      have hsub' : (p69_img (K t) (K w)).clusters ⊆ (p69_img (K u) (K w)).clusters :=
        p69_img_start (hK htu) (hK huw)
      rw [← Set.encard_sdiff hsub ((hHf v).subset (fun _ hj => hj.1)),
        ← Set.encard_sdiff hsub' ((hKf w).subset (fun _ hj => hj.1)), ← h u le_rfl, ← h t htu]
      exact p69_image_diff _ _ _

  have p69_mono_rect {W L M : Type} {H K T : ℝ → Clustering W}
      {b : L → Set ℝ} {d : M → Set ℝ} (hT : Monotone T) (hHf : IsPointwiseFinite H)
      (hKf : IsPointwiseFinite K) (hTf : IsPointwiseFinite T)
      (hb : IsBarcode H L b) (hd : IsBarcode K M d)
      {s : Option ℝ} {u v w : ℝ} (hs : ∀ t ∈ s, t ≤ u) (huv : u ≤ v) (huw : u ≤ w)
      (hH : H (-v) ≤ T (-u)) (hK : K (-w) ≤ T (-u))
      (hsub : (p69_img (H (-v)) (T (-u))).clusters ⊆ (p69_img (K (-w)) (T (-u))).clusters)
      (h₁ : ∀ t ≤ u, (p69_img (H (-v)) (H (-t))).clusters = (p69_img (H (-v)) (T (-t))).clusters)
      (h₂ : ∀ t ≤ u, (p69_img (K (-w)) (K (-t))).clusters = (p69_img (K (-w)) (T (-t))).clusters) :
      (p69_rect (fun j => Neg.neg ⁻¹' b j) s u v).encard ≤
        (p69_rect (fun j => Neg.neg ⁻¹' d j) s u w).encard := by
    rw [p69_rect_rev_card hHf hb s hs huv, p69_rect_rev_card hKf hd s hs huw]
    cases s with
    | none =>
      simp only [Option.map_none, Option.getD_none, tsub_zero]
      change (p69_img (H (-v)) (H (-u))).clusters.encard ≤ (p69_img (K (-w)) (K (-u))).clusters.encard
      rw [h₁ u le_rfl, h₂ u le_rfl]
      exact Set.encard_mono hsub
    | some t =>
      have htu := hs t (by simp)
      change (p69_img (H (-v)) (H (-u))).clusters.encard -
        (p69_img (H (-v)) (H (-t))).clusters.encard ≤
        (p69_img (K (-w)) (K (-u))).clusters.encard - (p69_img (K (-w)) (K (-t))).clusters.encard
      rw [h₁ u le_rfl, h₁ t htu, h₂ u le_rfl, h₂ t htu,
        ← p69_img_forward hH (hT (neg_le_neg htu)), ← p69_img_forward hK (hT (neg_le_neg htu))]
      exact p69_drop_mono _ hsub ((hTf (-u)).subset (fun _ hj => hj.1))

  let p69_order {L : Type} (b : L → Set ℝ) : LinearOrder L :=
    letI : LinearOrder L := linearOrderOfSTO WellOrderingRel
    LinearOrder.lift' (fun j : L => (toLex (OrderDual.toDual (hi (b j)), j) : ERealᵒᵈ ×ₗ L))
      (fun _ _ h => congrArg (fun p : ERealᵒᵈ ×ₗ L => (ofLex p).2) h)

  have p69_order_hi {L : Type} (b : L → Set ℝ) {i j : L}
      (h : @LT.lt L (p69_order b).toLT i j) : hi (b j) ≤ hi (b i) := by
    change Prod.Lex _ _ (_, i) (_, j) at h
    exact (Prod.lex_iff.mp h).elim (fun h => h.le) (fun h => h.1.le)

  let p69_prev {L : Type} [LinearOrder L] (l : L → EReal) (j : L) : Set L :=
    {i | l i = l j ∧ i < j}

  let p69_pos {L : Type} (b : L → Set ℝ) (j : L) : ℕ :=
    letI := p69_order b
    (p69_prev (fun i => lo (b i)) j).ncard

  have p69_tail_finite {L : Type} {b : L → Set ℝ} (hb : ∀ j, (b j).OrdConnected)
      (hf : ∀ r : ℝ, {j | r ∈ b j}.Finite) {α : EReal} {t : ℝ} (ht : α < (t : EReal)) :
      (p69_tail b α t).Finite :=
    (hf t).subset (fun j hj => p69_mem (hb j) (hj.1 ▸ ht) hj.2)

  have p69_rank_lt {L : Type} {b : L → Set ℝ} (hb : ∀ j, (b j).OrdConnected)
      (hf : ∀ r : ℝ, {j | r ∈ b j}.Finite) {α : EReal} {t : ℝ} (ht : α < (t : EReal))
      {j : L} (hj : j ∈ p69_tail b α t) : p69_pos b j < (p69_tail b α t).ncard := by
    letI := p69_order b
    have hsub : p69_prev (fun i => lo (b i)) j ⊆ p69_tail b α t :=
      fun i hi => ⟨hi.1.trans hj.1, hj.2.trans_le (p69_order_hi b hi.2)⟩
    exact Set.ncard_lt_ncard (ssubset_of_subset_of_ne hsub (fun h =>
      (lt_irrefl j) ((show j ∈ p69_prev (fun i => lo (b i)) j from h.symm ▸ hj).2)))
      (p69_tail_finite hb hf ht)

  have p69_rank_unique {L : Type} {b : L → Set ℝ} (hb : ∀ j, (b j).OrdConnected)
      (hf : ∀ r : ℝ, {j | r ∈ b j}.Finite) {i j : L} (hl : lo (b i) = lo (b j))
      (hii : lo (b i) < hi (b i)) (hj : lo (b j) < hi (b j))
      (hpos : p69_pos b i = p69_pos b j) : i = j := by
    letI := p69_order b
    have key (x y : L) (hl : lo (b x) = lo (b y)) (hxy : x < y)
        (hy : lo (b y) < hi (b y)) : p69_pos b x < p69_pos b y := by
      obtain ⟨t, ha, ht⟩ := EReal.exists_between_coe_real hy
      have hsub : p69_prev (fun i => lo (b i)) y ⊆ p69_tail b (lo (b y)) t :=
        fun k hk => ⟨hk.1, ht.trans_le (p69_order_hi b hk.2)⟩
      have hs : p69_prev (fun i => lo (b i)) x ⊆ p69_prev (fun i => lo (b i)) y :=
        fun _ hk => ⟨hk.1.trans hl, hk.2.trans hxy⟩
      exact Set.ncard_lt_ncard (ssubset_of_subset_of_ne hs (fun he =>
        (lt_irrefl x) ((show x ∈ p69_prev (fun i => lo (b i)) x from he.symm ▸ ⟨hl, hxy⟩).2)))
        ((p69_tail_finite hb hf ha).subset hsub)
    rcases lt_trichotomy i j with h | h | h
    · exact (hpos.not_lt (key i j hl h hj)).elim
    · exact h
    · exact (hpos.symm.not_lt (key j i hl.symm h hii)).elim

  have p69_rank_find {L : Type} {b : L → Set ℝ} (hb : ∀ j, (b j).OrdConnected)
      (hf : ∀ r : ℝ, {j | r ∈ b j}.Finite) {α : EReal} {t : ℝ} (ht : α < (t : EReal))
      {n : ℕ} (hn : n < (p69_tail b α t).ncard) :
      ∃ j ∈ p69_tail b α t, p69_pos b j = n := by
    letI := p69_order b
    let S := p69_tail b α t
    have hS : S.Finite := p69_tail_finite hb hf ht
    let F := hS.toFinset
    have hc : F.card = S.ncard := (Set.ncard_eq_toFinset_card S hS).symm
    let i : Fin F.card := ⟨n, hc ▸ hn⟩
    let e := F.orderIsoOfFin rfl
    let f : Fin F.card → L := fun k => (e k).val
    have hfm (k : Fin F.card) : f k ∈ S := hS.mem_toFinset.mp (e k).2
    let j := f i
    refine ⟨j, hfm i, ?_⟩
    have hpre : p69_prev (fun k => lo (b k)) j = f '' Set.Iio i := by
      ext k
      constructor
      · intro hk
        have hks : k ∈ S := ⟨hk.1.trans (hfm i).1, (hfm i).2.trans_le (p69_order_hi b hk.2)⟩
        let k' : F := ⟨k, hS.mem_toFinset.mpr hks⟩
        have hh : f (e.symm k') = k := congrArg Subtype.val (e.apply_symm_apply k')
        refine ⟨e.symm k', ?_, hh⟩
        apply e.strictMono.lt_iff_lt.mp
        change f (e.symm k') < j
        rw [hh]
        exact hk.2
      · rintro ⟨k', hk', rfl⟩
        exact ⟨(hfm k').1.trans (hfm i).1.symm, e.strictMono hk'⟩
    change (p69_prev (fun k => lo (b k)) j).ncard = n
    have hfi : Function.Injective f := Subtype.val_injective.comp e.injective
    rw [hpre, Set.ncard_image_of_injective (Set.Iio i) hfi,
      ← Finset.coe_Iio, Set.ncard_coe_finset, Fin.card_Iio]

  have p69_induce {L M : Type} (b : L → Set ℝ) (d : M → Set ℝ)
      (hb : ∀ j, (b j).OrdConnected) (hd : ∀ j, (d j).OrdConnected)
      (hf : ∀ r : ℝ, {j | r ∈ b j}.Finite) (hg : ∀ r : ℝ, {j | r ∈ d j}.Finite)
      {δ : ℝ} (hδ : 0 ≤ δ)
      (h₁ : ∀ (α : EReal) (t : ℝ), α < (t : EReal) →
        (p69_tail d α t).encard ≤ (p69_tail b α t).encard)
      (h₂ : ∀ (α : EReal) (t : ℝ), α < (t : EReal) →
        (p69_tail b α (t + δ)).encard ≤ (p69_tail d α t).encard) :
      ∃ f : {j // lo (d j) < hi (d j)} ↪ L,
        (∀ j, lo (b (f j)) = lo (d j) ∧ hi (d j) ≤ hi (b (f j)) ∧
          hi (b (f j)) ≤ hi (d j) + (δ : EReal)) ∧
        ∀ i, lo (b i) + (δ : EReal) < hi (b i) → i ∈ Set.range f := by
    let P := {j // lo (d j) < hi (d j)}
    have hnat₁ (α : EReal) (t : ℝ) (ht : α < (t : EReal)) :
        (p69_tail d α t).ncard ≤ (p69_tail b α t).ncard := by
      have h := h₁ α t ht
      rwa [← (p69_tail_finite hd hg ht).cast_ncard_eq, ← (p69_tail_finite hb hf ht).cast_ncard_eq,
        ENat.coe_le_coe] at h
    have hnat₂ (α : EReal) (t : ℝ) (ht : α < (t : EReal)) :
        (p69_tail b α (t + δ)).ncard ≤ (p69_tail d α t).ncard := by
      have h := h₂ α t ht
      have ht' := ht.trans_le (EReal.coe_le_coe_iff.mpr (by linarith : t ≤ t + δ))
      rwa [← (p69_tail_finite hb hf ht').cast_ncard_eq, ← (p69_tail_finite hd hg ht).cast_ncard_eq,
        ENat.coe_le_coe] at h
    have hex (j : P) : ∃ i, lo (b i) = lo (d j) ∧ lo (b i) < hi (b i) ∧
        p69_pos b i = p69_pos d j := by
      obtain ⟨t, ha, ht⟩ := EReal.exists_between_coe_real j.2
      obtain ⟨i, hi, he⟩ := p69_rank_find hb hf ha
        ((p69_rank_lt hd hg ha ⟨rfl, ht⟩).trans_le (hnat₁ _ _ ha))
      exact ⟨i, hi.1, (hi.1 ▸ ha).trans hi.2, he⟩
    choose f hf' using hex
    have hinj : Function.Injective f := by
      intro i j hij
      apply Subtype.ext
      exact p69_rank_unique hd hg ((hf' i).1.symm.trans (hij ▸ (hf' j).1)) i.2 j.2
        ((hf' i).2.2.symm.trans (hij ▸ (hf' j).2.2))
    refine ⟨⟨f, hinj⟩, ?_, ?_⟩
    · intro j
      change lo (b (f j)) = lo (d j) ∧ hi (d j) ≤ hi (b (f j)) ∧ _
      refine ⟨(hf' j).1, ?_, ?_⟩
      · by_contra! hn
        obtain ⟨t, ht₁, ht₂⟩ := EReal.exists_between_coe_real hn
        have ha : lo (d j) < (t : EReal) := ((hf' j).1 ▸ (hf' j).2.1).trans ht₁
        obtain ⟨i, hi, he⟩ := p69_rank_find hb hf ha
          ((p69_rank_lt hd hg ha ⟨rfl, ht₂⟩).trans_le (hnat₁ _ _ ha))
        have hi' : i = f j := p69_rank_unique hb hf (hi.1.trans (hf' j).1.symm)
          ((hi.1 ▸ ha).trans hi.2) (hf' j).2.1 (he.trans (hf' j).2.2.symm)
        exact ht₁.not_ge (hi' ▸ hi.2.le)
      · by_contra! hn
        have he := EReal.lt_sub_iff_add_lt (a := hi (b (f j))) (b := (δ : EReal))
          (c := hi (d j)) (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))
        obtain ⟨t, ht₁, ht₂⟩ := EReal.exists_between_coe_real (he.mpr hn)
        have ha := j.2.trans ht₁
        have ht' := ha.trans_le (EReal.coe_le_coe_iff.mpr (by linarith : t ≤ t + δ))
        have hd' : ((t + δ : ℝ) : EReal) < hi (b (f j)) := by
          rw [EReal.coe_add]
          exact (EReal.lt_sub_iff_add_lt (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).mp ht₂
        obtain ⟨k, hk, he'⟩ := p69_rank_find hd hg ha
          ((p69_rank_lt hb hf ht' ⟨(hf' j).1, hd'⟩).trans_le (hnat₂ _ _ ha))
        have hk' : k = j.val := p69_rank_unique hd hg hk.1 ((hk.1 ▸ ha).trans hk.2) j.2
          (he'.trans (hf' j).2.2)
        exact ht₁.not_ge (hk' ▸ hk.2.le)
    · intro i hlong
      have he := EReal.lt_sub_iff_add_lt (a := hi (b i)) (b := (δ : EReal))
        (c := lo (b i)) (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))
      obtain ⟨t, ha, ht⟩ := EReal.exists_between_coe_real (he.mpr hlong)
      have ht' := ha.trans_le (EReal.coe_le_coe_iff.mpr (by linarith : t ≤ t + δ))
      have ht'' : ((t + δ : ℝ) : EReal) < hi (b i) := by
        rw [EReal.coe_add]
        exact (EReal.lt_sub_iff_add_lt (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).mp ht
      obtain ⟨j, hj, he'⟩ := p69_rank_find hd hg ha
        ((p69_rank_lt hb hf ht' ⟨rfl, ht''⟩).trans_le (hnat₂ _ _ ha))
      let j' : P := ⟨j, (hj.1 ▸ ha).trans hj.2⟩
      refine ⟨j', p69_rank_unique hb hf ((hf' j').1.trans hj.1) (hf' j').2.1
        (ht'.trans ht'') ((hf' j').2.2.trans he')⟩

  have p69_comap_mono {W Z : Type} (p : W → Z) : Monotone (Clustering.comap p) := by
    rintro A B h C ⟨C', hC', rfl, hne⟩
    obtain ⟨D, hD, hCD⟩ := h C' hC'
    exact ⟨p ⁻¹' D, ⟨D, hD, rfl, hne.mono (Set.preimage_mono hCD)⟩, Set.preimage_mono hCD⟩

  have p69_comap_rank {W Z : Type} {p : W → Z} (hp : Function.Surjective p)
      (A B : Clustering Z) : (p69_img A B).clusters.encard = (p69_img (A.comap p) (B.comap p)).clusters.encard := by
    let f : Set Z → Set W := fun C => p ⁻¹' C
    have hi : Function.Injective f := Set.preimage_injective.mpr hp
    have hne {C : Set Z} (hc : C.Nonempty) : (f C).Nonempty := by
      obtain ⟨z, hz⟩ := hc
      obtain ⟨w, rfl⟩ := hp z
      exact ⟨w, hz⟩
    have he : f '' (p69_img A B).clusters = (p69_img (A.comap p) (B.comap p)).clusters := by
      ext D
      constructor
      · rintro ⟨C, ⟨hC, C', hC', hsub⟩, rfl⟩
        exact ⟨⟨C, hC, rfl, hne (B.nonempty _ hC)⟩,
          f C', ⟨C', hC', rfl, hne (A.nonempty _ hC')⟩, Set.preimage_mono hsub⟩
      · rintro ⟨⟨C, hC, rfl, _⟩, _, ⟨C', hC', rfl, _⟩, hsub⟩
        exact ⟨C, ⟨hC, C', hC', hp.preimage_subset_preimage_iff.mp hsub⟩, rfl⟩
    rw [← he, hi.encard_image]

  have p69_comap_finite {W Z : Type} {p : W → Z} {H : ℝ → Clustering Z}
      (hf : IsPointwiseFinite H) : IsPointwiseFinite (fun r => (H r).comap p) :=
    fun r => ((hf r).image (fun C => p ⁻¹' C)).subset (fun _ ⟨C, hC, he, _⟩ => ⟨C, hC, he.symm⟩)

  have p69_comap_barcode {W Z L : Type} {p : W → Z} (hp : Function.Surjective p)
      {H : ℝ → Clustering Z} {b : L → Set ℝ} (hb : IsBarcode H L b) :
      IsBarcode (fun r => (H r).comap p) L b :=
    ⟨hb.1, fun r r' h => (p69_comap_rank hp (H r) (H r')).symm.trans (hb.2 r r' h)⟩

  let p69_translate (ε : ℝ) : EReal ≃o EReal := {
    toFun x := x + (ε : EReal)
    invFun x := x - (ε : EReal)
    left_inv _ := EReal.add_sub_cancel_right
    right_inv _ := EReal.sub_add_cancel
    map_rel_iff' := (EReal.addLECancellable_coe ε).add_le_add_iff_right }

  have p69_shift_image (ε : ℝ) (I : Set ℝ) :
      p69_translate ε '' ((fun r : ℝ => (r : EReal)) '' ((fun r : ℝ => r + ε) ⁻¹' I)) =
        (fun r : ℝ => (r : EReal)) '' I := by
    ext z
    constructor
    · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
      exact ⟨r + ε, hr, EReal.coe_add _ _⟩
    · rintro ⟨r, hr, rfl⟩
      have he : r - ε + ε = r := sub_add_cancel _ _
      refine ⟨((r - ε : ℝ) : EReal), ⟨r - ε, ?_, rfl⟩, ?_⟩
      · simpa only [Set.mem_preimage, he] using hr
      · change ((r - ε : ℝ) : EReal) + (ε : EReal) = (r : EReal)
        rw [← EReal.coe_add, he]

  have p69_shift_end (ε : ℝ) (I : Set ℝ) :
      lo I = lo ((fun r : ℝ => r + ε) ⁻¹' I) + (ε : EReal) ∧
      hi I = hi ((fun r : ℝ => r + ε) ⁻¹' I) + (ε : EReal) := by
    constructor
    · symm
      change p69_translate ε (sInf _) = sInf _
      rw [OrderIso.map_sInf, ← sInf_image, p69_shift_image]
    · symm
      change p69_translate ε (sSup _) = sSup _
      rw [OrderIso.map_sSup, ← sSup_image, p69_shift_image]

  have p69_shift_barcode {W L : Type} {H : ℝ → Clustering W} {b : L → Set ℝ}
      (hb : IsBarcode H L b) (ε : ℝ) : IsBarcode (fun r => H (r + ε)) L
        (fun j => (fun r : ℝ => r + ε) ⁻¹' b j) := by
    constructor
    · intro j
      obtain ⟨r, hr⟩ := (hb.1 j).1
      exact ⟨⟨r - ε, by simpa using hr⟩, (hb.1 j).2.preimage_mono (fun _ _ h => add_le_add_left h ε)⟩
    · intro r r' h
      exact hb.2 _ _ (add_le_add_left h ε)

  have p69_rev_conn {I : Set ℝ} (h : I.OrdConnected) : (Neg.neg ⁻¹' I).OrdConnected := by
    constructor
    intro x hx y hy z hz
    exact h.out hy hx ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩

  let p69_neg_iso : EReal ≃o ERealᵒᵈ := {
    toFun x := OrderDual.toDual (-x)
    invFun x := -OrderDual.ofDual x
    left_inv := neg_neg
    right_inv _ := neg_neg _
    map_rel_iff' := EReal.neg_le_neg_iff }

  have p69_rev_image (I : Set ℝ) :
      p69_neg_iso '' ((fun r : ℝ => (r : EReal)) '' I) =
        (fun r : ℝ => OrderDual.toDual (r : EReal)) '' (Neg.neg ⁻¹' I) := by
    ext z
    constructor
    · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
      exact ⟨-r, by simpa using hr, EReal.coe_neg _⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨((-r : ℝ) : EReal), ⟨-r, hr, rfl⟩, by simp [p69_neg_iso]⟩

  have p69_rev_end (I : Set ℝ) :
      lo (Neg.neg ⁻¹' I) = -hi I ∧ hi (Neg.neg ⁻¹' I) = -lo I := by
    constructor
    · symm
      change p69_neg_iso (sSup _) = (sSup _ : ERealᵒᵈ)
      rw [OrderIso.map_sSup, ← sSup_image, p69_rev_image]
      rfl
    · symm
      change p69_neg_iso (sInf _) = (sInf _ : ERealᵒᵈ)
      rw [OrderIso.map_sInf, ← sInf_image, p69_rev_image]
      rfl

  have p69_short {I : Set ℝ} (hI : I.Nonempty) {δ : ℝ}
      (h : hi I ≤ lo I + (δ : EReal)) : intervalLength I ≤ ENNReal.ofReal δ := by
    have hs (x y : ℝ) (hx : x ∈ I) (hy : y ∈ I) : y ≤ x + δ := by
      rw [← EReal.coe_le_coe_iff, EReal.coe_add]
      exact (p69_le_hi hy).trans (h.trans (add_le_add_left (p69_lo_le hx) _))
    obtain ⟨r, hr⟩ := hI
    have hu : BddAbove I := ⟨r + δ, fun y hy => hs r y hr hy⟩
    have hl : BddBelow I := ⟨r - δ, fun x hx => sub_le_iff_le_add.mpr (hs x r hx hr)⟩
    have hn : I.Nonempty := ⟨r, hr⟩
    simp only [intervalLength, if_pos hn, if_pos (And.intro hu hl)]
    apply ENNReal.ofReal_le_ofReal
    have hb : sSup I - δ ≤ sInf I := le_csInf hn
      (fun x hx => sub_le_iff_le_add.mpr (csSup_le hn (fun y hy => hs x y hx hy)))
    linarith

  have p69_ediff {x y : EReal} {ε : ℝ}
      (h₁ : x ≤ y + (ε : EReal)) (h₂ : y ≤ x + (ε : EReal)) :
      ediffE x y ≤ ENNReal.ofReal ε := by
    apply sup_le
    · have h := EReal.toENNReal_le_toENNReal (EReal.sub_le_of_le_add' h₁)
      simpa using h
    · have h := EReal.toENNReal_le_toENNReal (EReal.sub_le_of_le_add' h₂)
      simpa using h

  have p69_neg_add (x : EReal) (δ : ℝ) :
      -(x + (δ : EReal)) = -x + ((-δ : ℝ) : EReal) := by
    rw [EReal.coe_neg, EReal.neg_add (.inr (EReal.coe_ne_top _)) (.inr (EReal.coe_ne_bot _)), sub_eq_add_neg]

  have p69_reverse_bound {x y : EReal} {δ : ℝ}
      (h : -x ≤ -y + (δ : EReal)) : y ≤ x + (δ : EReal) := by
    have h' := EReal.neg_le_neg_iff.mpr h
    rw [p69_neg_add, neg_neg] at h'
    have h'' := add_le_add_left h' (δ : EReal)
    simpa only [add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero, neg_neg] using h''

  have p69_direct {W L M : Type} {H T : ℝ → Clustering W}
      (hH : Monotone H) (hT : Monotone T) (hHf : IsPointwiseFinite H) (hTf : IsPointwiseFinite T)
      {b : L → Set ℝ} {d : M → Set ℝ} (hb : IsBarcode H L b) (hd : IsBarcode T M d)
      {ε : ℝ} (hε : 0 ≤ ε) (hHT : ∀ r, H r ≤ T r) (hTH : ∀ r, T r ≤ H (r + 2 * ε))
      (d' : M → Set ℝ) (he : ∀ j, lo (d' j) = lo (d j) + (ε : EReal) ∧
        hi (d' j) = hi (d j) + (ε : EReal)) (hd' : ∀ j, (d' j).Nonempty) : IsMatching b d' ε := by
    let δ := 2 * ε
    have hδ : 0 ≤ δ := by dsimp [δ]; positivity
    let K (r : ℝ) := p69_img (H r) (T r)
    have hHK (r : ℝ) : H r ≤ K r := p69_le_img (hHT r)
    have hKT (r : ℝ) : (K r).clusters ⊆ (T r).clusters := fun _ hC => hC.1
    have hKH (r : ℝ) : K r ≤ H (r + δ) := (p69_img_le (H r) (T r)).trans (hTH r)
    have hTK (r : ℝ) : T r ≤ K (r + δ) := (hTH r).trans (hHK _)
    have hK : Monotone K := by
      intro s t h C hC
      obtain ⟨D, hD, hCD⟩ := hT h _ hC.1
      obtain ⟨A, hA, hAC⟩ := hC.2
      obtain ⟨B, hB, hAB⟩ := hH h _ hA
      obtain ⟨D', hD', hBD'⟩ := hHT t _ hB
      have heq := cluster_eq_of_subsets hD' hD ((H s).nonempty _ hA) (hAB.trans hBD') (hAC.trans hCD)
      exact ⟨D, ⟨hD, B, hB, heq ▸ hBD'⟩, hCD⟩
    have hKf : IsPointwiseFinite K := fun r => (hTf r).subset (hKT r)
    obtain ⟨N, a, ha⟩ := theorem67_exists K hK hKf
    let A (j : N) := Neg.neg ⁻¹' a j
    let D (j : M) := Neg.neg ⁻¹' d j
    have hA (j : N) : (A j).OrdConnected := p69_rev_conn (ha.1 j).2
    have hD (j : M) : (D j).OrdConnected := p69_rev_conn (hd.1 j).2
    have hAf (r : ℝ) : {j | r ∈ A j}.Finite := barcode_finite_at hKf ha (-r)
    have hDf (r : ℝ) : {j | r ∈ D j}.Finite := barcode_finite_at hTf hd (-r)
    have hba : ∀ (α : EReal) (t : ℝ), α < (t : EReal) → (p69_tail a α t).encard ≤ (p69_tail b α t).encard := by
      intro α t hα
      have h := p69_extract a b (fun j => (ha.1 j).2) (fun j => (hb.1 j).2)
        (barcode_finite_at hKf ha) (barcode_finite_at hHf hb) (c := 0) (c' := 0) le_rfl le_rfl ?_ hα
      · simpa using h
      intro s u v hs huv
      simp only [add_zero]
      apply p69_epi_rect hH hK hHf hKf hb ha hs huv huv
      intro w hw
      have hwv := hw.trans huv
      rw [p69_img_forward (hH hwv) (hHK v)]
      exact (p69_img_target ((hH hwv).trans (hHK v)) (hKT v)).trans
        ((p69_img_comp (hHT w) (hT hwv)).symm.trans (p69_img_target (hK hwv) (hKT v)).symm)
    have hab : ∀ (α : EReal) (t : ℝ), α < (t : EReal) → (p69_tail b α (t + δ)).encard ≤ (p69_tail a α t).encard := by
      intro α t hα
      have h := p69_extract b a (fun j => (hb.1 j).2) (fun j => (ha.1 j).2)
        (barcode_finite_at hHf hb) (barcode_finite_at hKf ha) (c := δ) (c' := 0) hδ le_rfl ?_ hα
      · simpa using h
      intro s u v hs huv
      simp only [add_zero]
      have huv' : u ≤ v + δ := by linarith
      apply p69_epi_rect hK hH hKf hHf ha hb hs huv huv'
      intro w hw
      have hwv := hw.trans huv
      rw [p69_img_forward (hK hwv) (hKH v)]
      exact p69_img_comp (hHT w) ((hT hwv).trans (hTH v))
    have hDA : ∀ (α : EReal) (t : ℝ), α < (t : EReal) → (p69_tail A α t).encard ≤ (p69_tail D α t).encard := by
      intro α t hα
      have h := p69_extract A D hA hD hAf hDf (c := 0) (c' := 0) le_rfl le_rfl ?_ hα
      · simpa using h
      intro s u v hs huv
      simp only [add_zero]
      have hvu := neg_le_neg huv
      apply p69_mono_rect hT hKf hTf hTf ha hd hs huv huv
        ((hK hvu).trans (p69_img_le (H (-u)) (T (-u)))) (hT hvu)
      · rintro C ⟨hC, B, hB, hBC⟩
        exact ⟨hC, B, hKT _ hB, hBC⟩
      · intro w hw
        exact p69_img_target (hK (neg_le_neg (hw.trans huv))) (hKT _)
      · intro w hw
        rfl
    have hAD : ∀ (α : EReal) (t : ℝ), α < (t : EReal) → (p69_tail D α (t + δ)).encard ≤ (p69_tail A α t).encard := by
      intro α t hα
      have h := p69_extract D A hD hA hDf hAf (c := δ) (c' := 0) hδ le_rfl ?_ hα
      · simpa using h
      intro s u v hs huv
      simp only [add_zero]
      have huv' : u ≤ v + δ := by linarith
      have hstart : T (-(v + δ)) ≤ K (-v) := by simpa only [show -(v + δ) + δ = -v by ring] using hTK (-(v + δ))
      have hEnd := (hK (neg_le_neg huv)).trans (p69_img_le (H (-u)) (T (-u)))
      apply p69_mono_rect hT hTf hKf hTf hd ha hs huv' huv (hT (neg_le_neg huv')) hEnd
      · exact p69_img_start hstart hEnd
      · intro w hw
        rfl
      · intro w hw
        exact p69_img_target (hK (neg_le_neg (hw.trans huv))) (hKT _)
    obtain ⟨f, hf, hfb⟩ := p69_induce b a (fun j => (hb.1 j).2) (fun j => (ha.1 j).2)
      (barcode_finite_at hHf hb) (barcode_finite_at hKf ha) hδ hba hab
    obtain ⟨g₀, hg₀, hgD⟩ := p69_induce D A hD hA hDf hAf hδ hDA hAD
    let P := {j // lo (a j) < hi (a j)}
    let Q := {j // lo (A j) < hi (A j)}
    have hPQ (j : N) : lo (a j) < hi (a j) ↔ lo (A j) < hi (A j) := by
      rw [(p69_rev_end (a j)).1, (p69_rev_end (a j)).2, EReal.neg_lt_neg_iff]
    let e : P ≃ Q := Equiv.subtypeEquivRight hPQ
    let g : P ↪ M := e.toEmbedding.trans g₀
    have hg (j : P) : hi (d (g j)) = hi (a j) ∧ lo (d (g j)) ≤ lo (a j) ∧
        lo (a j) ≤ lo (d (g j)) + (δ : EReal) := by
      have hx := hg₀ (e j)
      change lo (Neg.neg ⁻¹' d (g j)) = lo (Neg.neg ⁻¹' a j.val) ∧
        hi (Neg.neg ⁻¹' a j.val) ≤ hi (Neg.neg ⁻¹' d (g j)) ∧
        hi (Neg.neg ⁻¹' d (g j)) ≤ hi (Neg.neg ⁻¹' a j.val) + (δ : EReal) at hx
      simp only [(p69_rev_end (d (g j))).1, (p69_rev_end (d (g j))).2,
        (p69_rev_end (a j)).1, (p69_rev_end (a j)).2] at hx
      exact ⟨neg_injective hx.1, EReal.neg_le_neg_iff.mp hx.2.1, p69_reverse_bound hx.2.2⟩
    have heq : (δ : EReal) = (ε : EReal) + (ε : EReal) := by
      rw [← EReal.coe_add]
      exact congrArg (fun x : ℝ => (x : EReal)) (by dsimp [δ]; ring)
    let f' := Equiv.ofInjective f f.injective
    let g' := Equiv.ofInjective g g.injective
    refine ⟨Set.range f, Set.range g, f'.symm.trans g', ?_, ?_, ?_⟩
    · intro j hj
      exact p69_short (hb.1 j).1 (le_of_not_gt (fun h => hj (hfb j h)))
    · intro j hj
      refine p69_short (hd' j) (le_of_not_gt fun h => hj ?_)
      rw [(he j).1, (he j).2, add_assoc, add_comm (ε : EReal) (δ : EReal), ← add_assoc] at h
      have hl : lo (d j) + (δ : EReal) < hi (d j) := by
        by_contra! hn
        exact h.not_ge (add_le_add_left hn _)
      have hr : lo (D j) + (δ : EReal) < hi (D j) := by
        rw [(p69_rev_end (d j)).1, (p69_rev_end (d j)).2]
        by_contra! hn
        exact hl.not_ge (p69_reverse_bound hn)
      obtain ⟨k, hk⟩ := hgD j hr
      exact ⟨e.symm k, by change g₀ (e (e.symm k)) = j; rwa [e.apply_symm_apply]⟩
    · intro i
      let j := f'.symm i
      have hj : f j = i.val := congrArg Subtype.val (f'.apply_symm_apply i)
      change ediffE (lo (b i.val)) (lo (d' (g j))) ≤ _ ∧
        ediffE (hi (b i.val)) (hi (d' (g j))) ≤ _
      rw [← hj, (he (g j)).1, (he (g j)).2]
      obtain ⟨hfb₁, hfb₂, hfb₃⟩ := hf j
      obtain ⟨hgb₁, hgb₂, hgb₃⟩ := hg j
      constructor
      · apply p69_ediff
        · rw [hfb₁, add_assoc, ← heq]
          exact hgb₃
        · rw [hfb₁]
          exact add_le_add_left hgb₂ _
      · apply p69_ediff
        · rw [hgb₁, add_assoc, ← heq]
          exact hfb₃
        · rw [hgb₁]
          exact add_le_add_left hfb₂ _

  let p : R → X := fun x => x.val.1
  let q : R → Y := fun x => x.val.2
  have hp : Function.Surjective p := fun x => by
    obtain ⟨y, hy⟩ := hR.1 x
    exact ⟨⟨(x, y), hy⟩, rfl⟩
  have hq : Function.Surjective q := fun y => by
    obtain ⟨x, hx⟩ := hR.2 y
    exact ⟨⟨(x, y), hx⟩, rfl⟩
  let Hc (r : ℝ) := (H r).comap p
  let Ec (r : ℝ) := (E r).comap q
  let T (r : ℝ) := Ec (r + ε)
  have hHm : Monotone Hc := (p69_comap_mono p).comp hH
  have hEm : Monotone T := fun _ _ h => (p69_comap_mono q) (hE (add_le_add_left h ε))
  have hFc : IsPointwiseFinite Hc := p69_comap_finite hHf
  have hGc : IsPointwiseFinite T := fun r => p69_comap_finite (p := q) hEf (r + ε)
  have hbc : IsBarcode Hc J b := p69_comap_barcode hp hb
  have hdc := p69_shift_barcode (p69_comap_barcode hq hb') ε
  have hHT (r : ℝ) : Hc r ≤ T r := (hI r).1
  have hTH (r : ℝ) : T r ≤ Hc (r + 2 * ε) := by
    rw [show r + 2 * ε = (r + ε) + ε by ring]
    exact (hI (r + ε)).2
  exact p69_direct hHm hEm hFc hGc hbc hdc hε hHT hTH b'
    (fun j => p69_shift_end ε (b' j)) (fun j => (hb'.1 j).1)

/-- Proposition 69, second part. `d_B(B(H), B(E)) ≤ d_CI(H, E)`. -/
theorem proposition69_dist (H : ℝ → Clustering X) (E : ℝ → Clustering Y) (hH : Monotone H)
    (hE : Monotone E) (hHf : IsPointwiseFinite H) (hEf : IsPointwiseFinite E) :
    dB H E ≤ dCI H E := by
  unfold dCI
  refine le_iInf fun R => le_iInf fun hR => le_iInf fun ε => le_iInf fun hε =>
    le_iInf fun hI => ?_
  have hI' : InterleavedWrt H E R ε := by simpa using hI
  obtain ⟨J, b, hb⟩ := theorem67_exists H hH hHf
  obtain ⟨J', b', hb'⟩ := theorem67_exists E hE hEf
  unfold dB
  exact iInf_le_of_le ε (iInf_le_of_le hε (iInf_le _
    ⟨J, J', b, b', hb, hb', proposition69 H E hH hE hHf hEf R hR ε hε hI' b b' hb hb'⟩))

private theorem algBar_injective {p q : ℝ × WithTop ℝ} (hp : (barOf p).Nonempty)
    (hq : (barOf q).Nonempty) (h : barOf p = barOf q) : p = q := by
  have low {t : ℝ × WithTop ℝ} (ht : (barOf t).Nonempty) : t.1 ∈ barOf t := by
    obtain ⟨r, hr, hr'⟩ := ht
    exact ⟨le_rfl, lt_of_le_of_lt (WithTop.coe_le_coe.mpr hr) hr'⟩
  have h₁ : p.1 = q.1 := le_antisymm ((h.symm ▸ low hq : q.1 ∈ barOf p)).1
    ((h ▸ low hp : p.1 ∈ barOf q)).1
  have up {a b : ℝ × WithTop ℝ} (ha : (barOf a).Nonempty)
      (he : barOf a = barOf b) : a.2 ≤ b.2 := by
    by_contra! hba
    cases hb : b.2 with
    | top => simp [hb] at hba
    | coe b' =>
      have hb' : b' ∈ barOf a := by
        refine ⟨?_, hb ▸ hba⟩
        have hbmin := (he ▸ low ha : a.1 ∈ barOf b).2
        rw [hb] at hbmin
        exact (WithTop.coe_lt_coe.mp hbmin).le
      have hbad := (he ▸ hb' : b' ∈ barOf b).2
      rw [hb] at hbad
      exact lt_irrefl _ hbad
  exact Prod.ext h₁ (le_antisymm (up hp h) (up hq h.symm))

private theorem algMultiset_eq {m n : Multiset (ℝ × WithTop ℝ)}
    (hm : ∀ i, (barOf (m.toList.get i)).Nonempty)
    (hn : ∀ i, (barOf (n.toList.get i)).Nonempty)
    (e : Fin m.toList.length ≃ Fin n.toList.length)
    (he : ∀ i, barOf (n.toList.get (e i)) = barOf (m.toList.get i)) : m = n := by
  have h : ∀ i, n.toList.get (e i) = m.toList.get i :=
    fun i => algBar_injective (hn (e i)) (hm i) (he i)
  calc
    m = Finset.univ.val.map m.toList.get := by rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]
    _ = Finset.univ.val.map (n.toList.get ∘ e) :=
      congrArg (fun f => Finset.univ.val.map f) (funext fun i => (h i).symm)
    _ = (Finset.univ.val.map e).map n.toList.get := by rw [Multiset.map_map]
    _ = n := by rw [Multiset.map_univ_val_equiv, Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]

private theorem alg_barcode [Fintype X] (F : FilteredGraph X) (l : List (Finset X))
    (hl : F.IsValidOrder l) :
    IsBarcode F.hc (Fin (F.algOutput l).toList.length)
      (fun j => barOf ((F.algOutput l).toList.get j)) := by
  let algV (L : List (Finset X)) : Set X := {x | {x} ∈ L}

  let algR (L : List (Finset X)) (x y : X) : Prop :=
    x ∈ algV L ∧ y ∈ algV L ∧ {x, y} ∈ L

  let algLive (A : List (Finset X × ℝ)) : Multiset (ℝ × WithTop ℝ) :=
    Multiset.map (fun p => (p.2, ⊤)) (A : Multiset (Finset X × ℝ))

  let AlgInv (F : FilteredGraph X) (L : List (Finset X))
      (st : List (Finset X × ℝ) × Multiset (ℝ × WithTop ℝ)) : Prop :=
    (∀ x, x ∈ algV L ↔ ∃ p ∈ st.1, x ∈ p.1) ∧
    st.1.Pairwise (fun p q => Disjoint p.1 q.1) ∧
    (∀ p ∈ st.1, ∀ x ∈ p.1, ∀ y ∈ p.1, Relation.EqvGen (algR L) x y) ∧
    (∀ x y, {x, y} ∈ L → ∃ p ∈ st.1, x ∈ p.1 ∧ y ∈ p.1) ∧
    (∀ p ∈ st.1, (∃ x ∈ p.1, F.f {x} = p.2) ∧ ∀ x ∈ p.1, p.2 ≤ F.f {x}) ∧
    ∃ D : Multiset (ℝ × WithTop ℝ), st.2 = algLive st.1 + D ∧
      ∀ p ∈ D, ∃ σ ∈ L, p.2 = (F.f σ : WithTop ℝ) ∧ p.1 ≤ F.f σ

  have algR_cons (L : List (Finset X)) (σ : Finset X) {x y : X}
      (h : Relation.EqvGen (algR L) x y) : Relation.EqvGen (algR (σ :: L)) x y := by
    apply h.mono
    rintro a b ⟨ha, hb, hab⟩
    exact ⟨List.mem_cons_of_mem _ ha, List.mem_cons_of_mem _ hb, List.mem_cons_of_mem _ hab⟩

  have alg_find {A : List (Finset X × ℝ)}
      (hA : A.Pairwise (fun p q => Disjoint p.1 q.1)) {p : Finset X × ℝ} (hp : p ∈ A)
      {x : X} (hx : x ∈ p.1) : A.find? (fun q => decide (x ∈ q.1)) = some p := by
    induction A with
    | nil => simp at hp
    | cons q A ih =>
      rcases List.mem_cons.mp hp with rfl | hp
      · simp [hx]
      · have hne : x ∉ q.1 := fun hxq => Finset.disjoint_left.mp ((List.pairwise_cons.mp hA).1 p hp) hxq hx
        simp [hne, ih (List.pairwise_cons.mp hA).2 hp]

  have alg_sep_unique {A : List (Finset X × ℝ)}
      (hA : A.Pairwise (fun p q => Disjoint p.1 q.1)) {p q : Finset X × ℝ}
      (hp : p ∈ A) (hq : q ∈ A) {x : X} (hxp : x ∈ p.1) (hxq : x ∈ q.1) : p = q :=
    Option.some.inj ((alg_find hA hp hxp).symm.trans (alg_find hA hq hxq))

  have alg_sep_disj {A : List (Finset X × ℝ)}
      (hA : A.Pairwise (fun p q => Disjoint p.1 q.1)) {p q : Finset X × ℝ}
      (hp : p ∈ A) (hq : q ∈ A) (hne : p ≠ q) : Disjoint p.1 q.1 :=
    Finset.disjoint_left.mpr fun _ hxp hxq => hne (alg_sep_unique hA hp hq hxp hxq)

  have alg_sep_nodup {A : List (Finset X × ℝ)}
      (hA : A.Pairwise (fun p q => Disjoint p.1 q.1))
      (hN : ∀ p ∈ A, p.1.Nonempty) : A.Nodup := by
    induction A with
    | nil => simp
    | cons p A ih =>
      refine List.nodup_cons.mpr ⟨fun hp => ?_, ih hA.of_cons fun q hq => hN q (List.mem_cons_of_mem _ hq)⟩
      obtain ⟨x, hx⟩ := hN p (List.mem_cons_self ..)
      exact Finset.disjoint_left.mp ((List.pairwise_cons.mp hA).1 p hp) hx hx

  have algLive_perm {A B : List (Finset X × ℝ)} (h : A.Perm B) : algLive A = algLive B :=
    Multiset.coe_eq_coe.mpr (h.map _)

  have algLive_cons (p : Finset X × ℝ) (A : List (Finset X × ℝ)) :
      algLive (p :: A) = (p.2, ⊤) ::ₘ algLive A := rfl

  have alg_nil (F : FilteredGraph X) : AlgInv F [] ([], 0) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [algV]
    · simp
    · simp
    · simp
    · simp
    · exact ⟨0, rfl, by simp⟩

  have alg_vertex {F : FilteredGraph X} {L : List (Finset X)}
      {st : List (Finset X × ℝ) × Multiset (ℝ × WithTop ℝ)} (h : AlgInv F L st)
      (x : X) (hx : {x} ∉ L) : AlgInv F ({x} :: L) (F.algStep st {x}) := by
    have hs : F.algStep st {x} = (({x}, F.f {x}) :: st.1, (F.f {x}, ⊤) ::ₘ st.2) := by
      simp [FilteredGraph.algStep]
    rw [hs]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro y
      simp only [algV, mem_ofPred_eq, List.mem_cons, exists_eq_or_imp, Finset.mem_singleton]
      have he : ({y} : Finset X) = {x} ↔ y = x := Finset.singleton_inj
      rw [he, show {y} ∈ L ↔ _ from (h.1) y]
    · apply List.pairwise_cons.mpr
      exact ⟨fun p hp => Finset.disjoint_left.mpr fun y hy hyp => hx (by
        rw [Finset.mem_singleton.mp hy] at hyp
        exact ((h.1) x).2 ⟨p, hp, hyp⟩), (h.2.1)⟩
    · intro p hp y hy z hz
      rcases List.mem_cons.mp hp with rfl | hp
      · obtain rfl := Finset.mem_singleton.mp hy
        obtain rfl := Finset.mem_singleton.mp hz
        exact Relation.EqvGen.refl _
      · exact algR_cons L {x} ((h.2.2.1) p hp y hy z hz)
    · intro y z hyz
      rcases List.mem_cons.mp hyz with hyz | hyz
      · refine ⟨({x}, F.f {x}), List.mem_cons_self .., ?_, ?_⟩
        · rw [← hyz]; simp
        · rw [← hyz]; simp
      · obtain ⟨p, hp, hy, hz⟩ := (h.2.2.2.1) y z hyz
        exact ⟨p, List.mem_cons_of_mem _ hp, hy, hz⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · simp
      · exact (h.2.2.2.2.1) p hp
    · obtain ⟨D, hD, hfin⟩ := (h.2.2.2.2.2)
      refine ⟨D, ?_, ?_⟩
      · change (F.f {x}, ⊤) ::ₘ st.2 = algLive (({x}, F.f {x}) :: st.1) + D
        rw [hD, algLive_cons, Multiset.cons_add]
      · intro p hp
        obtain ⟨σ, hσ, he, hb⟩ := hfin p hp
        exact ⟨σ, List.mem_cons_of_mem _ hσ, he, hb⟩

  have alg_edgeV {L : List (Finset X)} {x y : X} (hne : x ≠ y) (z : X) :
      z ∈ algV ({x, y} :: L) ↔ z ∈ algV L := by
    simp only [algV, mem_ofPred_eq, List.mem_cons, or_iff_right_iff_imp]
    intro he
    have hx : x ∈ ({z} : Finset X) := by rw [he]; simp
    have hy : y ∈ ({z} : Finset X) := by rw [he]; simp
    exact (hne ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm)).elim

  have alg_pair_eq {x y a b : X} (hne : x ≠ y) (h : ({a, b} : Finset X) = {x, y}) :
      (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
    have ha : a ∈ ({x, y} : Finset X) := by rw [← h]; simp
    have hb : b ∈ ({x, y} : Finset X) := by rw [← h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · have hy : y ∈ ({b, b} : Finset X) := by rw [h]; simp
      simp [Ne.symm hne] at hy
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · have hx : x ∈ ({b, b} : Finset X) := by rw [h]; simp
      simp [hne] at hx

  have alg_edge_same {F : FilteredGraph X} {L : List (Finset X)}
      {st : List (Finset X × ℝ) × Multiset (ℝ × WithTop ℝ)} (h : AlgInv F L st)
      {x y : X} (hne : x ≠ y) {p : Finset X × ℝ} (hp : p ∈ st.1)
      (hx : x ∈ p.1) (hy : y ∈ p.1) : AlgInv F ({x, y} :: L) st := by
    refine ⟨fun z => (alg_edgeV hne z).trans ((h.1) z), (h.2.1), ?_, ?_, (h.2.2.2.2.1), ?_⟩
    · intro q hq a ha b hb
      exact algR_cons L _ ((h.2.2.1) q hq a ha b hb)
    · intro a b hab
      rcases List.mem_cons.mp hab with hab | hab
      · rcases alg_pair_eq hne hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨p, hp, hx, hy⟩
        · exact ⟨p, hp, hy, hx⟩
      · exact (h.2.2.2.1) a b hab
    · obtain ⟨D, hD, hfin⟩ := (h.2.2.2.2.2)
      exact ⟨D, hD, fun q hq => by
        obtain ⟨σ, hσ, he, hb⟩ := hfin q hq
        exact ⟨σ, List.mem_cons_of_mem _ hσ, he, hb⟩⟩

  have alg_edge_merge {F : FilteredGraph X} {L : List (Finset X)}
      {st : List (Finset X × ℝ) × Multiset (ℝ × WithTop ℝ)} (h : AlgInv F L st)
      {x y : X} (hne : x ≠ y) {p q : Finset X × ℝ} (hp : p ∈ st.1) (hq : q ∈ st.1)
      (hx : x ∈ p.1) (hy : y ∈ q.1) (hpq : p ≠ q)
      (ht : ∀ σ ∈ L, F.f σ ≤ F.f {x, y}) :
      let R := (st.1.erase p).erase q
      let w := (p.1 ∪ q.1, min p.2 q.2)
      ∃ B : Multiset (ℝ × WithTop ℝ), st.2 = (p.2, ⊤) ::ₘ (q.2, ⊤) ::ₘ B ∧
        AlgInv F ({x,y} :: L)
          (w :: R, (w.2, ⊤) ::ₘ (max p.2 q.2, (F.f {x,y} : WithTop ℝ)) ::ₘ B) := by
    dsimp only
    let R := (st.1.erase p).erase q
    let w := (p.1 ∪ q.1, min p.2 q.2)
    have hN : st.1.Nodup := alg_sep_nodup (h.2.1) fun a ha => by
      obtain ⟨z, hz, -⟩ := ((h.2.2.2.2.1) a ha).1
      exact ⟨z, hz⟩
    have hq' : q ∈ st.1.erase p := (hN.mem_erase_iff).2 ⟨hpq.symm, hq⟩
    have hNE : ∀ a, a ∈ R ↔ a ≠ q ∧ a ≠ p ∧ a ∈ st.1 := by
      intro a
      rw [show R = (st.1.erase p).erase q from rfl, (hN.erase p).mem_erase_iff, hN.mem_erase_iff]
    have hperm : st.1.Perm (p :: q :: R) :=
      (List.perm_cons_erase hp).trans ((List.perm_cons_erase hq').cons p)
    obtain ⟨D, hD, hfin⟩ := (h.2.2.2.2.2)
    refine ⟨algLive R + D, ?_, ?_⟩
    · rw [hD, algLive_perm hperm, algLive_cons, algLive_cons, Multiset.cons_add, Multiset.cons_add]
    have hlift : ∀ a ∈ st.1, ∃ b ∈ w :: R, a.1 ⊆ b.1 := by
      intro a ha
      by_cases hap : a = p
      · subst a
        exact ⟨w, List.mem_cons_self .., Finset.subset_union_left⟩
      by_cases haq : a = q
      · subst a
        exact ⟨w, List.mem_cons_self .., Finset.subset_union_right⟩
      exact ⟨a, List.mem_cons_of_mem _ ((hNE a).2 ⟨haq, hap, ha⟩), fun _ hz => hz⟩
    have hconn : ∀ a ∈ w.1, ∀ b ∈ w.1, Relation.EqvGen (algR ({x, y} :: L)) a b := by
      have he : Relation.EqvGen (algR ({x,y} :: L)) x y := Relation.EqvGen.rel _ _
        ⟨List.mem_cons_of_mem _ (((h.1) x).2 ⟨p, hp, hx⟩),
          List.mem_cons_of_mem _ (((h.1) y).2 ⟨q, hq, hy⟩), List.mem_cons_self ..⟩
      have aux : ∀ a ∈ w.1, Relation.EqvGen (algR ({x,y} :: L)) x a := by
        intro a ha
        rcases Finset.mem_union.mp ha with ha | ha
        · exact algR_cons L _ ((h.2.2.1) p hp x hx a ha)
        · exact Relation.EqvGen.trans _ _ _ he (algR_cons L _ ((h.2.2.1) q hq y hy a ha))
      exact fun a ha b hb => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (aux a ha)) (aux b hb)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro z
      rw [alg_edgeV hne z, (h.1) z]
      constructor
      · rintro ⟨a, ha, hz⟩
        obtain ⟨b, hb, hab⟩ := hlift a ha
        exact ⟨b, hb, hab hz⟩
      · rintro ⟨a, ha, hz⟩
        rcases List.mem_cons.mp ha with rfl | ha
        · rcases Finset.mem_union.mp hz with hz | hz
          · exact ⟨p, hp, hz⟩
          · exact ⟨q, hq, hz⟩
        · exact ⟨a, ((hNE a).1 ha).2.2, hz⟩
    · refine List.pairwise_cons.mpr ⟨fun a ha => ?_,
        (h.2.1).sublist ((List.erase_sublist ..).trans (List.erase_sublist ..))⟩
      obtain ⟨haq, hap, ha'⟩ := (hNE a).1 ha
      refine Finset.disjoint_left.mpr fun z hz hza => ?_
      rcases Finset.mem_union.mp hz with hz | hz
      · exact (hap (alg_sep_unique (h.2.1) ha' hp hza hz)).elim
      · exact (haq (alg_sep_unique (h.2.1) ha' hq hza hz)).elim
    · intro a ha b hb c hc
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hconn b hb c hc
      · exact algR_cons L _ ((h.2.2.1) a ((hNE a).1 ha).2.2 b hb c hc)
    · intro a b hab
      rcases List.mem_cons.mp hab with hab | hab
      · rcases alg_pair_eq hne hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨w, List.mem_cons_self .., Finset.mem_union_left _ hx, Finset.mem_union_right _ hy⟩
        · exact ⟨w, List.mem_cons_self .., Finset.mem_union_right _ hy, Finset.mem_union_left _ hx⟩
      · obtain ⟨c, hc, ha, hb⟩ := (h.2.2.2.1) a b hab
        obtain ⟨d, hd, hcd⟩ := hlift c hc
        exact ⟨d, hd, hcd ha, hcd hb⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · refine ⟨?_, ?_⟩
        · rcases le_total p.2 q.2 with hpq | hqp
          · obtain ⟨z, hz, hzf⟩ := ((h.2.2.2.2.1) p hp).1
            exact ⟨z, Finset.mem_union_left _ hz, hzf.trans (min_eq_left hpq).symm⟩
          · obtain ⟨z, hz, hzf⟩ := ((h.2.2.2.2.1) q hq).1
            exact ⟨z, Finset.mem_union_right _ hz, hzf.trans (min_eq_right hqp).symm⟩
        · intro z hz
          rcases Finset.mem_union.mp hz with hz | hz
          · exact (min_le_left ..).trans (((h.2.2.2.2.1) p hp).2 z hz)
          · exact (min_le_right ..).trans (((h.2.2.2.2.1) q hq).2 z hz)
      · exact (h.2.2.2.2.1) a ((hNE a).1 ha).2.2
    · refine ⟨(max p.2 q.2, (F.f {x,y} : WithTop ℝ)) ::ₘ D, ?_, ?_⟩
      · rw [algLive_cons, Multiset.cons_add, Multiset.add_cons]
      · intro a ha
        rcases Multiset.mem_cons.mp ha with rfl | ha
        · exact ⟨{x,y}, List.mem_cons_self .., rfl, max_le
            ((((h.2.2.2.2.1) p hp).2 x hx).trans (ht _ (((h.1) x).2 ⟨p, hp, hx⟩)))
            ((((h.2.2.2.2.1) q hq).2 y hy).trans (ht _ (((h.1) y).2 ⟨q, hq, hy⟩)))⟩
        · obtain ⟨σ, hσ, he, hb⟩ := hfin a ha
          exact ⟨σ, List.mem_cons_of_mem _ hσ, he, hb⟩

  let algCount (r s : ℝ) (m : Multiset (ℝ × WithTop ℝ)) : ℕ :=
    m.countP (fun b => r ∈ barOf b ∧ s ∈ barOf b)

  have algCount_cons_of_lt {r s : ℝ} (hrs : r ≤ s) {a t : ℝ}
      (hst : s < t) (B : Multiset (ℝ × WithTop ℝ)) :
      algCount r s ((a, (t : WithTop ℝ)) ::ₘ B) = (if a ≤ r then 1 else 0) + algCount r s B := by
    have hrt := hrs.trans_lt hst
    change Multiset.countP _ _ = _ + Multiset.countP _ _
    rw [Multiset.countP_cons]
    simp only [barOf, Set.mem_ofPred_eq, WithTop.coe_lt_coe, hrt, hst, and_true]
    by_cases ha : a ≤ r <;> simp [ha, fun h : a ≤ r => h.trans hrs, Nat.add_comm]

  have algCount_cons_top {r s : ℝ} (hrs : r ≤ s) (a : ℝ)
      (B : Multiset (ℝ × WithTop ℝ)) :
      algCount r s ((a, ⊤) ::ₘ B) = (if a ≤ r then 1 else 0) + algCount r s B := by
    change Multiset.countP _ _ = _ + Multiset.countP _ _
    rw [Multiset.countP_cons]
    simp only [barOf, Set.mem_ofPred_eq, WithTop.coe_lt_top, and_true]
    by_cases ha : a ≤ r <;> simp [ha, fun h : a ≤ r => h.trans hrs, Nat.add_comm]

  have algCount_merge {r s t u v : ℝ} (hrs : r ≤ s) (hst : s < t)
      (B : Multiset (ℝ × WithTop ℝ)) :
      algCount r s ((min u v, ⊤) ::ₘ (max u v, (t : WithTop ℝ)) ::ₘ B) =
        algCount r s ((u, ⊤) ::ₘ (v, ⊤) ::ₘ B) := by
    rw [algCount_cons_top hrs, algCount_cons_of_lt hrs hst, algCount_cons_top hrs, algCount_cons_top hrs]
    rcases le_total u v with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, ← Nat.add_assoc, ← Nat.add_assoc, Nat.add_comm (if v ≤ r then 1 else 0)]

  have alg_step {F : FilteredGraph X} {L : List (Finset X)}
      {st : List (Finset X × ℝ) × Multiset (ℝ × WithTop ℝ)} (h : AlgInv F L st)
      (σ : Finset X) (hσ : σ ∉ L) (hσG : σ ∈ F.G)
      (hfaces : ∀ x ∈ σ, ({x} : Finset X) ≠ σ → {x} ∈ L)
      (ht : ∀ τ ∈ L, F.f τ ≤ F.f σ) :
      AlgInv F (σ :: L) (F.algStep st σ) ∧
        ∀ r s : ℝ, r ≤ s → s < F.f σ → algCount r s (F.algStep st σ).2 = algCount r s st.2 := by
    have hlist := Finset.length_toList σ
    have hmem (x : X) : x ∈ σ.toList ↔ x ∈ σ := Finset.mem_toList
    rcases hc : σ.toList with _ | ⟨x, xs⟩
    · have hC := F.card σ hσG
      simp only [hc, List.length_nil] at hlist
      omega
    cases xs with
    | nil =>
      have hsing : σ = {x} := by ext z; simp [← hmem, hc]
      subst σ
      refine ⟨alg_vertex h x hσ, ?_⟩
      intro r s hrs hs
      simp only [FilteredGraph.algStep, hc]
      rw [algCount_cons_top hrs, ite_eq_right (not_le.mpr (hrs.trans_lt hs)), zero_add]
    | cons y ys =>
      cases ys with
      | nil =>
        have hpair : σ = {x,y} := by ext z; simp [← hmem, hc]
        have hne : x ≠ y := by simpa [hc] using σ.nodup_toList
        have hxσ : x ∈ σ := by rw [← hmem, hc]; simp
        have hyσ : y ∈ σ := by rw [← hmem, hc]; simp
        have hxne : ({x} : Finset X) ≠ σ := fun he => hne (Finset.mem_singleton.mp (he.symm ▸ hyσ)).symm
        have hyne : ({y} : Finset X) ≠ σ := fun he => hne (Finset.mem_singleton.mp (he.symm ▸ hxσ))
        obtain ⟨⟨p, u⟩, hp, hx⟩ := ((h.1) x).1 (hfaces _ hxσ hxne)
        obtain ⟨⟨q, v⟩, hq, hy⟩ := ((h.1) y).1 (hfaces _ hyσ hyne)
        have hfindx := alg_find (h.2.1) hp hx
        have hfindy := alg_find (h.2.1) hq hy
        simp only [FilteredGraph.algStep, hc, hfindx, hfindy]
        by_cases he : p = q
        · subst q
          simp only [ite_true]
          rw [hpair]
          exact ⟨alg_edge_same h hne hp hx hy, by simp⟩
        · simp only [ite_eq_right he]
          rw [hpair] at ht ⊢
          obtain ⟨B, hB, hh⟩ := alg_edge_merge h hne hp hq hx hy (fun e => he (congrArg Prod.fst e)) ht
          have hErase : (st.2.erase (u, ⊤)).erase (v, ⊤) = B := by
            rw [hB, Multiset.erase_cons_head, Multiset.erase_cons_head]
          rw [hErase]
          exact ⟨hh, fun r s hrs hst => by rw [hB]; exact algCount_merge hrs hst B⟩
      | cons z zs =>
        have hC := F.card σ hσG
        simp only [hc, List.length_cons] at hlist
        omega

  have alg_fold {F : FilteredGraph X} (M N : List (Finset X))
      {L : List (Finset X)} {st : List (Finset X × ℝ) × Multiset (ℝ × WithTop ℝ)}
      (h : AlgInv F L st) (hv : F.IsValidOrder (L.reverse ++ (M ++ N))) :
      AlgInv F (M.reverse ++ L) (M.foldl F.algStep st) ∧
        ∀ r s : ℝ, r ≤ s → (∀ σ ∈ M, s < F.f σ) →
          algCount r s (M.foldl F.algStep st).2 = algCount r s st.2 := by
    induction M generalizing L st with
    | nil => exact ⟨h, fun _ _ _ _ => rfl⟩
    | cons σ M ih =>
      change F.IsValidOrder (L.reverse ++ σ :: (M ++ N)) at hv
      have hP := List.pairwise_append.mp hv.2.2
      have hN := List.nodup_append.mp hv.1
      have hσ : σ ∉ L := fun hσ => hN.2.2 σ (List.mem_reverse.mpr hσ) σ (List.mem_cons_self ..) rfl
      have hσG : σ ∈ F.G := by
        rw [← hv.2.1, List.mem_toFinset]
        exact List.mem_append_right _ (List.mem_cons_self ..)
      have hfaces : ∀ x ∈ σ, ({x} : Finset X) ≠ σ → {x} ∈ L := by
        intro x hx hne
        have hm := F.vert x
        rw [← hv.2.1, List.mem_toFinset] at hm
        rcases List.mem_append.mp hm with hm | hm
        · exact List.mem_reverse.mp hm
        · rcases List.mem_cons.mp hm with hm | hm
          · exact (hne hm).elim
          · exact (((List.pairwise_cons.mp hP.2.1).1 _ hm).2
              (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hx, hne⟩)).elim
      have ht : ∀ τ ∈ L, F.f τ ≤ F.f σ := fun τ hτ =>
        (hP.2.2 _ (List.mem_reverse.mpr hτ) _ (List.mem_cons_self ..)).1
      obtain ⟨hs, hcount⟩ := alg_step h σ hσ hσG hfaces ht
      have hv' : F.IsValidOrder ((σ :: L).reverse ++ (M ++ N)) := by simpa [List.reverse_cons, List.append_assoc] using hv
      obtain ⟨hI, hC⟩ := ih hs hv'
      refine ⟨?_, ?_⟩
      · simpa only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append] using hI
      · intro r s hrs hst
        exact (hC r s hrs fun τ hτ => hst τ (List.mem_cons_of_mem _ hτ)).trans
          (hcount r s hrs (hst _ (List.mem_cons_self ..)))

  have alg_split {F : FilteredGraph X} (s : ℝ) {l : List (Finset X)}
      (hl : l.Pairwise fun a b => F.f a ≤ F.f b) :
      ∃ P Q, l = P ++ Q ∧ (∀ σ ∈ P, F.f σ ≤ s) ∧ (∀ σ ∈ Q, s < F.f σ) := by
    induction l with
    | nil => exact ⟨[], [], rfl, by simp, by simp⟩
    | cons σ l ih =>
      obtain ⟨hs, htail⟩ := List.pairwise_cons.mp hl
      by_cases hσ : F.f σ ≤ s
      · obtain ⟨P, Q, he, hP, hQ⟩ := ih htail
        refine ⟨σ :: P, Q, congrArg (σ :: ·) he, ?_, hQ⟩
        intro τ hτ
        rcases List.mem_cons.mp hτ with rfl | hτ
        · exact hσ
        · exact hP τ hτ
      · refine ⟨[], σ :: l, rfl, by simp, ?_⟩
        intro τ hτ
        rcases List.mem_cons.mp hτ with rfl | hτ
        · exact lt_of_not_ge hσ
        · exact (lt_of_not_ge hσ).trans_le (hs τ hτ)

  have alg_path_mem {F : FilteredGraph X} {L : List (Finset X)}
      {st : List (Finset X × ℝ) × Multiset (ℝ × WithTop ℝ)} (h : AlgInv F L st)
      {p : Finset X × ℝ} (hp : p ∈ st.1) {x y : X} (he : Relation.EqvGen (algR L) x y) :
      x ∈ p.1 ↔ y ∈ p.1 := by
    induction he with
    | rel x y he =>
      obtain ⟨q, hq, hx, hy⟩ := (h.2.2.2.1) x y he.2.2
      exact ⟨fun hx' => (alg_sep_unique (h.2.1) hq hp hx hx') ▸ hy,
        fun hy' => (alg_sep_unique (h.2.1) hq hp hy hy') ▸ hx⟩
    | refl => rfl
    | symm _ _ _ he => exact he.symm
    | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

  have alg_hc_active {F : FilteredGraph X} {s : ℝ} {C : Set X}
      (hC : C ∈ (F.hc s).clusters) : C ⊆ {x | F.f {x} ≤ s} := by
    obtain ⟨a, ha, rfl⟩ := hC
    intro b hb
    change Relation.EqvGen _ a b at hb
    have aux {x y : X} (hxy : Relation.EqvGen
        (fun a b => F.f {a} ≤ s ∧ F.f {b} ≤ s ∧ {a,b} ∈ F.G ∧ F.f {a,b} ≤ s) x y) :
        F.f {x} ≤ s ↔ F.f {y} ≤ s := by
      induction hxy with
      | rel _ _ e => exact ⟨fun _ => e.2.1, fun _ => e.1⟩
      | refl => rfl
      | symm _ _ _ he => exact he.symm
      | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
    exact (aux hb).mp ha

  have alg_hc_hit {F : FilteredGraph X} {r s : ℝ} (hrs : r ≤ s)
      {C : Set X} (hC : C ∈ (F.hc s).clusters) :
      (∃ D ∈ (F.hc r).clusters, D ⊆ C) ↔ ∃ x ∈ C, F.f {x} ≤ r := by
    constructor
    · rintro ⟨D, hD, hDC⟩
      obtain ⟨x, hx⟩ := (F.hc r).nonempty D hD
      exact ⟨x, hDC hx, alg_hc_active hD hx⟩
    · rintro ⟨x, hx, hxr⟩
      let D := classOf {a | F.f {a} ≤ r} (fun a b => {a,b} ∈ F.G ∧ F.f {a,b} ≤ r) x
      refine ⟨D, ⟨x, hxr, rfl⟩, ?_⟩
      obtain ⟨a, ha, rfl⟩ := hC
      intro y hy
      refine Relation.EqvGen.trans _ _ _ hx (Relation.EqvGen.mono ?_ _ _ hy)
      rintro b c ⟨hb, hc, he, hb'⟩
      exact ⟨hb.trans hrs, hc.trans hrs, he, hb'.trans hrs⟩

  have alg_clusters {F : FilteredGraph X} {L : List (Finset X)}
      {st : List (Finset X × ℝ) × Multiset (ℝ × WithTop ℝ)} (h : AlgInv F L st) (s : ℝ)
      (hL : ∀ σ, σ ∈ L ↔ σ ∈ F.G ∧ F.f σ ≤ s) :
      ∀ C : Set X, C ∈ (F.hc s).clusters ↔ ∃ p ∈ st.1, (p.1 : Set X) = C := by
    have hV : forall a, a ∈ algV L ↔ F.f {a} ≤ s := fun a =>
      (hL {a}).trans (and_iff_right (F.vert a))
    have hR : ∀ a b, algR L a b ↔
        F.f {a} ≤ s ∧ F.f {b} ≤ s ∧ {a,b} ∈ F.G ∧ F.f {a,b} ≤ s := by
      intro a b
      change (_ ∧ _ ∧ {a,b} ∈ L) ↔ _
      rw [hV, hV, hL]
    have hCL {p : Finset X × ℝ} (hp : p ∈ st.1) {a : X} (ha : a ∈ p.1) :
        (p.1 : Set X) = classOf {x | F.f {x} ≤ s} (fun a b => {a,b} ∈ F.G ∧ F.f {a,b} ≤ s) a := by
      ext b
      constructor
      · intro hb
        exact Relation.EqvGen.mono (fun x y => (hR x y).1) _ _ ((h.2.2.1) p hp a ha b hb)
      · intro hb
        exact (alg_path_mem h hp (Relation.EqvGen.mono (fun x y => (hR x y).2) _ _ hb)).mp ha
    intro C
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨p, hp, hap⟩ := ((h.1) a).1 ((hV a).2 ha)
      exact ⟨p, hp, hCL hp hap⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨a, ha, -⟩ := ((h.2.2.2.2.1) p hp).1
      exact ⟨a, (hV a).1 (((h.1) a).2 ⟨p, hp, ha⟩), hCL hp ha⟩

  have alg_index_count {α : Type} (A : List α) (P : α → Prop) [DecidablePred P] :
      {i : Fin A.length | P (A.get i)}.encard = ((A : Multiset α).countP P : ℕ∞) := by
    have he : {i : Fin A.length | P (A.get i)} =
        ↑(Finset.univ.filter (fun i : Fin A.length => P (A.get i))) := by ext; simp
    rw [he, Set.encard_coe_eq_coe_finsetCard]
    have hm : (A : Multiset α) = Finset.univ.val.map A.get := by rw [Fin.univ_val_map, List.ofFn_get]
    conv_rhs => rw [hm, Multiset.countP_map]
    rfl

  have alg_rank_live {F : FilteredGraph X} {L : List (Finset X)}
      {st : List (Finset X × ℝ) × Multiset (ℝ × WithTop ℝ)} (h : AlgInv F L st)
      {r s : ℝ} (hrs : r ≤ s) (hL : ∀ σ, σ ∈ L ↔ σ ∈ F.G ∧ F.f σ ≤ s) :
      rk F.hc r s = (algCount r s st.2 : ℕ∞) := by
    let A := st.1
    have hC (i : Fin A.length) : ((A.get i).1 : Set X) ∈ (F.hc s).clusters :=
      (alg_clusters h s hL _).2 ⟨A.get i, List.get_mem A i, rfl⟩
    have hHit {p : Finset X × ℝ} (hp : p ∈ A) (hc : (p.1 : Set X) ∈ (F.hc s).clusters) :
        (∃ D ∈ (F.hc r).clusters, D ⊆ (p.1 : Set X)) ↔ p.2 ≤ r := by
      rw [alg_hc_hit hrs hc]
      exact ⟨fun ⟨x, hx, hxr⟩ => (((h.2.2.2.2.1) p hp).2 x hx).trans hxr, fun hh => by
        obtain ⟨x, hx, he⟩ := ((h.2.2.2.2.1) p hp).1
        exact ⟨x, hx, he.trans_le hh⟩⟩
    let f : {i : Fin A.length // (A.get i).2 ≤ r} →
        {C : Set X // C ∈ (F.hc s).clusters ∧ ∃ D ∈ (F.hc r).clusters, D ⊆ C} := fun i =>
      ⟨((A.get i.1).1 : Set X), hC i.1, (hHit (List.get_mem A i.1) (hC i.1)).2 i.2⟩
    have hf : Function.Bijective f := by
      constructor
      · intro i j he
        apply Subtype.ext
        have hn : A.Nodup := alg_sep_nodup (h.2.1) fun p hp => by
          obtain ⟨x, hx, -⟩ := ((h.2.2.2.2.1) p hp).1
          exact ⟨x, hx⟩
        apply (List.nodup_iff_injective_get.mp hn)
        obtain ⟨x, hx, -⟩ := ((h.2.2.2.2.1) (A.get i.1) (List.get_mem A i.1)).1
        have hh : ((A.get i.1).1 : Set X) = ((A.get j.1).1 : Set X) := congrArg Subtype.val he
        exact alg_sep_unique (h.2.1) (List.get_mem A i.1) (List.get_mem A j.1) hx
          (show x ∈ ((A.get j.1).1 : Set X) from hh ▸ (show x ∈ ((A.get i.1).1 : Set X) from hx))
      · rintro ⟨C, hc, hr⟩
        obtain ⟨p, hp, rfl⟩ := (alg_clusters h s hL _).1 hc
        obtain ⟨i, hi⟩ := List.mem_iff_get.mp hp
        exact ⟨⟨i, hi.symm ▸ (hHit hp hc).1 hr⟩, Subtype.ext (congrArg (fun p : Finset X × ℝ => (p.1 : Set X)) hi)⟩
    have he : rk F.hc r s = {i : Fin A.length | (A.get i).2 ≤ r}.encard :=
      (Set.encard_congr (Equiv.ofBijective f hf)).symm
    obtain ⟨D, hD, hd⟩ := (h.2.2.2.2.2)
    have hz : D.countP (fun b => r ∈ barOf b ∧ s ∈ barOf b) = 0 := by
      apply Multiset.countP_eq_zero.mpr
      intro b hb hbs
      obtain ⟨σ, hσ, hEq, -⟩ := hd b hb
      have hbad := hbs.2.2
      rw [hEq, WithTop.coe_lt_coe] at hbad
      exact (not_lt_of_ge ((hL σ).1 hσ).2) hbad
    rw [he, alg_index_count A (fun p => p.2 ≤ r)]
    change _ = (Multiset.countP (fun b => r ∈ barOf b ∧ s ∈ barOf b) st.2 : ℕ∞)
    rw [hD, Multiset.countP_add, hz, Nat.add_zero]
    change _ = ((Multiset.map (fun p : Finset X × ℝ => (p.2, (⊤ : WithTop ℝ))) (A : Multiset _)).countP _ : ℕ∞)
    rw [Multiset.countP_map, Multiset.countP_eq_card_filter]
    congr 2
    apply Multiset.filter_congr
    intro p hp
    simp [barOf, and_iff_left_of_imp (fun h : p.2 ≤ r => h.trans hrs)]
  have hinv : AlgInv F l.reverse (l.foldl F.algStep ([], 0)) := by
    simpa using (alg_fold l [] (alg_nil F) (by simpa using hl)).1
  constructor
  · intro i
    let b := (F.algOutput l).toList.get i
    have hb : b ∈ F.algOutput l := Multiset.mem_toList.mp (List.get_mem _ i)
    obtain ⟨hb, hne⟩ := Multiset.mem_filter.mp hb
    obtain ⟨D, hD, hd⟩ := (hinv.2.2.2.2.2)
    have hle : (b.1 : WithTop ℝ) ≤ b.2 := by
      rw [hD, Multiset.mem_add] at hb
      rcases hb with hb | hb
      · change b ∈ Multiset.map _ _ at hb
        obtain ⟨p, _, hp⟩ := Multiset.mem_map.mp hb
        rw [← hp]
        exact le_top
      · obtain ⟨σ, hσ, he, hle⟩ := hd b hb
        rw [he, WithTop.coe_le_coe]
        exact hle
    refine ⟨⟨b.1, le_rfl, lt_of_le_of_ne hle (Ne.symm hne)⟩, ⟨?_⟩⟩
    intro a ha c hc t ht
    exact ⟨ha.1.trans ht.1, (WithTop.coe_le_coe.mpr ht.2).trans_lt hc.2⟩
  · intro r s hrs
    obtain ⟨P, Q, hPQ, hP, hQ⟩ := alg_split (F := F) s (hl.2.2.imp fun h => h.1)
    let st := P.foldl F.algStep ([], 0)
    have hst : AlgInv F P.reverse st := by
      simpa [st] using (alg_fold P Q (alg_nil F) (by simpa [← hPQ] using hl)).1
    have hLP : ∀ σ, σ ∈ P.reverse ↔ σ ∈ F.G ∧ F.f σ ≤ s := by
      intro σ
      rw [List.mem_reverse, ← hl.2.1, List.mem_toFinset, hPQ, List.mem_append]
      exact ⟨fun hm => ⟨Or.inl hm, hP σ hm⟩, fun ⟨hm, hs⟩ => hm.elim id fun hq =>
        (not_lt_of_ge hs (hQ σ hq)).elim⟩
    have hc := (alg_fold Q [] hst (by simpa [← hPQ] using hl)).2 r s hrs hQ
    have he : rk F.hc r s = (algCount r s ((l.foldl F.algStep ([], 0)).2) : ℕ∞) := by
      rw [hPQ, List.foldl_append, hc]
      exact alg_rank_live hst hrs hLP
    rw [he, alg_index_count (F.algOutput l).toList (fun b => r ∈ barOf b ∧ s ∈ barOf b),
      Multiset.coe_toList]
    change (Multiset.countP (fun b => r ∈ barOf b ∧ s ∈ barOf b) _ : ℕ∞) = _
    unfold FilteredGraph.algOutput
    rw [Multiset.countP_filter]
    congr 1
    rw [Multiset.countP_eq_card_filter, Multiset.countP_eq_card_filter]
    congr 1
    apply Multiset.filter_congr
    intro b hb
    exact ⟨fun h => ⟨h, fun e => (not_lt_of_ge (WithTop.coe_le_coe.mpr h.1.1)) (e ▸ h.1.2)⟩,
      fun h => h.1⟩

/-- Lemma 73. The output of Algorithm 1 does not depend on the ordering. -/
theorem lemma73 [Fintype X] (F : FilteredGraph X) (l l' : List (Finset X))
    (hl : F.IsValidOrder l) (hl' : F.IsValidOrder l') : F.algOutput l = F.algOutput l' := by
  have hpf : IsPointwiseFinite F.hc := fun s => Set.toFinite (F.hc s).clusters
  have h := alg_barcode F l hl
  have h' := alg_barcode F l' hl'
  obtain ⟨e, he⟩ := barcode_equiv_aux hpf h h'
  exact algMultiset_eq (fun i => (h.1 i).1) (fun i => (h'.1 i).1) e he

/-- Proposition 74. Algorithm 1 returns the barcode of `H(G, f)`. -/
theorem proposition74 [Fintype X] (F : FilteredGraph X) (l : List (Finset X))
    (hl : F.IsValidOrder l) :
    IsBarcode F.hc (Fin (F.algOutput l).toList.length)
      (fun j => barOf ((F.algOutput l).toList.get j)) := by
  exact alg_barcode F l hl

private theorem finiteHC_pointwise {H : ℝ → Clustering X} (hH : Monotone H)
    (hf : IsFiniteHC H) : IsPointwiseFinite H := by
  letI : Finite (PC H) := hf
  intro r
  let f (C : (H r).clusters) : PC H := Quot.mk _ ⟨r, C⟩
  letI : Finite (H r).clusters := Finite.of_injective f (by
    intro C D h
    have h' := pcRel_of_quot_eq_le hH h (show r ≤ r from le_rfl)
    exact Subtype.ext (cluster_eq_of_subsets C.2 D.2 ((H r).nonempty _ C.2) subset_rfl h'.2.1))
  exact Set.toFinite _

private theorem prFinite_shift {H : ℝ → Clustering X} {E : ℝ → Clustering Y}
    {J J' : Type} {b : J → Set ℝ} {b' : J' → Set ℝ} (hb : IsBarcode H J b)
    (hb' : IsBarcode E J' b') (hHp : IsPointwiseFinite H) {c : ℝ≥0∞}
    {A : Set J} {A' : Set J'} (m : A ≃ A') (hu : ∀ j ∉ A, intervalLength (b j) ≤ c)
    (hm : ∀ j : A, intervalLength (b j) ≤ intervalLength (b' (m j)) + c) (i : ℕ) :
    prFinite H i ≤ prFinite E i + c := by
  unfold prFinite
  apply sSup_le
  rintro ℓ ⟨K, a, ha, hcard⟩
  obtain ⟨e, he⟩ := barcode_equiv_aux hHp ha hb
  by_cases hℓ : ℓ ≤ c
  · exact hℓ.trans le_add_self
  · have hmap : MapsTo e {j | ℓ ≤ intervalLength (a j)} {j | ℓ ≤ intervalLength (b j)} :=
      fun j hj => by simpa only [Set.mem_ofPred_eq, he j] using hj
    have hcard' := hcard.trans (Set.encard_le_encard_of_injOn hmap e.injective.injOn)
    have hA : ∀ j ∈ {j | ℓ ≤ intervalLength (b j)}, j ∈ A := by
      intro j hj
      by_contra hja
      exact hℓ ((show ℓ ≤ intervalLength (b j) from hj).trans (hu j hja))
    let f : {j | ℓ ≤ intervalLength (b j)} → {j | ℓ - c ≤ intervalLength (b' j)} :=
      fun j => ⟨m ⟨j, hA j j.2⟩, tsub_le_iff_right.mpr (j.2.trans (hm ⟨j, hA j j.2⟩))⟩
    have hi : Function.Injective f := by
      intro p q h
      apply Subtype.ext
      have he : m ⟨p, hA p p.2⟩ = m ⟨q, hA q q.2⟩ :=
        Subtype.ext (congrArg (fun x : {j | ℓ - c ≤ intervalLength (b' j)} => x.1) h)
      exact congrArg (fun j : A => j.1) (m.injective he)
    have hc : {j | ℓ ≤ intervalLength (b j)}.encard ≤ {j | ℓ - c ≤ intervalLength (b' j)}.encard :=
      ENat.card_le_card_of_injective hi
    have hle : ℓ - c ≤ prFinite E i := le_sSup ⟨J', b', hb', hcard'.trans hc⟩
    exact tsub_le_iff_right.mp hle

private theorem lo_real_of_bdd {I : Set ℝ} (hI : I.Nonempty) (hb : BddBelow I) :
    lo I = ((sInf I : ℝ) : EReal) := by
  have h₁ : ((sInf I : ℝ) : EReal) ≤ lo I := le_sInf (by
    rintro _ ⟨r, hr, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (csInf_le hb hr))
  obtain ⟨r, hr⟩ := hI
  have hne : I.Nonempty := ⟨r, hr⟩
  have hr' : lo I ≤ (r : EReal) := sInf_le ⟨r, hr, rfl⟩
  have htop : lo I ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hr'
  have hbot : lo I ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h₁
  have he := EReal.coe_toReal htop hbot
  apply le_antisymm _ h₁
  refine he.symm.trans_le (EReal.coe_le_coe_iff.mpr (le_csInf hne ?_))
  intro x hx
  have hx' : lo I ≤ (x : EReal) := sInf_le ⟨x, hx, rfl⟩
  exact EReal.coe_le_coe_iff.mp (he.trans_le hx')

private theorem hi_real_of_bdd {I : Set ℝ} (hI : I.Nonempty) (hb : BddAbove I) :
    hi I = ((sSup I : ℝ) : EReal) := by
  have h₁ : hi I ≤ ((sSup I : ℝ) : EReal) := sSup_le (by
    rintro _ ⟨r, hr, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (le_csSup hb hr))
  obtain ⟨r, hr⟩ := hI
  have hne : I.Nonempty := ⟨r, hr⟩
  have hr' : (r : EReal) ≤ hi I := le_sSup ⟨r, hr, rfl⟩
  have htop : hi I ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) h₁
  have hbot : hi I ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hr'
  have he := EReal.coe_toReal htop hbot
  apply le_antisymm h₁
  refine (EReal.coe_le_coe_iff.mpr (csSup_le hne ?_)).trans_eq he
  intro x hx
  have hx' : (x : EReal) ≤ hi I := le_sSup ⟨x, hx, rfl⟩
  exact EReal.coe_le_coe_iff.mp (hx'.trans_eq he.symm)

private theorem length_add_of_matching {I K : Set ℝ} (hI : I.Nonempty) (hK : K.Nonempty)
    {ε : ℝ} (hε : 0 ≤ ε) (hl : ediffE (lo I) (lo K) ≤ ENNReal.ofReal ε)
    (hh : ediffE (hi I) (hi K) ≤ ENNReal.ofReal ε) :
    intervalLength I ≤ intervalLength K + ENNReal.ofReal (2 * ε) := by
  by_cases hKB : BddAbove K ∧ BddBelow K
  · rw [lo_real_of_bdd hK hKB.2] at hl
    rw [hi_real_of_bdd hK hKB.1] at hh
    have hl' : lo I ≠ ⊥ := by
      intro he
      have ht : (⊤ : ℝ≥0∞) ≤ ENNReal.ofReal ε := by
        simpa [ediffE, he, EReal.bot_sub, EReal.coe_sub_bot] using hl
      exact ENNReal.ofReal_ne_top (top_le_iff.mp ht)
    have hh' : hi I ≠ ⊤ := by
      intro he
      have ht : (⊤ : ℝ≥0∞) ≤ ENNReal.ofReal ε := by
        simpa [ediffE, he, EReal.top_sub_coe, EReal.sub_top] using hh
      exact ENNReal.ofReal_ne_top (top_le_iff.mp ht)
    have hIB : BddAbove I ∧ BddBelow I := by
      constructor
      · refine ⟨(hi I).toReal, fun x hx => EReal.coe_le_coe_iff.mp ?_⟩
        have hx' : (x : EReal) ≤ hi I := le_sSup ⟨x, hx, rfl⟩
        exact hx'.trans (EReal.le_coe_toReal hh')
      · refine ⟨(lo I).toReal, fun x hx => EReal.coe_le_coe_iff.mp ?_⟩
        have hx' : lo I ≤ (x : EReal) := sInf_le ⟨x, hx, rfl⟩
        exact (EReal.coe_toReal_le hl').trans hx'
    rw [lo_real_of_bdd hI hIB.2] at hl
    rw [hi_real_of_bdd hI hIB.1] at hh
    have hlow : sInf K - sInf I ≤ ε := by
      apply (ENNReal.ofReal_le_ofReal_iff hε).mp
      simpa [ediffE, ← EReal.coe_sub] using (le_sup_right.trans hl)
    have hhigh : sSup I - sSup K ≤ ε := by
      apply (ENNReal.ofReal_le_ofReal_iff hε).mp
      simpa [ediffE, ← EReal.coe_sub] using (le_sup_left.trans hh)
    simp only [intervalLength, if_pos hI, if_pos hK, if_pos hIB, if_pos hKB]
    have hk : 0 ≤ sSup K - sInf K := sub_nonneg.mpr
      (csInf_le_csSup hK hKB.2 hKB.1)
    rw [← ENNReal.ofReal_add hk (by linarith : 0 ≤ 2 * ε)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · simp [intervalLength, hK, hKB]

/-- Lemma 78. For finite hierarchical clusterings, `d_∞(Pr(H), Pr(E)) ≤ 2 d_CI(H, E)`. -/
theorem lemma78 (H : ℝ → Clustering X) (E : ℝ → Clustering Y) (hH : Monotone H)
    (hE : Monotone E) (hHf : IsFiniteHC H) (hEf : IsFiniteHC E) :
    dInf (prFinite H) (prFinite E) ≤ 2 * dCI H E := by
  have hHp := finiteHC_pointwise hH hHf
  have hEp := finiteHC_pointwise hE hEf
  obtain ⟨J, b, hb⟩ := theorem67_exists H hH hHp
  obtain ⟨J', b', hb'⟩ := theorem67_exists E hE hEp
  have he (a b : EReal) : ediffE a b = ediffE b a := sup_comm _ _
  have bound (R : Set (X × Y)) (hR : IsCorr R) (ε : ℝ) (hε : 0 ≤ ε)
      (hI : InterleavedWrt H E R ε) :
      dInf (prFinite H) (prFinite E) ≤ 2 * ENNReal.ofReal ε := by
    obtain ⟨A, A', m, hu, hu', hm⟩ := proposition69 H E hH hE hHp hEp R hR ε hε hI b b' hb hb'
    have hmε : ENNReal.ofReal (2 * ε) = 2 * ENNReal.ofReal ε := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [← hmε]
    unfold dInf
    refine iSup_le fun i => sup_le (tsub_le_iff_right.mpr ?_) (tsub_le_iff_right.mpr ?_)
    · rw [add_comm]
      exact prFinite_shift hb hb' hHp m hu (fun j =>
        length_add_of_matching (hb.1 j).1 (hb'.1 (m j)).1 hε (hm j).1 (hm j).2) i
    · rw [add_comm]
      apply prFinite_shift hb' hb hEp m.symm hu' _ i
      intro j
      have h := hm (m.symm j)
      simp only [Equiv.apply_symm_apply, he (lo (b (m.symm j))) (lo (b' j)),
        he (hi (b (m.symm j))) (hi (b' j))] at h
      exact length_add_of_matching (hb'.1 j).1 (hb.1 (m.symm j)).1 hε h.1 h.2
  unfold dCI
  simp_rw [ENNReal.mul_iInf_of_ne (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
  exact le_iInf fun R => le_iInf fun hR => le_iInf fun ε => le_iInf fun hε =>
    le_iInf fun hI => bound R hR ε hε (by simpa using hI)

private theorem prune_interleaved_aux (H : ℝ → Clustering X) (E : ℝ → Clustering Y)
    (hH : Monotone H) (hE : Monotone E) (R : Set (X × Y)) (hR : IsCorr R) (ε : ℝ)
    (hI : InterleavedWrt H E R ε) (τ : ℝ) (hτ : 0 ≤ τ) :
    InterleavedWrt (prune H (ENNReal.ofReal τ)) (prune E (ENNReal.ofReal τ)) R ε := by
  have forward {S T : Type} {K : ℝ → Clustering S} {L : ℝ → Clustering T} {W : Type}
      (p : W → S) (q : W → T) (hp : Function.Surjective p) (hq : Function.Surjective q)
      (hL : Monotone L) (hm : ∀ r, (K r).comap p ≤ (L (r + ε)).comap q) (r : ℝ) :
      (prune K (ENNReal.ofReal τ) r).comap p ≤
        (prune L (ENNReal.ofReal τ) (r + ε)).comap q := by
    rintro C ⟨A, hA, rfl, hAn⟩
    simp only [prune, ENNReal.ofReal_ne_top, ite_false, ENNReal.toReal_ofReal hτ,
      Clustering.sub, mem_ofPred_eq] at hA ⊢
    obtain ⟨hA, B, hB, hBA⟩ := hA
    obtain ⟨b, hb⟩ := (K (r - τ)).nonempty B hB
    obtain ⟨w, hw⟩ := hp b
    have hwB : w ∈ p ⁻¹' B := by simpa [hw] using hb
    obtain ⟨_, ⟨A', hA', rfl, hA'n⟩, hAA'⟩ := hm r _ ⟨A, hA, rfl, hAn⟩
    obtain ⟨_, ⟨B', hB', rfl, _⟩, hBB'⟩ := hm (r - τ) _ ⟨B, hB, rfl, ⟨w, hwB⟩⟩
    have ht : r - τ + ε = r + ε - τ := by ring
    rw [ht] at hB'
    obtain ⟨D, hD, hB'D⟩ := hL (by linarith : r + ε - τ ≤ r + ε) B' hB'
    have he : D = A' := by
      by_contra hne
      exact (Set.disjoint_left.mp ((L (r + ε)).disjoint D hD A' hA' hne))
        (hB'D (hBB' hwB)) (hAA' (hBA hwB))
    exact ⟨q ⁻¹' A', ⟨A', ⟨hA', B', hB', he ▸ hB'D⟩, rfl, hA'n⟩, hAA'⟩
  let p := fun w : R => w.1.1
  let q := fun w : R => w.1.2
  have hp : Function.Surjective p := fun x => by
    obtain ⟨y, h⟩ := hR.1 x
    exact ⟨⟨(x, y), h⟩, rfl⟩
  have hq : Function.Surjective q := fun y => by
    obtain ⟨x, h⟩ := hR.2 y
    exact ⟨⟨(x, y), h⟩, rfl⟩
  exact fun r => ⟨forward p q hp hq hE (fun t => (hI t).1) r,
    forward q p hq hp hH (fun t => (hI t).2) r⟩

private theorem prune_mono_aux {H : ℝ → Clustering X} (hH : Monotone H) {τ : ℝ}
    (hτ : 0 ≤ τ) : Monotone (prune H (ENNReal.ofReal τ)) := by
  intro r s hrs C hC
  simp only [prune, ENNReal.ofReal_ne_top, ite_false, ENNReal.toReal_ofReal hτ,
    Clustering.sub, mem_ofPred_eq] at hC ⊢
  obtain ⟨hC, A, hA, hAC⟩ := hC
  obtain ⟨D, hD, hCD⟩ := hH hrs C hC
  obtain ⟨B, hB, hAB⟩ := hH (sub_le_sub_right hrs τ) A hA
  obtain ⟨D', hD', hBD'⟩ := hH (sub_le_self s hτ) B hB
  obtain ⟨x, hx⟩ := (H (r - τ)).nonempty A hA
  have he : D' = D := by
    by_contra hne
    exact (Set.disjoint_left.mp ((H s).disjoint D' hD' D hD hne))
      (hBD' (hAB hx)) (hCD (hAC hx))
  exact ⟨D, ⟨hD, B, hB, he ▸ hBD'⟩, hCD⟩

/-- Lemma 81. For essentially finite hierarchical clusterings,
`d_∞(Pr(H), Pr(E)) ≤ 2 d_CI(H, E)`. -/
theorem lemma81 (H : ℝ → Clustering X) (E : ℝ → Clustering Y) (hH : Monotone H)
    (hE : Monotone E) (hHf : IsEssFinite H) (hEf : IsEssFinite E) :
    dInf (pr H) (pr E) ≤ 2 * dCI H E := by
  have hprune {τ : ℝ} (hτ : 0 < τ) :
      dCI (prune H (ENNReal.ofReal τ)) (prune E (ENNReal.ofReal τ)) ≤ dCI H E := by
    unfold dCI
    refine le_iInf fun R => le_iInf fun hR => le_iInf fun ε => le_iInf fun hε =>
      le_iInf fun hI => ?_
    have hI' : InterleavedWrt H E R ε := by simpa using hI
    have h := prune_interleaved_aux H E hH hE R hR ε hI' τ hτ.le
    exact iInf_le_of_le R (iInf_le_of_le hR (iInf_le_of_le ε (iInf_le_of_le hε
      (iInf_le _ (by simpa using h)))))
  have bound {τ : ℝ} (hτ : 0 < τ) (i : ℕ) :=
    (le_iSup (fun j =>
      (prFinite (prune H (ENNReal.ofReal τ)) j - prFinite (prune E (ENNReal.ofReal τ)) j) ⊔
      (prFinite (prune E (ENNReal.ofReal τ)) j - prFinite (prune H (ENNReal.ofReal τ)) j)) i).trans
      ((lemma78 _ _ (prune_mono_aux hH hτ.le) (prune_mono_aux hE hτ.le) (hHf τ hτ)
        (hEf τ hτ)).trans (mul_le_mul_of_nonneg_left (hprune hτ) bot_le))
  unfold dInf
  apply iSup_le
  intro i
  apply sup_le
  · rw [tsub_le_iff_right]
    exact iSup_le fun τ => iSup_le fun hτ =>
      (tsub_le_iff_right.mp ((le_sup_left).trans (bound hτ i))).trans
        (add_le_add_right (le_iSup_of_le τ (le_iSup
          (fun _ : 0 < τ => prFinite (prune E (ENNReal.ofReal τ)) i) hτ)) _)
  · rw [tsub_le_iff_right]
    exact iSup_le fun τ => iSup_le fun hτ =>
      (tsub_le_iff_right.mp ((le_sup_right).trans (bound hτ i))).trans
        (add_le_add_right (le_iSup_of_le τ (le_iSup
          (fun _ : 0 < τ => prFinite (prune H (ENNReal.ofReal τ)) i) hτ)) _)

private theorem pc_U_mono {H : ℝ → Clustering X} (hH : Monotone H) {a b : Cl H}
    (hab : a.1 ≤ b.1 ∧ a.2.1 ⊆ b.2.1) :
    PC.U (Quot.mk (pcRel H) a) ⊆ PC.U (Quot.mk (pcRel H) b) := by
  rintro x ⟨c, hc, hx⟩
  rcases le_total c.1 a.1 with hca | hac
  · have h := pcRel_of_quot_eq_le hH hc hca
    exact ⟨b, rfl, hab.2 (h.2.1 hx)⟩
  · have h := pcRel_of_quot_eq_le hH hc.symm hac
    by_cases hcb : c.1 ≤ b.1
    · exact ⟨b, rfl, (nodeLe_of_common hH ⟨h.1, h.2.1⟩ hab hcb).2 hx⟩
    · have hbc := nodeLe_of_common hH hab ⟨h.1, h.2.1⟩ (le_of_not_ge hcb)
      have h' := pcRel_sub hH h (nodeLe_refl a) hab hbc
      exact ⟨c, hc.trans (Quot.sound h'), hx⟩

private theorem pc_strict_descendant {H : ℝ → Clustering X} (hH : Monotone H)
    {a d : Cl H} (hs : PC.U (Quot.mk (pcRel H) d) ⊆ PC.U (Quot.mk (pcRel H) a))
    (hne : Quot.mk (pcRel H) d ≠ Quot.mk (pcRel H) a) : d.1 ≤ a.1 ∧ d.2.1 ⊆ a.2.1 := by
  obtain ⟨x, hx⟩ := (H d.1).nonempty _ d.2.2
  obtain ⟨c, hc, hxc⟩ := hs ⟨d, rfl, hx⟩
  have hdc : d.1 ≤ c.1 := by
    by_contra! h
    have hh := pc_U_mono hH (nodeLe_of_point hH h.le hxc hx)
    exact hne ((lemma110 H hH _ _).2 (hs.antisymm (hc ▸ hh)))
  have hdc' := nodeLe_of_point hH hdc hx hxc
  rcases le_total c.1 a.1 with hca | hac
  · have h := pcRel_of_quot_eq_le hH hc hca
    exact nodeLe_trans hdc' ⟨h.1, h.2.1⟩
  · have h := pcRel_of_quot_eq_le hH hc.symm hac
    by_cases hda : d.1 ≤ a.1
    · let u : Cl H := ⟨a.1, (nodeUp_exists hH d a.1 hda).choose⟩
      have hdu : d.1 ≤ u.1 ∧ d.2.1 ⊆ u.2.1 := nodeUp_le hH d a.1 hda
      have huc := nodeLe_of_common hH hdu hdc' hac
      have he : u = a := pcRel_uniq h (c := u) (d := a)
        (show a.1 ≤ u.1 from le_rfl) rfl huc ⟨h.1, h.2.1⟩
      exact he ▸ hdu
    · have hda' := le_of_not_ge hda
      let u : Cl H := ⟨d.1, (nodeUp_exists hH a d.1 hda').choose⟩
      have hau : a.1 ≤ u.1 ∧ a.2.1 ⊆ u.2.1 := nodeUp_le hH a d.1 hda'
      have huc := nodeLe_of_common hH hau ⟨h.1, h.2.1⟩ hdc
      have he : d = u := pcRel_uniq h hda' rfl hdc' huc
      have had : a.1 ≤ d.1 ∧ a.2.1 ⊆ d.2.1 := he.symm ▸ hau
      have hrel := pcRel_sub hH h (nodeLe_refl a) had hdc'
      exact (hne (Quot.sound hrel).symm).elim

private theorem leaf_ancestor_exists {H : ℝ → Clustering X} (hH : Monotone H)
    (hHf : IsFiniteHC H) (a : Cl H) : ∃ d : Cl H, (Quot.mk (pcRel H) d) ∈ leaves H ∧
      d.1 ≤ a.1 ∧ d.2.1 ⊆ a.2.1 := by
  letI : Finite (PC H) := hHf
  let A : Set (PC H) := {D | ∃ d : Cl H, Quot.mk (pcRel H) d = D ∧
    d.1 ≤ a.1 ∧ d.2.1 ⊆ a.2.1}
  obtain ⟨C, ⟨c, hc, hca⟩, hmin⟩ := (Set.toFinite A).exists_minimalFor PC.U A
    ⟨Quot.mk (pcRel H) a, a, rfl, nodeLe_refl a⟩
  refine ⟨c, hc.symm ▸ ?_, hca⟩
  intro D hDC
  by_contra hne
  induction D using Quot.inductionOn with
  | _ d =>
    have hdc := pc_strict_descendant hH (hc.symm ▸ hDC) (hc.symm ▸ hne)
    have hdA : Quot.mk (pcRel H) d ∈ A := ⟨d, rfl, nodeLe_trans hdc hca⟩
    exact hne ((lemma110 H hH _ _).2 (hDC.antisymm (hmin hdA hDC)))

private theorem intervalLength_mono_aux {I K : Set ℝ} (h : I ⊆ K) :
    intervalLength I ≤ intervalLength K := by
  classical
  by_cases hi : I.Nonempty
  · have hk := hi.mono h
    by_cases hb : BddAbove K ∧ BddBelow K
    · rw [intervalLength, if_pos hi, if_pos ⟨hb.1.mono h, hb.2.mono h⟩,
        intervalLength, if_pos hk, if_pos hb]
      exact ENNReal.ofReal_le_ofReal (sub_le_sub (csSup_le_csSup hb.1 hi h)
        (csInf_le_csInf hb.2 hi h))
    · simp [intervalLength, hk, hb]
  · simp [intervalLength, hi]

private theorem leaf_barcode_aux {H : ℝ → Clustering X} (hH : Monotone H)
    (hHf : IsFiniteHC H) : ∃ B : leaves H → Set ℝ, IsBarcode H (leaves H) B ∧
      (∀ C : leaves H, C.1.life ⊆ B C) ∧
      ∀ (C : leaves H) {t : ℝ}, t ∈ B C → t ∉ C.1.life →
        (∀ s ∈ C.1.life, s ≤ t) ∧ ∃ D : leaves H, B D ⊆ Iic t ∧
          (∀ u ∈ B D, ∃ r ∈ C.1.life, r ≤ u) := by
  letI : Finite (PC H) := hHf
  let A (a : Cl H) : Set (leaves H) := {C | ∃ d : Cl H, Quot.mk (pcRel H) d = C.1 ∧
    d.1 ≤ a.1 ∧ d.2.1 ⊆ a.2.1}
  let ray (C : leaves H) : Set ℝ := {t | ∃ r ∈ C.1.life, r ≤ t}
  let R := fun _ _ : leaves H => False
  letI : WellFounded R := ⟨fun a => Acc.intro a fun _ h => False.elim h⟩
  let O : LinearOrder (leaves H) := WellFounded.wellOrderExtension R
  let better (C D : leaves H) := ray D ⊆ ray C ∧ (ray C ⊆ ray D → O.le C D)
  have anti {C D : leaves H} (hCD : better C D) (hDC : better D C) : C = D :=
    @le_antisymm _ O.toPartialOrder _ _ (hCD.2 hDC.1) (hDC.2 hCD.1)
  have ray_total (C D : leaves H) : ray C ⊆ ray D ∨ ray D ⊆ ray C := by
    by_cases h : ray C ⊆ ray D
    · exact Or.inl h
    · change ¬ (∀ t ∈ ray C, t ∈ ray D) at h
      push Not at h
      obtain ⟨t, ht, hnt⟩ := h
      right
      intro u hu
      have htu : t ≤ u := by
        by_contra! hlu
        obtain ⟨r, hr, hru⟩ := hu
        exact hnt ⟨r, hr, hru.trans hlu.le⟩
      obtain ⟨r, hr, hrt⟩ := ht
      exact ⟨r, hr, hrt.trans htu⟩
  have choose_win (a : Cl H) : ∃ C ∈ A a, ∀ D ∈ A a, better C D := by
    obtain ⟨d, hd, hda⟩ := leaf_ancestor_exists hH hHf a
    have hn : (A a).Nonempty := ⟨⟨Quot.mk (pcRel H) d, hd⟩, d, rfl, hda⟩
    obtain ⟨C, hC, hmax⟩ := (Set.toFinite (A a)).exists_maximalFor ray (A a) hn
    let S := {D ∈ A a | ray D = ray C}
    have hS : S.Nonempty := ⟨C, hC, rfl⟩
    obtain ⟨E, ⟨hEA, hEC⟩, hmin⟩ := (WellFounded.wellOrderExtension.wellFounded_lt R).has_min S hS
    refine ⟨E, hEA, fun D hD => ⟨?_, ?_⟩⟩
    · rw [hEC]
      rcases ray_total C D with h | h
      · exact hmax hD h
      · exact h
    · intro hED
      have hCD : ray C ⊆ ray D := hEC ▸ hED
      exact @le_of_not_gt _ O _ _ (hmin D ⟨hD, (hmax hD hCD).antisymm hCD⟩)
  choose win hwin hw using choose_win
  have amono {a b : Cl H} (hab : a.1 ≤ b.1 ∧ a.2.1 ⊆ b.2.1) : A a ⊆ A b := by
    rintro C ⟨d, hd, hda⟩
    exact ⟨d, hd, nodeLe_trans hda hab⟩
  have wins_below {a b : Cl H} (hab : a.1 ≤ b.1 ∧ a.2.1 ⊆ b.2.1)
      (h : win b ∈ A a) : win a = win b := anti (hw a _ h) (hw b _ (amono hab (hwin a)))
  have eligible {a e : Cl H} {C : leaves H} (hC : C ∈ A a)
      (he : Quot.mk (pcRel H) e = C.1) (hea : e.1 ≤ a.1) :
      e.1 ≤ a.1 ∧ e.2.1 ⊆ a.2.1 := by
    obtain ⟨d, hd, hda⟩ := hC
    rcases le_total e.1 d.1 with hed | hde
    · have h := pcRel_of_quot_eq_le hH (he.trans hd.symm) hed
      exact nodeLe_trans ⟨h.1, h.2.1⟩ hda
    · have h := pcRel_of_quot_eq_le hH (hd.trans he.symm) hde
      exact nodeLe_of_common hH ⟨h.1, h.2.1⟩ hda hea
  have compare {a b : Cl H} {C : leaves H} (ha : C ∈ A a) (hb : C ∈ A b)
      (hab : a.1 ≤ b.1) : a.1 ≤ b.1 ∧ a.2.1 ⊆ b.2.1 := by
    obtain ⟨e, he, hea⟩ := ha
    exact nodeLe_of_common hH hea (eligible hb he (hea.1.trans hab)) hab
  let B (C : leaves H) : Set ℝ := {r | ∃ a : Cl H, a.1 = r ∧ win a = C}
  have life_mem (C : leaves H) : C.1.life ⊆ B C := by
    rintro r ⟨a, ha, rfl⟩
    refine ⟨a, rfl, ?_⟩
    obtain ⟨d, hd, hda⟩ := hwin a
    exact Subtype.ext (hd.symm.trans (C.2 _ (ha ▸ pc_U_mono hH hda)))
  have bar_ne (C : leaves H) : (C.1.life).Nonempty := by
    obtain ⟨a, ha⟩ := Quot.exists_rep C.1
    exact ⟨a.1, a, ha, rfl⟩
  have take_at {a : Cl H} {r : ℝ} (hr : r ≤ a.1) (h : r ∈ ray (win a)) :
      ∃ e : Cl H, e.1 = r ∧ e.2.1 ⊆ a.2.1 ∧ win e = win a := by
    obtain ⟨u, ⟨d, hd, rfl⟩, hdr⟩ := h
    let e : Cl H := ⟨r, (nodeUp_exists hH d r hdr).choose⟩
    have hde : d.1 ≤ e.1 ∧ d.2.1 ⊆ e.2.1 := nodeUp_le hH d r hdr
    have hea := nodeLe_of_common hH hde (eligible (hwin a) hd (hdr.trans hr)) hr
    exact ⟨e, rfl, hea.2, wins_below hea ⟨d, hd, hde⟩⟩
  refine ⟨B, ⟨fun C => ⟨(bar_ne C).mono (life_mem C), ⟨?_⟩⟩, ?_⟩, life_mem, ?_⟩
  · rintro r ⟨a, rfl, ha⟩ s ⟨b, rfl, hb⟩ t ⟨hrt, hts⟩
    obtain ⟨d, hd, hda⟩ := hwin a
    have ht : t ∈ ray (win b) := ⟨d.1, ⟨d, (ha.trans hb.symm) ▸ hd, rfl⟩, hda.1.trans hrt⟩
    obtain ⟨e, he, _, he'⟩ := take_at hts ht
    exact ⟨e, he, he'.trans hb⟩
  · intro r s hrs
    unfold rk
    let f : {C : Set X // C ∈ (H s).clusters ∧ ∃ D ∈ (H r).clusters, D ⊆ C} →
        {j : leaves H // r ∈ B j ∧ s ∈ B j} := fun C => by
      let a : Cl H := ⟨s, C.1, C.2.1⟩
      refine ⟨win a, ?_, a, rfl, rfl⟩
      obtain ⟨D, hD, hDC⟩ := C.2.2
      obtain ⟨d, hd, hda⟩ := leaf_ancestor_exists hH hHf (⟨r, D, hD⟩ : Cl H)
      let L : leaves H := ⟨Quot.mk (pcRel H) d, hd⟩
      have hL : L ∈ A a := ⟨d, rfl, nodeLe_trans hda ⟨hrs, hDC⟩⟩
      have hr : r ∈ ray (win a) := (hw a L hL).1 ⟨d.1, ⟨d, rfl, rfl⟩, hda.1⟩
      obtain ⟨e, he, _, he'⟩ := take_at hrs hr
      exact ⟨e, he, he'⟩
    apply Set.encard_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
    · intro C D hCD
      let a : Cl H := ⟨s, C.1, C.2.1⟩
      let b : Cl H := ⟨s, D.1, D.2.1⟩
      have he : win a = win b := congrArg Subtype.val hCD
      have hab := compare (hwin a) (he.symm ▸ hwin b) (show a.1 ≤ b.1 from le_rfl)
      have he' := node_eq_of_upper hab (nodeLe_refl a) (show b.1 = a.1 from rfl)
      exact Subtype.ext (congrArg (fun d : Cl H => d.2.1) he'.symm)
    · rintro ⟨j, ⟨a, ha, hja⟩, ⟨b, hb, hjb⟩⟩
      subst r
      subst s
      have hab := compare (hwin a) ((hjb.trans hja.symm) ▸ hwin b) hrs
      refine ⟨⟨b.2.1, b.2.2, a.2.1, a.2.2, hab.2⟩, Subtype.ext ?_⟩
      rcases b with ⟨s, D⟩
      exact hjb
  · intro C t ht hnt
    obtain ⟨a, rfl, hCa⟩ := ht
    obtain ⟨c, hc, hca⟩ := hCa ▸ hwin a
    refine ⟨?_, ?_⟩
    · rintro s ⟨d, hd, rfl⟩
      by_contra! h
      have hc' := pcRel_of_quot_eq_le hH (hc.trans hd.symm) (hca.1.trans h.le)
      have ha' := nodeLe_of_common hH hca ⟨hc'.1, hc'.2.1⟩ h.le
      have hrel := pcRel_sub hH hc' (nodeLe_refl c) hca ha'
      exact hnt ⟨a, (Quot.sound hrel).symm.trans hc, rfl⟩
    have hnrel : ¬ pcRel H c a := fun h => hnt ⟨a, (Quot.sound h).symm.trans hc, rfl⟩
    have hnuniq : ¬ ∀ q ∈ Icc c.1 a.1, ∃! D, D ∈ (H q).clusters ∧ D ⊆ a.2.1 :=
      fun h => hnrel ⟨hca.1, hca.2, h⟩
    push Not at hnuniq
    obtain ⟨q, hq, hnq⟩ := hnuniq
    let e : Cl H := ⟨q, (nodeUp_exists hH c q hq.1).choose⟩
    have hce : c.1 ≤ e.1 ∧ c.2.1 ⊆ e.2.1 := nodeUp_le hH c q hq.1
    have hea := nodeLe_of_common hH hce hca hq.2
    have hex : ∃ F, F ∈ (H q).clusters ∧ F ⊆ a.2.1 ∧ F ≠ e.2.1 := by
      by_contra! h
      exact hnq ⟨e.2.1, ⟨e.2.2, hea.2⟩, fun F hF => h F hF.1 hF.2⟩
    obtain ⟨F, hF, hFa, hFe⟩ := hex
    let f : Cl H := ⟨q, F, hF⟩
    let D := win f
    have hfa : f.1 ≤ a.1 ∧ f.2.1 ⊆ a.2.1 := ⟨hq.2, hFa⟩
    have hDa : D ∈ A a := amono hfa (hwin f)
    have hCD : C ≠ D := by
      intro he
      have heq := compare (show C ∈ A e from ⟨c, hc, hce⟩) (he.symm ▸ hwin f)
        (show e.1 ≤ f.1 from le_rfl)
      have hef := node_eq_of_upper heq (nodeLe_refl e) (show f.1 = e.1 from rfl)
      exact hFe (congrArg (fun d : Cl H => d.2.1) hef)
    refine ⟨D, ?_, ?_⟩
    · rintro u ⟨g, rfl, hg⟩
      change g.1 ≤ a.1
      by_contra! h
      have hag := compare hDa (hg ▸ hwin g) h.le
      have he := wins_below hag (hg.symm ▸ hDa)
      exact hCD (hCa.symm.trans (he.trans hg))
    · rintro u ⟨g, rfl, hg⟩
      have hr : g.1 ∈ ray D := by
        obtain ⟨d, hd, hdg⟩ := hg ▸ hwin g
        exact ⟨d.1, ⟨d, hd, rfl⟩, hdg.1⟩
      exact (hCa ▸ (hw a D hDa)).1 hr

/-- Corollary 118. For a finite hierarchical clustering, the shortest leaf and the shortest bar
have the same length. -/
theorem corollary118 (H : ℝ → Clustering X) (hH : Monotone H) (hHf : IsFiniteHC H)
    (hne : ∃ r, (H r).clusters.Nonempty) {J : Type} (b : J → Set ℝ) (hb : IsBarcode H J b) :
    ⨅ C ∈ leaves H, intervalLength C.life = ⨅ j, intervalLength (b j) := by
  obtain ⟨B, hB, hInc, hComp⟩ := leaf_barcode_aux hH hHf
  obtain ⟨e, he⟩ := theorem67_unique H hH (finiteHC_pointwise hH hHf) B b hB hb
  have heq : (⨅ j, intervalLength (b j)) = ⨅ C, intervalLength (B C) := by
    apply le_antisymm
    · exact le_iInf fun C => he C ▸ iInf_le (fun j => intervalLength (b j)) (e C)
    · refine le_iInf fun j => ?_
      obtain ⟨C, rfl⟩ := e.surjective j
      rw [he C]
      exact iInf_le _ C
  rw [heq]
  apply le_antisymm
  · refine le_iInf fun C => ?_
    exact ((iInf_le _ C.1).trans (iInf_le _ C.2)).trans (intervalLength_mono_aux (hInc C))
  · refine le_iInf fun C => le_iInf fun hC => ?_
    let L : leaves H := ⟨C, hC⟩
    let v := ⨅ D, intervalLength (B D)
    change v ≤ intervalLength C.life
    have hv (D : leaves H) : v ≤ intervalLength (B D) := iInf_le _ D
    by_contra! hlt
    have hn : C.life.Nonempty := by
      obtain ⟨a, ha⟩ := Quot.exists_rep C
      exact ⟨a.1, a, ha, rfl⟩
    have hbdd : BddAbove C.life ∧ BddBelow C.life := by
      by_contra h
      simpa [intervalLength, hn, h] using hlt
    have hlen : intervalLength C.life = ENNReal.ofReal (sSup C.life - sInf C.life) := by
      simp [intervalLength, hn, hbdd]
    have hlohi : sInf C.life ≤ sSup C.life := by
      obtain ⟨r, hr⟩ := hn
      exact (csInf_le hbdd.2 hr).trans (le_csSup hbdd.1 hr)
    obtain ⟨z, hz, hzv⟩ := exists_between hlt
    rw [hlen] at hz
    have hreal : sSup C.life - sInf C.life < z.toReal :=
      (ENNReal.ofReal_lt_iff_lt_toReal (sub_nonneg.mpr hlohi) hzv.ne_top).mp hz
    have hex : ∃ t ∈ B L, t ∉ C.life := by
      by_contra! h
      exact (not_le_of_gt hlt) ((hv L).trans (intervalLength_mono_aux h))
    obtain ⟨t, ht, hnt⟩ := hex
    have hs : sSup C.life ≤ t := csSup_le hn (hComp L ht hnt).1
    let q := min t ((sSup C.life + (z.toReal + sInf C.life)) / 2)
    have hsq : sSup C.life ≤ q := le_min hs (by linarith)
    have hqz : q - sInf C.life < z.toReal := by
      dsimp [q]
      linarith [min_le_right t ((sSup C.life + (z.toReal + sInf C.life)) / 2)]
    have hqB : q ∈ B L := by
      obtain ⟨r, hr⟩ := hn
      exact (hB.1 L).2.out (hInc L hr) ht
        ⟨(le_csSup hbdd.1 hr).trans hsq, min_le_left ..⟩
    have hqN : q ∉ C.life := by
      rcases min_cases t ((sSup C.life + (z.toReal + sInf C.life)) / 2) with h | h
      · have he : q = t := h.1
        rwa [he]
      · intro hh
        have hle := le_csSup hbdd.1 hh
        have he : q = (sSup C.life + (z.toReal + sInf C.life)) / 2 := h.1
        linarith
    obtain ⟨_, D, hD, hD'⟩ := hComp L hqB hqN
    have hsub : B D ⊆ Icc (sInf C.life) q := by
      intro u hu
      obtain ⟨r, hr, hru⟩ := hD' u hu
      exact ⟨(csInf_le hbdd.2 hr).trans hru, hD hu⟩
    have hle : intervalLength (B D) ≤ ENNReal.ofReal (q - sInf C.life) := by
      have hba : BddAbove (B D) := ⟨q, fun _ hu => (hsub hu).2⟩
      have hbb : BddBelow (B D) := ⟨sInf C.life, fun _ hu => (hsub hu).1⟩
      have hne' := (hB.1 D).1
      rw [intervalLength, ite_eq_left hne', ite_eq_left (show BddAbove (B D) ∧ BddBelow (B D) from ⟨hba, hbb⟩)]
      exact ENNReal.ofReal_le_ofReal (sub_le_sub (csSup_le hne' fun _ hu => (hsub hu).2)
        (le_csInf hne' fun _ hu => (hsub hu).1))
    exact (not_lt_of_ge ((hv D).trans hle))
      ((ENNReal.ofReal_lt_iff_lt_toReal (sub_nonneg.mpr (hlohi.trans hsq))
        hzv.ne_top).mpr hqz |>.trans hzv)

private theorem clustering_eq_of_clusters {K L : Clustering X} (h : K.clusters = L.clusters) :
    K = L := by
  cases K
  cases L
  cases h
  rfl

private theorem prune_top_aux {H : ℝ → Clustering X} {τ r : ℝ} (hτ : 0 ≤ τ)
    (h₁ : H r = top X) (h₂ : H (r - τ) = top X) :
    prune H (ENNReal.ofReal τ) r = top X := by
  simp only [prune, ENNReal.ofReal_ne_top, ite_false, ENNReal.toReal_ofReal hτ, h₁, h₂]
  apply clustering_eq_of_clusters
  ext C
  change (C ∈ (top X).clusters ∧ ∃ D ∈ (top X).clusters, D ⊆ C) ↔ C ∈ (top X).clusters
  exact ⟨And.left, fun h => ⟨h, C, h, subset_rfl⟩⟩

private theorem finite_prune_of_qtame {H : ℝ → Clustering X} (hH : Monotone H) {τ : ℝ}
    (hτ : 0 < τ) (hq : ∀ u v : ℝ, u < v →
      {C | C ∈ (H v).clusters ∧ ∃ D ∈ (H u).clusters, D ⊆ C}.Finite)
    (s t : ℝ) (hs : ∀ r ≤ s, prune H (ENNReal.ofReal τ) r = bot X)
    (ht : ∀ r ≥ t, prune H (ENNReal.ofReal τ) r = top X) :
    IsFiniteHC (prune H (ENNReal.ofReal τ)) := by
  let K := prune H (ENNReal.ofReal τ)
  have hs' (r : ℝ) (hr : r ≤ s) : K r = bot X := hs r hr
  have ht' (r : ℝ) (hr : t ≤ r) : K r = top X := ht r hr
  have hK : Monotone K := prune_mono_aux hH hτ.le
  let O (q : ℝ) := Ioo q (q + τ / 2)
  let f (a : Cl K) : PC K := Quot.mk _ a
  let S (q : ℝ) : Set (PC K) := f '' {a | a.1 ∈ O q}
  have hS (q : ℝ) : (S q).Finite := by
    let A := {C | C ∈ (H q).clusters ∧ ∃ D ∈ (H (q - τ / 2)).clusters, D ⊆ C}
    haveI : Finite A := (hq _ _ (by linarith)).to_subtype
    let sig (a : Cl K) : Set A := {C | C.1 ⊆ a.2.1}
    have mark (a : Cl K) (ha : a.1 ∈ O q) : (sig a).Nonempty := by
      have har : a.1 - τ ≤ q - τ / 2 := by linarith [ha.2]
      have hqr : q - τ / 2 ≤ q := by linarith
      have ha' := a.2.2
      change a.2.1 ∈ (prune H (ENNReal.ofReal τ) a.1).clusters at ha'
      simp only [prune, ENNReal.ofReal_ne_top, ite_false, ENNReal.toReal_ofReal hτ.le,
        Clustering.sub, mem_ofPred_eq] at ha'
      obtain ⟨ha', B, hB, hBa⟩ := ha'
      obtain ⟨D, hD, hBD⟩ := hH har B hB
      obtain ⟨C, hC, hDC⟩ := hH hqr D hD
      obtain ⟨E, hE, hCE⟩ := hH ha.1.le C hC
      have he := cluster_eq_of_subsets hE ha' ((H (a.1 - τ)).nonempty B hB)
        (hBD.trans (hDC.trans hCE)) hBa
      refine ⟨⟨C, hC, D, hD, hDC⟩, ?_⟩
      change C ⊆ a.2.1
      rwa [← he]
    have comp {a b : Cl K} (hab : a.1 ≤ b.1) {W : A} (haW : W ∈ sig a) (hbW : W ∈ sig b) :
        a.1 ≤ b.1 ∧ a.2.1 ⊆ b.2.1 := by
      obtain ⟨x, hx⟩ := (H q).nonempty _ W.2.1
      exact nodeLe_of_point hK hab (haW hx) (hbW hx)
    have rel {a b : Cl K} (ha : a.1 ∈ O q) (hb : b.1 ∈ O q)
        (hab : a.1 ≤ b.1) (he : sig a = sig b) : f a = f b := by
      obtain ⟨W, hW⟩ := mark a ha
      have hab' := comp hab hW (he ▸ hW)
      apply Quot.sound
      apply pcRel_intro hK hab'
      intro c d hc hcd hcb hdb
      have lift (e : Cl K) (hae : a.1 ≤ e.1) (heb : e.1 ≤ b.1)
          (hsub : e.2.1 ⊆ b.2.1) : a.1 ≤ e.1 ∧ a.2.1 ⊆ e.2.1 := by
        obtain ⟨V, hV⟩ := mark e ⟨ha.1.trans_le hae, heb.trans_lt hb.2⟩
        have hvb : V ∈ sig b := hV.trans hsub
        exact comp hae (he.symm ▸ hvb) hV
      exact node_eq_of_upper (lift c hc hcb.1 hcb.2)
        (lift d (hcd ▸ hc) hdb.1 hdb.2) hcd
    let rep (z : S q) := z.2.choose
    have hrep (z : S q) : (rep z).1 ∈ O q ∧ f (rep z) = z.1 := z.2.choose_spec
    let g (z : S q) := sig (rep z)
    haveI : Finite (S q) := Finite.of_injective g (by
      intro z w he
      apply Subtype.ext
      rcases le_total (rep z).1 (rep w).1 with h | h
      · exact (hrep z).2.symm.trans ((rel (hrep z).1 (hrep w).1 h he).trans (hrep w).2)
      · exact (hrep z).2.symm.trans ((rel (hrep w).1 (hrep z).1 h he.symm).symm.trans (hrep w).2))
    exact Set.toFinite _
  let T : Set (PC K) := f '' {a | a.1 = t}
  have hT : T.Finite := by
    have hfin : (K t).clusters.Finite := by
      rw [ht' t le_rfl]
      exact (finite_singleton univ).subset (fun C hC => hC.1)
    letI : Finite (K t).clusters := hfin.to_subtype
    apply (Set.finite_range (fun C : (K t).clusters => f ⟨t, C⟩)).subset
    rintro _ ⟨⟨r, C⟩, hr, rfl⟩
    change r = t at hr
    subst r
    exact ⟨C, rfl⟩
  have hcover : Icc s t ⊆ ⋃ q, O q := by
    intro r _
    exact mem_iUnion.mpr ⟨r - τ / 4, by change r - τ / 4 < r ∧ r < r - τ / 4 + τ / 2; constructor <;> linarith⟩
  obtain ⟨Q, hQ⟩ := isCompact_Icc.elim_finite_subcover O (fun _ => isOpen_Ioo) hcover
  have hall : (Set.univ : Set (PC K)).Finite := by
    apply ((Q.finite_toSet.biUnion (fun q _ => hS q)).union hT).subset
    intro z _
    obtain ⟨a, rfl⟩ := Quot.exists_rep z
    by_cases hat : t ≤ a.1
    · right
      let b : Cl K := ⟨t, a.2.1, by exact (ht' t le_rfl).symm ▸ (ht' a.1 hat ▸ a.2.2 : a.2.1 ∈ (top X).clusters)⟩
      refine ⟨b, rfl, Quot.sound ?_⟩
      apply pcRel_intro hK (show b.1 ≤ a.1 ∧ b.2.1 ⊆ a.2.1 from ⟨hat, subset_rfl⟩)
      intro c d hc hcd hcb hdb
      have hct : c.2.1 ∈ (top X).clusters := ht' c.1 hc ▸ c.2.2
      have hdt : d.2.1 ∈ (top X).clusters := ht' d.1 (hcd ▸ hc) ▸ d.2.2
      have hce : c.2.1 = univ := hct.1
      have hde : d.2.1 = univ := hdt.1
      exact node_eq_of_upper (nodeLe_refl c) ⟨hcd.le, (hce.trans hde.symm).le⟩ hcd
    · left
      have has : s ≤ a.1 := by
        by_contra hn
        have e := a.2.2
        change a.2.1 ∈ (K a.1).clusters at e
        exact (hs' a.1 (le_of_not_ge hn) ▸ e : a.2.1 ∈ (bot X).clusters)
      obtain ⟨q, hq⟩ := mem_iUnion.mp (hQ ⟨has, le_of_not_ge hat⟩)
      obtain ⟨hq', ha⟩ := mem_iUnion.mp hq
      exact mem_iUnion.mpr ⟨q, mem_iUnion.mpr ⟨hq', a, ha, rfl⟩⟩
  exact finite_univ_iff.mp hall

private theorem lambda_low_aux (x y : ℝ) (M : MPS) {r : ℝ} (hr : r ≤ -y) :
    lamCon x y M r = bot M.carrier := by
  have hno : ¬ ∃ p ∈ Ioo (-y) (0 : ℝ), p < r :=
    fun ⟨p, hp, h⟩ => (not_lt_of_ge hr) (hp.1.trans h)
  rw [lamCon, extend, ite_eq_right (show r ∉ Ioo (-y) (0 : ℝ) from fun h => hr.not_gt h.1),
    ite_eq_right hno]

private theorem lambda_high_aux (x y : ℝ) (M : MPS) (hy : 0 < y) {r : ℝ} (hr : 0 ≤ r) :
    lamCon x y M r = top M.carrier := by
  have hex : ∃ p ∈ Ioo (-y) (0 : ℝ), p < r := ⟨-y/2, ⟨by linarith, by linarith⟩, by linarith⟩
  rw [lamCon, extend, ite_eq_right (show r ∉ Ioo (-y) (0 : ℝ) from fun h => hr.not_gt h.2),
    ite_eq_left hex]

private theorem lambda_mid_aux (x y : ℝ) (M : MPS) (hx : 0 < x) (hy : 0 < y)
    {r : ℝ} (hl : -y < r) (hr : r < 0) :
    lamCon x y M r = singleLinkage (kernelFiltration Kernel.uniform M
      (x * (1 - -r / y)) (-r)) (x * (1 - -r / y)) := by
  have hs : 0 < x * (1 - -r / y) := mul_pos hx (sub_pos.mpr ((div_lt_iff₀ hy).mpr (by linarith)))
  simp [lamCon, extend, hl, hr, kernelLinkage, lamConPt, hs]

private theorem lambda_mono_aux (x y : ℝ) (M : MPS) (hx : 0 < x) (hy : 0 < y) :
    Monotone (lamCon x y M) := by
  intro u v huv
  by_cases hv : 0 ≤ v
  · rw [lambda_high_aux x y M hy hv]
    intro C hC
    exact ⟨univ, ⟨rfl, (lamCon x y M u).nonempty C hC |>.mono (subset_univ C)⟩, subset_univ C⟩
  by_cases hu : u ≤ -y
  · rw [lambda_low_aux x y M hu]
    intro C hC
    exact hC.elim
  rw [lambda_mid_aux x y M hx hy (lt_of_not_ge hu) (huv.trans_lt (lt_of_not_ge hv)),
    lambda_mid_aux x y M hx hy ((lt_of_not_ge hu).trans_le huv) (lt_of_not_ge hv)]
  let a := x * (1 - -u / y)
  let b := x * (1 - -v / y)
  have ha : 0 < a := mul_pos hx (sub_pos.mpr ((div_lt_iff₀ hy).mpr (by linarith)))
  have hab : a ≤ b := mul_le_mul_of_nonneg_left
    (sub_le_sub_left (div_le_div_of_nonneg_right (neg_le_neg huv) hy.le) _) hx.le
  let A := kernelFiltration Kernel.uniform M a (-u)
  let B := kernelFiltration Kernel.uniform M b (-v)
  have hs : A ⊆ B := by
    intro z hz
    change ENNReal.ofReal (-u) ≤ kde Kernel.uniform M.μ a z at hz
    change ENNReal.ofReal (-v) ≤ kde Kernel.uniform M.μ b z
    refine (ENNReal.ofReal_le_ofReal (neg_le_neg huv)).trans (hz.trans ?_)
    apply MeasureTheory.lintegral_mono
    intro w
    exact ENNReal.coe_le_coe.mpr (Kernel.uniform.anti
      (Real.toNNReal_mono (div_le_div_of_nonneg_left dist_nonneg ha hab : dist z w / b ≤ dist z w / a)))
  change singleLinkage A a ≤ singleLinkage B b
  rintro C ⟨z, hz, rfl⟩
  refine ⟨_, ⟨z, hs hz, rfl⟩, ?_⟩
  intro w hw
  change Relation.EqvGen (fun p q => p ∈ B ∧ q ∈ B ∧ dist p q ≤ b) z w
  change Relation.EqvGen (fun p q => p ∈ A ∧ q ∈ A ∧ dist p q ≤ a) z w at hw
  clear hz
  induction hw with
  | rel p q h => exact .rel p q ⟨hs h.1, hs h.2.1, h.2.2.trans hab⟩
  | refl p => exact .refl p
  | symm p q _ ih => exact .symm p q ih
  | trans p q r _ _ ih₁ ih₂ => exact .trans p q r ih₁ ih₂

private theorem finite_link_aux {Y : Type} [MetricSpace Y] [CompactSpace Y]
    (A : Set Y) {t : ℝ} (ht : 0 < t) : (singleLinkage A t).clusters.Finite := by
  classical
  have ht' : 0 < t / 2 := by linarith
  obtain ⟨Q, hQ⟩ := isCompact_univ.elim_finite_subcover (fun q : Y => Metric.ball q (t / 2))
    (fun _ => Metric.isOpen_ball) (fun z _ => mem_iUnion.mpr ⟨z, Metric.mem_ball_self ht'⟩)
  let rep (C : (singleLinkage A t).clusters) := C.2.choose
  have hrep (C : (singleLinkage A t).clusters) :
      rep C ∈ A ∧ C.1 = classOf A (fun x y => dist x y ≤ t) (rep C) := C.2.choose_spec
  have cover (C : (singleLinkage A t).clusters) : ∃ q : Q, rep C ∈ Metric.ball q.1 (t / 2) := by
    obtain ⟨q, hq⟩ := mem_iUnion.mp (hQ (mem_univ (rep C)))
    obtain ⟨hq', hC⟩ := mem_iUnion.mp hq
    exact ⟨⟨q, hq'⟩, hC⟩
  let g (C : (singleLinkage A t).clusters) := (cover C).choose
  letI : Finite (singleLinkage A t).clusters := Finite.of_injective g (by
    intro C D h
    apply Subtype.ext
    have hC := Metric.mem_ball.mp (cover C).choose_spec
    have hD := Metric.mem_ball.mp (cover D).choose_spec
    change dist (rep C) (g C).1 < t/2 at hC
    change dist (rep D) (g D).1 < t/2 at hD
    rw [← h] at hD
    have hDist := dist_triangle_right (rep C) (rep D) (g C).1
    have hCD : rep D ∈ C.1 := by
      rw [(hrep C).2]
      exact Relation.EqvGen.rel _ _ ⟨(hrep C).1, (hrep D).1, by linarith⟩
    have hDD : rep D ∈ D.1 := by
      rw [(hrep D).2]
      exact Relation.EqvGen.refl _
    exact cluster_eq_of_point C.2 D.2 hCD hDD)
  exact Set.toFinite _

/-- Lemma 119, first part. `λ-link(M)` is essentially finite. -/
theorem lemma119_lambda (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (M : MPS)
    [CompactSpace M.carrier] : IsEssFinite (lamCon x y M) := by
  let H := lamCon x y M
  have hfin (v : ℝ) : (H v).clusters.Finite := by
    change (lamCon x y M v).clusters.Finite
    by_cases hv : v ≤ -y
    · rw [lambda_low_aux x y M hv]
      exact finite_empty
    by_cases hw : 0 ≤ v
    · rw [lambda_high_aux x y M hy hw]
      exact (finite_singleton univ).subset (fun C hC => hC.1)
    rw [lambda_mid_aux x y M hx hy (lt_of_not_ge hv) (lt_of_not_ge hw)]
    exact finite_link_aux _ (mul_pos hx (sub_pos.mpr ((div_lt_iff₀ hy).mpr (by linarith))))
  intro τ hτ
  apply finite_prune_of_qtame (lambda_mono_aux x y M hx hy) hτ
    (fun _ v _ => (hfin v).subset fun _ h => h.1) (-y) τ
  · intro r hr
    simp [prune, lambda_low_aux x y M hr, Clustering.sub, bot]
  · intro r hr
    exact prune_top_aux (H := H) hτ.le (lambda_high_aux x y M hy (hτ.le.trans hr))
      (lambda_high_aux x y M hy (sub_nonneg.mpr hr))

private theorem density_nonneg_aux {d : ℕ} (S : Set (Euc d)) (f : Euc d → ℝ)
    {r : ℝ} (hr : 0 ≤ r) : densityHC S f r = top S := by
  have hex : ∃ p ∈ Iio (0 : ℝ), p < r := ⟨-1, by simp, by linarith⟩
  rw [densityHC, extend, ite_eq_right (show r ∉ Iio (0 : ℝ) from not_lt.mpr hr), ite_eq_left hex]

private theorem density_mono_aux {d : ℕ} (S : Set (Euc d)) (f : Euc d → ℝ) :
    Monotone (densityHC S f) := by
  intro u v huv
  by_cases hv : v < 0
  · have hu := huv.trans_lt hv
    simp only [densityHC, extend, mem_Iio, ite_eq_left hu, ite_eq_left hv]
    rintro C ⟨x, hx, rfl⟩
    have hsub : {y : S | -u ≤ f y} ⊆ {y : S | -v ≤ f y} :=
      fun _ hy => (neg_le_neg huv).trans hy
    exact ⟨_, ⟨x, hsub hx, rfl⟩, connectedComponentIn_mono x hsub⟩
  · rw [density_nonneg_aux S f (le_of_not_gt hv)]
    intro C hC
    exact ⟨univ, ⟨rfl, (densityHC S f u).nonempty C hC |>.mono (subset_univ C)⟩, subset_univ C⟩

set_option maxHeartbeats 1000000 in
private theorem density_qtame_aux {d : ℕ} {f : Euc d → ℝ} (hf : IsDensity f)
    (u v : ℝ) (huv : u < v) :
    {C | C ∈ (densityHC (tsupport f) f v).clusters ∧
      ∃ D ∈ (densityHC (tsupport f) f u).clusters, D ⊆ C}.Finite := by
  let S := tsupport f
  by_cases hv : v < 0
  · have hu := huv.trans hv
    simp only [densityHC, extend, mem_Iio, ite_eq_left hu, ite_eq_left hv]
    let A : Set (Euc d) := {x | -u ≤ f x}
    let B : Set S := {x | -v ≤ f x}
    have positive {x : Euc d} (h : 0 < f x) : x ∈ S :=
      subset_tsupport f (show f x ≠ 0 from h.ne')
    have hAS : A ⊆ S := fun _ hx => positive ((neg_pos.mpr hu).trans_le hx)
    have hA : IsCompact A := hf.2.1.of_isClosed_subset (isClosed_le continuous_const hf.1) hAS
    have balls (a : A) : ∃ r > 0, Metric.ball a.1 r ⊆ {x | -v < f x} := by
      have ho : IsOpen {x : Euc d | -v < f x} := isOpen_lt continuous_const hf.1
      exact Metric.mem_nhds_iff.mp (ho.mem_nhds ((neg_lt_neg huv).trans_le a.2))
    choose rad hrad hradsub using balls
    let U (a : A) := Metric.ball a.1 (rad a)
    have hU : A ⊆ ⋃ a, U a := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, by
      exact Metric.mem_ball_self (hrad ⟨x, hx⟩)⟩
    obtain ⟨Q, hQ⟩ := hA.elim_finite_subcover U (fun _ => Metric.isOpen_ball) hU
    let c (a : A) : S := ⟨a, hAS a.2⟩
    let g (a : A) : Set S := connectedComponentIn B (c a)
    apply (Q.finite_toSet.image g).subset
    rintro C ⟨⟨z, hz, rfl⟩, D, ⟨x, hx, rfl⟩, hDC⟩
    have hxC := hDC (mem_connectedComponentIn hx)
    obtain ⟨a, ha⟩ := mem_iUnion.mp (hQ (show x.1 ∈ A from hx))
    obtain ⟨haQ, hxa⟩ := mem_iUnion.mp ha
    let V : Set S := Subtype.val ⁻¹' U a
    have hVS : U a ⊆ S := fun _ hy => positive ((neg_pos.mpr hv).trans (hradsub a hy))
    have hvimage : Subtype.val '' V = U a := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact hz
      · intro hy
        exact ⟨⟨y, hVS hy⟩, hy, rfl⟩
    have hVc : IsPreconnected V := by
      apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
      rw [hvimage]
      exact Metric.isPreconnected_ball
    have hVB : V ⊆ B := by
      intro z hz
      change -v ≤ f (z : Euc d)
      have hz' : (z : Euc d) ∈ Metric.ball (a : Euc d) (rad a) := hz
      have hz'' : (z : Euc d) ∈ {w : Euc d | -v < f w} := @hradsub a (z : Euc d) hz'
      change -v < f (z : Euc d) at hz''
      exact hz''.le
    have hcV : c a ∈ V := by
      change (a : Euc d) ∈ Metric.ball (a : Euc d) (rad a)
      exact Metric.mem_ball_self (x := (a : Euc d)) (hrad a)
    have hVg : V ⊆ g a := hVc.subset_connectedComponentIn (x := c a) (F := B) hcV hVB
    have hG : g a ∈ (components B).clusters := ⟨c a, @hVB (c a) hcV, rfl⟩
    have hZ : connectedComponentIn B z ∈ (components B).clusters := ⟨z, hz, rfl⟩
    have hX : x ∈ g a := @hVg x (show x ∈ V from hxa)
    exact ⟨a, haQ, cluster_eq_of_point hG hZ hX hxC⟩
  · rw [density_nonneg_aux S f (le_of_not_gt hv)]
    exact (finite_singleton univ).subset (fun C hC => hC.1.1)

/-- Lemma 119, second part. `H(f)` is essentially finite. -/
theorem lemma119_density {d : ℕ} (f : Euc d → ℝ) (hf : IsDensity f) :
    IsEssFinite (densityHC (tsupport f) f) := by
  let S := tsupport f
  let H := densityHC S f
  have hbound : BddAbove (range f) := by
    exact hf.1.bddAbove_range_of_hasCompactSupport hf.2.1
  obtain ⟨L, hL⟩ := hbound
  let s := min (-L - 1) (-1)
  have hs (r : ℝ) (hr : r ≤ s) : H r = bot S := by
    have hr' : r < 0 := by linarith [hr.trans (min_le_right (-L - 1) (-1))]
    have hnone : {x : S | -r ≤ f x} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hx' : -r ≤ f x := hx
      linarith [hL (mem_range_self x.1), hr.trans (min_le_left (-L - 1) (-1))]
    simp only [H, densityHC, extend, mem_Iio, ite_eq_left hr', hnone]
    apply clustering_eq_of_clusters
    ext A
    change (∃ x : S, x ∈ (∅ : Set S) ∧ A = connectedComponentIn ∅ x) ↔ A ∈ (bot S).clusters
    simp [bot]
  intro τ hτ
  apply finite_prune_of_qtame (density_mono_aux S f) hτ (density_qtame_aux hf) s τ
  · intro r hr
    change prune H (ENNReal.ofReal τ) r = bot S
    simp [prune, hs r hr, Clustering.sub, bot]
  · intro r hr
    exact prune_top_aux (H := H) hτ.le (density_nonneg_aux S f (hτ.le.trans hr))
      (density_nonneg_aux S f (sub_nonneg.mpr hr))

/-- Proposition 121, first part. `H_{≥τ}` and `H` are `τ`-interleaved. -/
theorem proposition121_self (H : ℝ → Clustering X) (hH : Monotone H) (τ : ℝ) (hτ : 0 ≤ τ) :
    Interleaved (prune H (ENNReal.ofReal τ)) H τ := by
  intro r
  simp only [prune, ENNReal.ofReal_ne_top, ite_false, ENNReal.toReal_ofReal hτ]
  refine ⟨?_, ?_⟩
  · intro A hA
    exact hH (by linarith : r ≤ r + τ) A hA.1
  · intro A hA
    obtain ⟨B, hB, hAB⟩ := hH (by linarith : r ≤ r + τ) A hA
    exact ⟨B, ⟨hB, A, by simpa using hA, hAB⟩, hAB⟩

/-- Proposition 121, second part. Pruning preserves `ε`-interleavings with respect to a
correspondence `R`. -/
theorem proposition121 (H : ℝ → Clustering X) (E : ℝ → Clustering Y) (hH : Monotone H)
    (hE : Monotone E) (R : Set (X × Y)) (hR : IsCorr R) (ε : ℝ) (hε : 0 ≤ ε)
    (hI : InterleavedWrt H E R ε) (τ : ℝ) (hτ : 0 ≤ τ) :
    InterleavedWrt (prune H (ENNReal.ofReal τ)) (prune E (ENNReal.ofReal τ)) R ε := by
  exact prune_interleaved_aux H E hH hE R hR ε hI τ hτ

/-- Lemma 125. `B(H_{≥τ}) = B(H)^τ`: every bar loses its first `τ`. -/
theorem lemma125 (H : ℝ → Clustering X) (hH : Monotone H) (hpf : IsPointwiseFinite H)
    {J : Type} (b : J → Set ℝ) (hb : IsBarcode H J b) (τ : ℝ) (hτ : 0 < τ) :
    IsBarcode (prune H (ENNReal.ofReal τ)) {j // ∃ r, r - τ ∈ b j ∧ r ∈ b j}
      (fun j => {r | r - τ ∈ b j.1 ∧ r ∈ b j.1}) := by
  refine ⟨fun j => ⟨j.2, ⟨?_⟩⟩, ?_⟩
  · intro r hr s hs t ht
    exact ⟨(hb.1 j.1).2.out hr.1 hs.1 ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      (hb.1 j.1).2.out hr.2 hs.2 ht⟩
  · intro r s hrs
    have hτ' := hτ.le
    have hsr : r - τ ≤ s := by linarith
    have he : rk (prune H (ENNReal.ofReal τ)) r s = rk H (r - τ) s := by
      unfold rk
      congr 1
      ext C
      change (_ ∧ _) ↔ (_ ∧ _)
      simp only [prune, ENNReal.ofReal_ne_top, ite_false, ENNReal.toReal_ofReal hτ',
        Clustering.sub, mem_ofPred_eq]
      constructor
      · rintro ⟨⟨hC, -⟩, D, ⟨-, A, hA, hAD⟩, hDC⟩
        exact ⟨hC, A, hA, hAD.trans hDC⟩
      · rintro ⟨hC, A, hA, hAC⟩
        have hra : r - τ ≤ r := by linarith
        obtain ⟨D, hD, hAD⟩ := hH hra A hA
        obtain ⟨C', hC', hDC'⟩ := hH hrs D hD
        obtain ⟨x, hx⟩ := (H (r - τ)).nonempty A hA
        have heq : C' = C := by
          by_contra hne
          exact (Set.disjoint_left.mp ((H s).disjoint C' hC' C hC hne)) (hDC' (hAD hx)) (hAC hx)
        subst C'
        obtain ⟨B, hB, hAB⟩ := hH (by linarith : r - τ ≤ s - τ) A hA
        obtain ⟨C', hC', hBC'⟩ := hH (by linarith : s - τ ≤ s) B hB
        have heq : C' = C := by
          by_contra hne
          exact (Set.disjoint_left.mp ((H s).disjoint C' hC' C hC hne)) (hBC' (hAB hx)) (hAC hx)
        subst C'
        exact ⟨⟨hC, B, hB, hBC'⟩, D, ⟨hD, A, hA, hAD⟩, hDC'⟩
    rw [he, hb.2 _ _ hsr]
    apply Set.encard_congr
    refine ⟨fun j => ⟨⟨j.1, r, j.2.1,
      (hb.1 j.1).2.out j.2.1 j.2.2 ⟨by linarith, hrs⟩⟩, ?_⟩,
      fun j => ⟨j.1.1, j.2.1.1, j.2.2.2⟩, fun _ => rfl, fun _ => rfl⟩
    exact ⟨⟨j.2.1, (hb.1 j.1).2.out j.2.1 j.2.2 ⟨by linarith, hrs⟩⟩,
      (hb.1 j.1).2.out j.2.1 j.2.2 ⟨by linarith, by linarith⟩, j.2.2⟩

end P2005_09048
