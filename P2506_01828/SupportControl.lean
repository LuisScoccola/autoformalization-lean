import P2506_01828.GridExtension
import P2506_01828.Radical

open CategoryTheory P2410_22242 P2208_00300
open scoped Classical

noncomputable section

namespace P2506_01828

variable {P Q : Type} [PartialOrder P] [PartialOrder Q] {k : Type} [Field k]

def ConnectedComponentIn (S U : Set P) : Prop := S ⊆ U ∧ ConnectedSupport S ∧
  ∀ V, S ⊆ V → V ⊆ U → ConnectedSupport V → V = S

private theorem find_minimum [Finite P] (A : Set P) {p : P} (hp : p ∈ A) :
    ∃ a ∈ minima A, a ≤ p := by
  obtain ⟨a, hap, ha⟩ := (Set.toFinite A).isPWO.exists_le_minimal hp
  exact ⟨a, ⟨ha.1, fun _ hq hqa => ha.2 hq hqa⟩, hap⟩

private theorem find_maximum [Finite P] (A : Set P) {p : P} (hp : p ∈ A) :
    ∃ a ∈ maxima A, p ≤ a := by
  obtain ⟨a, hpa, ha⟩ :=
    (Set.toFinite (show Set Pᵒᵈ from A)).isPWO.exists_le_minimal
      (a := OrderDual.toDual p) hp
  exact ⟨OrderDual.ofDual a, ⟨ha.1, fun _ hq haq => ha.2 hq haq⟩, hpa⟩

private theorem interior_of_both (V : ConvexSupport P) {p : P}
    (hu : p ∈ upward V.set) (hd : p ∈ downward V.set) : p ∈ V.set := by
  obtain ⟨u, hu, hup⟩ := hu
  obtain ⟨d, hd, hpd⟩ := hd
  exact V.convex hu hd hup hpd

/-- Lemma A.4. Adding the exterior downset of a cover leaves the cocovers unchanged. -/
theorem lemmaA_4 [Finite P] (S V : Spread P) (x : P) (hx : x ∈ covers S.set)
    (hV : V.set = S.set ∪ (Set.Iic x \ downward S.set)) : cocovers V.set = cocovers S.set := by
  have hD : downward V.set \ V.set = downward S.set \ S.set := by
    ext p
    constructor
    · rintro ⟨⟨q, hq, hpq⟩, hn⟩
      have hp : p ∈ downward S.set := by
        rw [hV] at hq
        rcases hq with hq | hq
        · exact ⟨q, hq, hpq⟩
        · by_contra hp
          apply hn
          rw [hV]
          exact Or.inr ⟨hpq.trans hq.1, hp⟩
      exact ⟨hp, fun h => hn (hV.symm ▸ Or.inl h)⟩
    · rintro ⟨hp, hn⟩
      obtain ⟨q, hq, hpq⟩ := hp
      refine ⟨⟨q, hV.symm ▸ Or.inl hq, hpq⟩, ?_⟩
      rw [hV]
      rintro (h | h)
      · exact hn h
      · exact h.2 ⟨q, hq, hpq⟩
  exact congrArg maxima hD

/-- Lemma A.6. If the exterior downset contains all ambient minima, spread minima cover it. -/
theorem lemmaA_6 [Finite P] (V : ConvexSupport P)
    (h : minima (Set.univ : Set P) ⊆ downward (cocovers V.set)) :
    minima V.set ⊆ covers (downward (cocovers V.set)) := by
  intro p hp
  obtain ⟨a, ha, hap⟩ := find_minimum Set.univ (Set.mem_univ p)
  have hp' : p ∈ upward (downward (cocovers V.set)) \ downward (cocovers V.set) := by
    refine ⟨⟨a, h ha, hap⟩, ?_⟩
    rintro ⟨b, hb, hpb⟩
    obtain ⟨c, hc, hbc⟩ := hb.1.1
    exact hb.1.2 (V.convex hp.1 hc hpb hbc)
  refine ⟨hp', fun q hq hqp => hp.2 q ?_ hqp⟩
  by_contra hqV
  obtain ⟨b, hb, hqb⟩ := find_maximum (downward V.set \ V.set) (p := q)
    ⟨⟨p, hp.1, hqp⟩, hqV⟩
  exact hq.2 ⟨b, hb, hqb⟩

/-- Lemma A.7. A lower exterior point is a cocover exactly when removing it isolates the spread. -/
theorem lemmaA_7 [Finite P] (W : Spread P) (a : P) (ha : a ∈ downward W.set \ W.set) :
    a ∈ cocovers W.set ↔ ConnectedComponentIn W.set
      (W.set ∪ ((Set.Ici a \ upward W.set) \ {a})) := by
  let E : Set P := (Set.Ici a \ upward W.set) \ {a}
  change a ∈ cocovers W.set ↔ ConnectedComponentIn W.set (W.set ∪ E)
  constructor
  · intro hc
    have separates : ∀ {w b : P}, w ∈ W.set → b ∈ E → ¬ (w ≤ b ∨ b ≤ w) := by
      intro w b hw hb hwb
      rcases hwb with hwb | hbw
      · exact hb.1.2 ⟨w, hw, hwb⟩
      · have hbW : b ∉ W.set := fun h => hb.1.2 ⟨b, h, le_rfl⟩
        have hba := hc.2 b ⟨⟨w, hw, hbw⟩, hbW⟩ hb.1.1
        exact hb.2 (le_antisymm hba hb.1.1)
    refine ⟨Set.subset_union_left, W.connected, ?_⟩
    intro V hWV hVU hconn
    apply Set.Subset.antisymm ?_ hWV
    intro b hb
    obtain ⟨w, hw⟩ := W.connected.1
    have closed (v : V) (hpath : Relation.ReflTransGen
        (fun u v : V => u.val ≤ v.val ∨ v.val ≤ u.val) ⟨w, hWV hw⟩ v) : v.val ∈ W.set := by
      induction hpath with
      | refl => exact hw
      | @tail u v _ huv ih =>
        rcases hVU v.property with hv | hv
        · exact hv
        · exact (separates ih hv huv).elim
    exact closed ⟨b, hb⟩ (hconn.2 ⟨w, hWV hw⟩ ⟨b, hb⟩)
  · intro hconn
    refine ⟨ha, fun b hb hab => ?_⟩
    by_contra hba
    have hbU : b ∉ upward W.set := fun h => hb.2 (interior_of_both W.toConvexSupport h hb.1)
    have hbE : b ∈ E := ⟨⟨hab, hbU⟩, fun h => hba ((Set.mem_singleton_iff.mp h).le)⟩
    obtain ⟨w, hw, hbw⟩ := hb.1
    let V : Set P := W.set ∪ {b}
    let ι : W.set → V := fun z => ⟨z.val, Or.inl z.property⟩
    let b' : V := ⟨b, Or.inr rfl⟩
    let R : V → V → Prop := fun u v => u.val ≤ v.val ∨ v.val ≤ u.val
    have hforward (z : V) : Relation.ReflTransGen R z (ι ⟨w, hw⟩) := by
      rcases z with ⟨z, hz⟩
      rcases hz with hz | hz
      · exact Relation.ReflTransGen.lift ι (fun _ _ h => h) ⟨z, hz⟩ ⟨w, hw⟩
          (W.connected.2 ⟨z, hz⟩ ⟨w, hw⟩)
      · obtain rfl := Set.mem_singleton_iff.mp hz
        exact Relation.ReflTransGen.single (Or.inl hbw)
    have hreverse (z : V) : Relation.ReflTransGen R (ι ⟨w, hw⟩) z := by
      rcases z with ⟨z, hz⟩
      rcases hz with hz | hz
      · exact Relation.ReflTransGen.lift ι (fun _ _ h => h) ⟨w, hw⟩ ⟨z, hz⟩
          (W.connected.2 ⟨w, hw⟩ ⟨z, hz⟩)
      · obtain rfl := Set.mem_singleton_iff.mp hz
        exact Relation.ReflTransGen.single (Or.inr hbw)
    have hVU : V ⊆ W.set ∪ E := by
      intro z hz
      rcases hz with hz | hz
      · exact Or.inl hz
      · obtain rfl := Set.mem_singleton_iff.mp hz
        exact Or.inr hbE
    have hV := hconn.2.2 V Set.subset_union_left hVU
      ⟨⟨w, Or.inl hw⟩, fun u v => (hforward u).trans (hreverse v)⟩
    exact hb.2 (hV ▸ b'.property)

/-- Lemma 5.1. The floor commutes with an upset difference generated inside the aligned image. -/
theorem lemma5_1 (e : Q ↪o P) (f : P →o Q) (hfloor : GaloisConnection e f)
    (A B : Set P) (hA : A ⊆ Set.range e) (hB : B ⊆ Set.range e) :
    upward (f '' A) \ upward (f '' B) = f '' (upward A \ upward B) := by
  have hfe (q : Q) : f (e q) = q :=
    le_antisymm (e.le_iff_le.mp (hfloor.l_u_le (e q))) (hfloor.le_u_l q)
  have hef {p : P} (hp : p ∈ Set.range e) : e (f p) = p := by
    obtain ⟨q, rfl⟩ := hp
    rw [hfe]
  ext q
  constructor
  · rintro ⟨⟨_, ⟨a, ha, rfl⟩, haq⟩, hn⟩
    refine ⟨e q, ⟨⟨a, ha, ?_⟩, ?_⟩, hfe q⟩
    · rw [← hef (hA ha)]
      exact e.monotone haq
    · rintro ⟨b, hb, hbq⟩
      exact hn ⟨f b, ⟨b, hb, rfl⟩, (f.monotone hbq).trans_eq (hfe q)⟩
  · rintro ⟨p, ⟨⟨a, ha, hap⟩, hn⟩, rfl⟩
    refine ⟨⟨f a, ⟨a, ha, rfl⟩, f.monotone hap⟩, ?_⟩
    rintro ⟨_, ⟨b, hb, rfl⟩, hbp⟩
    exact hn ⟨b, hb, by
      rw [← hef (hB hb)]
      exact (e.monotone hbp).trans (hfloor.l_u_le p)⟩

/-- Proposition 5.2. An aligned image containing the minima and covers controls the spread. -/
theorem proposition5_2 {P Q : Type} [SemilatticeSup P] [SemilatticeSup Q] [Finite P] [Finite Q]
    (e : Q ↪o P) (he : PreservesSup e) (f : P →o Q) (hfloor : GaloisConnection e f)
    (S : Spread P) (hA : minima S.set ⊆ Set.range e) (hB : covers S.set ⊆ Set.range e) :
    ∃ T : Spread Q, T.set = f '' S.set ∧ Nonempty ((extend k e).obj (T.module k) ≅ S.module k) := by
  let D := UpDifference (f '' minima S.set) (f '' covers S.set)
  have hS : S.set = upward (minima S.set) \ upward (covers S.set) := by
    ext p
    constructor
    · intro hp
      refine ⟨find_minimum S.set hp, ?_⟩
      rintro ⟨b, hb, hbp⟩
      obtain ⟨a, ha, hab⟩ := hb.1.1
      exact hb.1.2 (S.convex ha hp hab hbp)
    · rintro ⟨⟨a, ha, hap⟩, hn⟩
      by_contra hp
      exact hn (find_minimum (upward S.set \ S.set) ⟨⟨a, ha.1, hap⟩, hp⟩)
  have hD : D.set = f '' S.set := by
    change upward (f '' minima S.set) \ upward (f '' covers S.set) = f '' S.set
    rw [lemma5_1 e f hfloor _ _ hA hB, ← hS]
  let w : S.set → D.set := fun x => ⟨f x.val, hD.symm ▸ ⟨x.val, x.property, rfl⟩⟩
  have onto : Function.Surjective w := by
    intro y
    have hy : y.val ∈ f '' S.set := hD ▸ y.property
    obtain ⟨x, hx, hxy⟩ := hy
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  have connected : ConnectedSupport D.set := by
    obtain ⟨s, hs⟩ := S.connected.1
    refine ⟨⟨(w ⟨s, hs⟩).val, (w ⟨s, hs⟩).property⟩, ?_⟩
    intro a b
    obtain ⟨x, rfl⟩ := onto a
    obtain ⟨y, rfl⟩ := onto b
    exact Relation.ReflTransGen.lift
      (r := fun u v : S.set => u.val ≤ v.val ∨ v.val ≤ u.val)
      (p := fun u v : D.set => u.val ≤ v.val ∨ v.val ≤ u.val)
      w (fun _ _ h => h.imp (fun h => f.monotone h) (fun h => f.monotone h)) x y
      (S.connected.2 x y)
  refine ⟨⟨D, connected⟩, hD, ?_⟩
  have recover (A : Set P) (h : A ⊆ Set.range e) : e '' (f '' A) = A := by
    have hef {p : P} (hp : p ∈ Set.range e) : e (f p) = p := by
      obtain ⟨q, rfl⟩ := hp
      congr 1
      exact le_antisymm (e.le_iff_le.mp (hfloor.l_u_le (e q))) (hfloor.le_u_l q)
    ext p
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rwa [hef (h hx)]
    · exact fun hp => ⟨f p, ⟨p, hp, rfl⟩, hef (h hp)⟩
  have hU : UpDifference (e '' (f '' minima S.set)) (e '' (f '' covers S.set)) =
      S.toConvexSupport := by
    have hsets : (UpDifference (e '' (f '' minima S.set)) (e '' (f '' covers S.set))).set =
        S.set := by
      change upward (e '' (f '' minima S.set)) \ upward (e '' (f '' covers S.set)) = S.set
      rw [recover _ hA, recover _ hB, ← hS]
    have ext {X Y : ConvexSupport P} (h : X.set = Y.set) : X = Y := by
      cases X
      cases Y
      cases h
      rfl
    exact ext hsets
  obtain ⟨i⟩ := lemma3_3 (k := k) e he (f '' minima S.set) (f '' covers S.set)
  exact ⟨i ≪≫ eqToIso (congrArg (fun U : ConvexSupport P => U.module k) hU)⟩

def nextLevel {t : ℕ} (i : Fin t) : Fin t :=
  ⟨min (t - 1) (i.val + 1), by have hi := i.isLt; omega⟩

def firstLevels {t : ℕ} {G : Type} (S : Set (Fin t × G)) : Set (Fin t) := Prod.fst '' S

def stabilizingLevels {t : ℕ} {G : Type} [PartialOrder G] (S : Set (Fin t × G)) : Set (Fin t) :=
  {i | i.val = 0} ∪ firstLevels (minima S) ∪ nextLevel '' firstLevels (minima S) ∪
    nextLevel '' firstLevels (maxima S) ∪ (nextLevel ∘ nextLevel) '' firstLevels (maxima S)

private theorem previous_level {t : ℕ} (i : Fin t) (hi : i.val ≠ 0) :
    ∃ j : Fin t, j.val + 1 = i.val := by
  have hit := i.isLt
  exact ⟨⟨i.val - 1, by omega⟩, by simp; omega⟩

private theorem nextLevel_eq_of_val {t : ℕ} {i j : Fin t} (h : i.val + 1 = j.val) :
    nextLevel i = j := by
  apply Fin.ext
  change min (t - 1) (i.val + 1) = j.val
  rw [h, min_eq_right]
  have := j.isLt
  omega

private theorem level_not_le_previous {t : ℕ} {i j : Fin t} (h : j.val + 1 = i.val) : ¬ i ≤ j := by
  change ¬ i.val ≤ j.val
  omega

private theorem level_eq_if_not_le_previous {t : ℕ} {i j a : Fin t}
    (h : j.val + 1 = i.val) (hai : a ≤ i) (haj : ¬ a ≤ j) : a = i := by
  change a.val ≤ i.val at hai
  change ¬ a.val ≤ j.val at haj
  exact Fin.ext (by omega)

private theorem nextLevel_of_between {t : ℕ} {i j b : Fin t}
    (h : j.val + 1 = i.val) (hjb : j ≤ b) (hib : ¬ i ≤ b) : nextLevel b = i := by
  change j.val ≤ b.val at hjb
  change ¬ i.val ≤ b.val at hib
  exact nextLevel_eq_of_val (by omega)

/-- Lemma 5.4. A cover's first coordinate is a minimum level or a successor maximum level. -/
theorem lemma5_4 {t : ℕ} {G : Type} [PartialOrder G] [Finite G] (hG : IsGrid G)
    (S : Spread (Fin t × G)) :
    firstLevels (covers S.set) ⊆ firstLevels (minima S.set) ∪ nextLevel '' firstLevels (maxima S.set) := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨a₀, ha₀, ha₀x⟩ := hx.1.1
  obtain ⟨a, ha, haa₀⟩ := find_minimum S.set ha₀
  have hax := haa₀.trans ha₀x
  by_cases hzero : x.1.val = 0
  · left
    refine ⟨a, ha, Fin.ext ?_⟩
    have h : a.1.val ≤ x.1.val := hax.1
    omega
  obtain ⟨j, hj⟩ := previous_level x.1 hzero
  by_cases haj : a.1 ≤ j
  · right
    have hjx : j ≤ x.1 := show j.val ≤ x.1.val by omega
    have hpS : (j, x.2) ∈ S.set := by
      by_contra hpS
      exact level_not_le_previous hj
        (hx.2 (j, x.2) ⟨⟨a, ha.1, haj, hax.2⟩, hpS⟩ ⟨hjx, le_rfl⟩).1
    obtain ⟨b, hb, hpb⟩ := find_maximum S.set hpS
    have hxb : ¬ x.1 ≤ b.1 := fun h => hx.1.2
      (S.convex ha.1 hb.1 hax ⟨h, hpb.2⟩)
    exact ⟨b.1, ⟨b, hb, rfl⟩, nextLevel_of_between hj hpb.1 hxb⟩
  · left
    exact ⟨a, ha, level_eq_if_not_le_previous hj hax.1 haj⟩

/-- Proposition 5.6, enlargement step. **Gap (proof gap).** The printed auxiliary grid omits the new minimum levels. -/
theorem cover_enlargement_minima {t : ℕ} {G : Type} [PartialOrder G] [Finite G] (hG : IsGrid G)
    (S V : Spread (Fin t × G)) (x : Fin t × G) (hx : x ∈ covers S.set)
    (hV : V.set = S.set ∪ (Set.Iic x \ downward S.set)) :
    firstLevels (minima V.set) ⊆ {i | i.val = 0} ∪ firstLevels (minima S.set) ∪
      nextLevel '' firstLevels (maxima S.set) := by
  rintro _ ⟨y, hy, rfl⟩
  by_cases hyS : y ∈ S.set
  · exact Or.inl (Or.inr ⟨y, ⟨hyS, fun z hz hzy =>
      hy.2 z (hV.symm ▸ Or.inl hz) hzy⟩, rfl⟩)
  have hyE : y ∈ Set.Iic x \ downward S.set := by
    have hy' := hy.1
    rw [hV] at hy'
    exact hy'.resolve_left hyS
  by_cases hzero : y.1.val = 0
  · exact Or.inl (Or.inl hzero)
  obtain ⟨j, hj⟩ := previous_level y.1 hzero
  have hpy : (j, y.2) ≤ y := ⟨show j.val ≤ y.1.val by omega, le_rfl⟩
  have hpD : (j, y.2) ∈ downward S.set := by
    by_contra hpD
    have hpV : (j, y.2) ∈ V.set := hV.symm ▸ Or.inr ⟨hpy.trans hyE.1, hpD⟩
    exact level_not_le_previous hj (hy.2 _ hpV hpy).1
  obtain ⟨z, hz, hpz⟩ := hpD
  obtain ⟨b, hb, hzb⟩ := find_maximum S.set hz
  have hpb := hpz.trans hzb
  have hyb : ¬ y.1 ≤ b.1 := fun h => hyE.2 ⟨b, hb.1, h, hpb.2⟩
  exact Or.inr ⟨b.1, ⟨b, hb, rfl⟩, nextLevel_of_between hj hpb.1 hyb⟩

private theorem connected_of_greatest (A : Set P) {a : P} (ha : a ∈ A) (h : ∀ b ∈ A, b ≤ a) :
    ConnectedSupport A := by
  refine ⟨⟨a, ha⟩, fun x y => ?_⟩
  have hx : Relation.ReflTransGen (fun u v : A => u.val ≤ v.val ∨ v.val ≤ u.val) x ⟨a, ha⟩ :=
    Relation.ReflTransGen.single (Or.inl (h x.val x.property))
  exact hx.trans (Relation.ReflTransGen.single (Or.inr (h y.val y.property)))

/-- Proposition 5.6 counterexample to the printed intermediate cover containment. -/
theorem proposition5_6_intermediate_counterexample :
    ∃ (S V : Spread (Fin 3 × Fin 3)) (x : Fin 3 × Fin 3),
      S.set = {(1, 0)} ∧ x = (1, 1) ∧ x ∈ covers S.set ∧
      V.set = S.set ∪ (Set.Iic x \ downward S.set) ∧
      ¬ firstLevels (covers V.set) ⊆ firstLevels (minima S.set) ∪
        nextLevel '' firstLevels (insert x (maxima S.set)) := by
  let s : Fin 3 × Fin 3 := (1, 0)
  let x : Fin 3 × Fin 3 := (1, 1)
  let y : Fin 3 × Fin 3 := (0, 1)
  let c : Fin 3 × Fin 3 := (0, 2)
  let S : Spread (Fin 3 × Fin 3) :=
    { set := {s}
      convex := by
        intro a b d ha hd hab hbd
        obtain rfl := Set.mem_singleton_iff.mp ha
        obtain rfl := Set.mem_singleton_iff.mp hd
        exact Set.mem_singleton_iff.mpr (le_antisymm hbd hab)
      connected := connected_of_greatest {s} rfl (by
        intro b hb
        obtain rfl := Set.mem_singleton_iff.mp hb
        exact le_rfl) }
  let V : Spread (Fin 3 × Fin 3) :=
    { set := Set.Iic x ∩ (Set.Ici s ∪ Set.Ici y)
      convex := by
        intro a b d ha hd hab hbd
        exact ⟨hbd.trans (Set.mem_Iic.mp hd.1),
          ha.2.imp (fun h => (Set.mem_Ici.mp h).trans hab) (fun h => (Set.mem_Ici.mp h).trans hab)⟩
      connected := connected_of_greatest _ (a := x)
        ⟨Set.mem_Iic.mpr le_rfl, Or.inl (Set.mem_Ici.mpr (by decide))⟩
        (fun _ h => Set.mem_Iic.mp h.1) }
  have hUpS : upward S.set = Set.Ici s := by
    ext z
    change (∃ p, p = s ∧ p ≤ z) ↔ s ≤ z
    simp
  have hDownS : downward S.set = Set.Iic s := by
    ext z
    change (∃ p, p = s ∧ z ≤ p) ↔ z ≤ s
    simp
  have hx : x ∈ covers S.set := by
    rw [covers, hUpS]
    change (s ≤ x ∧ x ≠ s) ∧ ∀ z : Fin 3 × Fin 3, (s ≤ z ∧ z ≠ s) → z ≤ x → x ≤ z
    decide
  have hV : V.set = S.set ∪ (Set.Iic x \ downward S.set) := by
    rw [hDownS]
    have h : ∀ z : Fin 3 × Fin 3, (z ≤ x ∧ (s ≤ z ∨ y ≤ z)) ↔
        (z = s ∨ (z ≤ x ∧ ¬ z ≤ s)) := by decide
    exact Set.ext h
  refine ⟨S, V, x, rfl, rfl, hx, hV, ?_⟩
  have hUpV : upward V.set = Set.Ici s ∪ Set.Ici y := by
    ext z
    constructor
    · rintro ⟨v, hv, hvz⟩
      exact hv.2.imp (fun h => (Set.mem_Ici.mp h).trans hvz) (fun h => (Set.mem_Ici.mp h).trans hvz)
    · rintro (hz | hz)
      · exact ⟨s, ⟨Set.mem_Iic.mpr (by decide : s ≤ x), Or.inl (Set.mem_Ici.mpr le_rfl)⟩, hz⟩
      · exact ⟨y, ⟨Set.mem_Iic.mpr (by decide : y ≤ x), Or.inr (Set.mem_Ici.mpr le_rfl)⟩, hz⟩
  have hc : c ∈ covers V.set := by
    rw [covers, hUpV]
    change ((s ≤ c ∨ y ≤ c) ∧ ¬ (c ≤ x ∧ (s ≤ c ∨ y ≤ c))) ∧
      ∀ z : Fin 3 × Fin 3, ((s ≤ z ∨ y ≤ z) ∧ ¬ (z ≤ x ∧ (s ≤ z ∨ y ≤ z))) → z ≤ c → c ≤ z
    decide
  intro h
  rcases h (show c.1 ∈ firstLevels (covers V.set) from ⟨c, hc, rfl⟩) with hmin | hnext
  · obtain ⟨z, hz, hz'⟩ := hmin
    have hzS : z = s := hz.1
    subst z
    exact (by decide : s.1 ≠ c.1) hz'
  · obtain ⟨i, _, hi⟩ := hnext
    have hn : ∀ j : Fin 3, nextLevel j ≠ c.1 := by decide
    exact hn i hi

/-- Proposition 5.6. The selected levels contain the minima and covers of the spread and all radical summands. -/
theorem proposition5_6 {t : ℕ} {G : Type} [PartialOrder G] [Finite G] (hG : IsGrid G)
    (S : Spread (Fin t × G)) :
    firstLevels (minima S.set ∪ covers S.set) ⊆ stabilizingLevels S.set ∧
    ∀ T : Spread (Fin t × G), SpreadRadicalDomain S T →
      firstLevels (minima T.set ∪ covers T.set) ⊆ stabilizingLevels S.set := by
  let K := stabilizingLevels S.set
  let A := firstLevels (minima S.set)
  let B := firstLevels (maxima S.set)
  let O : Set (Fin t) := {i | i.val = 0}
  have keepZero : O ⊆ K := fun _ h => Or.inl (Or.inl (Or.inl (Or.inl h)))
  have keepA : A ⊆ K := fun _ h => Or.inl (Or.inl (Or.inl (Or.inr h)))
  have keepNextA : nextLevel '' A ⊆ K := fun _ h => Or.inl (Or.inl (Or.inr h))
  have keepNextB : nextLevel '' B ⊆ K := fun _ h => Or.inl (Or.inr h)
  have keepNextNextB : (nextLevel ∘ nextLevel) '' B ⊆ K := fun _ h => Or.inr h
  have coversS {x : Fin t × G} (hx : x ∈ covers S.set) : x.1 ∈ A ∪ nextLevel '' B :=
    lemma5_4 hG S ⟨x, hx, rfl⟩
  have keepNextCover {x : Fin t × G} (hx : x ∈ covers S.set) : nextLevel x.1 ∈ K := by
    rcases coversS hx with ha | ⟨i, hi, hix⟩
    · exact keepNextA ⟨x.1, ha, rfl⟩
    · exact keepNextNextB ⟨i, hi, congrArg nextLevel hix⟩
  have combine (T : Spread (Fin t × G)) (hmin : firstLevels (minima T.set) ⊆ K)
      (hmax : nextLevel '' firstLevels (maxima T.set) ⊆ K) :
      firstLevels (minima T.set ∪ covers T.set) ⊆ K := by
    rintro _ ⟨z, hz, rfl⟩
    rcases hz with hz | hz
    · exact hmin ⟨z, hz, rfl⟩
    · exact (lemma5_4 hG T ⟨z, hz, rfl⟩).elim (fun h => hmin h) (fun h => hmax h)
  refine ⟨combine S keepA keepNextB, ?_⟩
  intro T hT
  change firstLevels (minima T.set ∪ covers T.set) ⊆ K
  rcases hT with ⟨x, hx, hT⟩ | ⟨a, ha, hS⟩
  · apply combine T
    · intro i hi
      rcases cover_enlargement_minima hG S T x hx hT hi with (h | h) | h
      · exact keepZero h
      · exact keepA h
      · exact keepNextB h
    · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      have hyT := hy.1
      rw [hT] at hyT
      rcases hyT with hyS | hyE
      · exact keepNextB ⟨y.1, ⟨y, ⟨hyS, fun z hz hyz =>
          hy.2 z (hT.symm ▸ Or.inl hz) hyz⟩, rfl⟩, rfl⟩
      · have hxD : x ∉ downward S.set := fun hd => hx.1.2
          (interior_of_both S.toConvexSupport hx.1.1 hd)
        have hxT : x ∈ T.set := hT.symm ▸ Or.inr ⟨Set.mem_Iic.mpr le_rfl, hxD⟩
        obtain rfl := le_antisymm hyE.1 (hy.2 x hxT hyE.1)
        exact keepNextCover hx
  · have haU : a ∉ upward T.set := fun h => ha.1.2
      (interior_of_both T.toConvexSupport h ha.1.1)
    have haS : a ∈ S.set := hS.symm ▸ Or.inr ⟨Set.mem_Ici.mpr le_rfl, haU⟩
    have hamin : a ∈ minima S.set := by
      refine ⟨haS, fun z hz hza => ?_⟩
      rw [hS] at hz
      exact hz.elim (fun hzT => False.elim (haU ⟨z, hzT, hza⟩)) (fun hzE => hzE.1)
    apply combine T
    · rintro _ ⟨w, hw, rfl⟩
      by_cases hw0 : w.1.val = 0
      · exact keepZero hw0
      obtain ⟨j, hj⟩ := previous_level w.1 hw0
      have hpw : (j, w.2) ≤ w := ⟨show j.val ≤ w.1.val by omega, le_rfl⟩
      have hpT : (j, w.2) ∉ T.set := fun hp => level_not_le_previous hj (hw.2 _ hp hpw).1
      by_cases hpS : (j, w.2) ∈ S.set
      · rw [hS] at hpS
        have hap : a ≤ (j, w.2) := (hpS.resolve_left hpT).1
        have hpa := ha.2 (j, w.2) ⟨⟨w, hw.1, hpw⟩, hpT⟩ hap
        have heq := congrArg Prod.fst (le_antisymm hap hpa)
        exact keepNextA ⟨a.1, ⟨a, hamin, rfl⟩,
          nextLevel_eq_of_val (by rw [heq]; exact hj)⟩
      · have hwS : w ∈ S.set := hS.symm ▸ Or.inl hw.1
        obtain ⟨m, hm, hmw⟩ := find_minimum S.set hwS
        have hmj : ¬ m.1 ≤ j := fun h => hpS (S.convex hm.1 hwS ⟨h, hmw.2⟩ hpw)
        exact keepA ⟨m, hm, level_eq_if_not_le_previous hj hmw.1 hmj⟩
    · rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      refine keepNextB ⟨b.1, ⟨b, ⟨hS.symm ▸ Or.inl hb.1, fun z hz hbz => ?_⟩, rfl⟩, rfl⟩
      rw [hS] at hz
      exact hz.elim (fun hzT => hb.2 z hzT hbz) (fun hzE => False.elim (hzE.2 ⟨b, hb.1, hbz⟩))

/-- Lemma 5.7. On a chain times a finite poset, the second projection is injective on an antichain. -/
theorem lemma5_7 {T G : Type} [LinearOrder T] [PartialOrder G] (A : Set (T × G))
    (hA : IsAntichain (· ≤ ·) A) : Set.InjOn Prod.snd A := by
  intro x hx y hy hs
  by_contra hne
  rcases le_total x.1 y.1 with h | h
  · exact hA hx hy hne ⟨h, hs.le⟩
  · exact hA hy hx (fun heq => hne heq.symm) ⟨h, hs.symm.le⟩

/-- Theorem C's cardinality estimate. The selected levels have cardinality at most one plus four times the grid size. -/
theorem stabilizingLevels_card_le {t : ℕ} {G : Type} [PartialOrder G] [Finite G]
    (S : Spread (Fin t × G)) : Nat.card (stabilizingLevels S.set) ≤ 1 + 4 * Nat.card G := by
  have hA : IsAntichain (· ≤ ·) (minima S.set) := by
    intro a ha b hb hne hab
    exact hne (le_antisymm hab (hb.2 a ha.1 hab))
  have hB : IsAntichain (· ≤ ·) (maxima S.set) := by
    intro a ha b hb hne hab
    exact hne (le_antisymm hab (ha.2 b hb.1 hab))
  have hcard {A : Set (Fin t × G)} (h : IsAntichain (· ≤ ·) A) :
      Nat.card A ≤ Nat.card G :=
    Nat.card_le_card_of_injective (fun a : A => a.val.2)
      (fun a b hab => Subtype.ext (lemma5_7 A h a.property b.property hab))
  let O : Set (Fin t) := {i | i.val = 0}
  let A : Set (Fin t) := firstLevels (minima S.set)
  let B : Set (Fin t) := firstLevels (maxima S.set)
  let A' := nextLevel '' A
  let B' := nextLevel '' B
  let B'' := (nextLevel ∘ nextLevel) '' B
  have ho : Nat.card O ≤ 1 := by
    have h := Nat.card_le_card_of_injective (fun _ : O => ()) (by
      intro a b _
      exact Subtype.ext (Fin.ext (a.property.trans b.property.symm)))
    simpa using h
  have imageBound {X Y : Type} [Finite X] (F : X → Y) (C : Set X) :
      Nat.card (F '' C) ≤ Nat.card C :=
    Nat.card_le_card_of_surjective _ Set.imageFactorization_surjective
  have ha : Nat.card A ≤ Nat.card G := (imageBound Prod.fst _).trans (hcard hA)
  have hb : Nat.card B ≤ Nat.card G := (imageBound Prod.fst _).trans (hcard hB)
  have ha' : Nat.card A' ≤ Nat.card G := (imageBound nextLevel A).trans ha
  have hb' : Nat.card B' ≤ Nat.card G := (imageBound nextLevel B).trans hb
  have hb'' : Nat.card B'' ≤ Nat.card G := (imageBound (nextLevel ∘ nextLevel) B).trans hb
  change Nat.card ↥(O ∪ A ∪ A' ∪ B' ∪ B'') ≤ _
  have h₁ := Set.card_union_le O A
  have h₂ := Set.card_union_le (O ∪ A) A'
  have h₃ := Set.card_union_le (O ∪ A ∪ A') B'
  have h₄ := Set.card_union_le (O ∪ A ∪ A' ∪ B') B''
  omega

end P2506_01828
