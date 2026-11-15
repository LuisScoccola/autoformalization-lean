import P2411_19319.Algorithms

/-!
# 2411.19319, Section 5: Proposition 5.1, the isomorphism

Source: arXiv:2411.19319v2, pages 15–16.
-/

open CategoryTheory Limits

noncomputable section

namespace P2411_19319

variable (k : Type) [Field k]

theorem p51i_sel_mem {Q : RTree} (T : RTreeOver Q) (sel : T.T.Q.V → Finset T.T.Q.V)
    (hsel : IsAlg1Run true T.toQuivOver sel) {a y : T.T.Q.V} (ha : a ∈ sel y) :
    a ≠ T.T.root ∧ T.T.Q.next a = y :=
  (alg_p51_mem_predV T y a).1 ((hsel y).1 ha)

theorem p51i_level_del {Q : RTree} (T : RTreeOver Q) {p : T.T.Q.V} (hp : p ≠ T.T.root) :
    T.T.Q.level p = T.T.Q.level (T.T.Q.next p) + 1 :=
  alg_p51_hlev T _ p ((alg_p51_mem_predV T _ p).2 ⟨hp, rfl⟩)

theorem p51i_elder_data {Q : RTree} (T : RTreeOver Q) (sel : T.T.Q.V → Finset T.T.Q.V)
    (hsel : IsAlg1Run true T.toQuivOver sel) (m : ℕ) :
    ∃ (D : T.T.Q.V → Prop) (ψ : T.T.Q.V → T.T.Q.V),
      (∀ v, D v → (v ≠ T.T.root ∧ v ∉ sel (T.T.Q.next v) ∧ T.T.Q.level (T.T.Q.next v) = m) ∨
        (v ∈ sel (T.T.Q.next v) ∧ D (T.T.Q.next v))) ∧
      (∀ v, D (T.T.Q.next v) → v ∈ sel (T.T.Q.next v) → D v) ∧
      (∀ v, D v → m + 1 ≤ T.T.Q.level v) ∧
      (∀ v, v ≠ T.T.root → v ∉ sel (T.T.Q.next v) → T.T.Q.level (T.T.Q.next v) = m → D v) ∧
      (∀ v, D v → T.f.v (ψ v) = T.f.v v) ∧
      (∀ v, D v → ¬ D (ψ v)) ∧
      (∀ v, D v → v ∈ sel (T.T.Q.next v) → ψ v ∈ sel (ψ (T.T.Q.next v))) ∧
      (∀ v, v ≠ T.T.root → v ∉ sel (T.T.Q.next v) → T.T.Q.level (T.T.Q.next v) = m →
        ψ v ∈ sel (T.T.Q.next v)) := by
  classical
  obtain ⟨Del, hDel⟩ : ∃ Del : T.T.Q.V → Prop, ∀ p, Del p ↔
      (p ≠ T.T.root ∧ p ∉ sel (T.T.Q.next p) ∧ T.T.Q.level (T.T.Q.next p) = m) := ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : T.T.Q.V → Prop, ∀ v, D v ↔
      ∃ p, Del p ∧ Relation.ReflTransGen (fun x y => x ∈ sel y) v p := ⟨_, fun _ => Iff.rfl⟩
  have hlevDel : ∀ p, Del p → T.T.Q.level p = m + 1 := by
    intro p hp
    obtain ⟨h1, -, h3⟩ := (hDel p).1 hp
    rw [p51i_level_del T h1, h3]
  have uniq : ∀ v p p', Del p → Del p' → Relation.ReflTransGen (fun x y => x ∈ sel y) v p →
      Relation.ReflTransGen (fun x y => x ∈ sel y) v p' → p = p' := by
    intro v p p' hp hp' h1 h2
    exact alg_p51_rtg_uniq T sel hsel h1 h2 (by rw [hlevDel p hp, hlevDel p' hp'])
  have H : ∀ p : T.T.Q.V, ∃ φ : T.T.Q.V → T.T.Q.V, Del p →
      (φ p ∈ sel (T.T.Q.next p) ∧
        (∀ u, Relation.ReflTransGen (fun x y => x ∈ sel y) u p → T.f.v (φ u) = T.f.v u) ∧
        ∀ u a, Relation.ReflTransGen (fun x y => x ∈ sel y) u p → a ∈ sel u → φ a ∈ sel (φ u)) := by
    intro p
    by_cases hp : Del p
    · obtain ⟨h1, h2, h3⟩ := (hDel p).1 hp
      have hpred : p ∈ T.toQuivOver.T.predV (T.T.Q.next p) :=
        (alg_p51_mem_predV T _ p).2 ⟨h1, rfl⟩
      obtain ⟨q, hq, hR⟩ := (hsel (T.T.Q.next p)).2.2 p hpred
      obtain ⟨φ, hφ1, hφ2, hφ3⟩ := alg_p51_bridge_ex T sel hsel _ p q rfl hR
      exact ⟨φ, fun _ => ⟨by rw [hφ1]; exact hq, hφ2, hφ3⟩⟩
    · exact ⟨id, fun h => absurd h hp⟩
  choose φ hφ using H
  obtain ⟨ψ, hψ⟩ : ∃ ψ : T.T.Q.V → T.T.Q.V, ∀ v p, Del p →
      Relation.ReflTransGen (fun x y => x ∈ sel y) v p → ψ v = φ p v := by
    refine ⟨fun v => if h : D v then φ ((hD v).1 h).choose v else v, ?_⟩
    intro v p hp hvp
    have hDv : D v := (hD v).2 ⟨p, hp, hvp⟩
    have hc := ((hD v).1 hDv).choose_spec
    show (if h : D v then φ ((hD v).1 h).choose v else v) = φ p v
    rw [dif_pos hDv, uniq v _ p hc.1 hp hc.2 hvp]
  refine ⟨D, ψ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨p, hp, hvp⟩ := (hD v).1 hv
    rcases Relation.ReflTransGen.cases_head hvp with h | ⟨c, hc, hcp⟩
    · subst h
      exact Or.inl ((hDel v).1 hp)
    · have hn := (p51i_sel_mem T sel hsel hc).2
      refine Or.inr ⟨by rw [hn]; exact hc, (hD _).2 ⟨p, hp, by rw [hn]; exact hcp⟩⟩
  · intro v hv hvs
    obtain ⟨p, hp, hnp⟩ := (hD _).1 hv
    exact (hD v).2 ⟨p, hp, Relation.ReflTransGen.head hvs hnp⟩
  · intro v hv
    obtain ⟨p, hp, hvp⟩ := (hD v).1 hv
    obtain ⟨n, -, hl⟩ := alg_p51_rtg_level T sel hsel hvp
    have := hlevDel p hp
    omega
  · intro v h1 h2 h3
    exact (hD v).2 ⟨v, (hDel v).2 ⟨h1, h2, h3⟩, Relation.ReflTransGen.refl⟩
  · intro v hv
    obtain ⟨p, hp, hvp⟩ := (hD v).1 hv
    rw [hψ v p hp hvp]
    exact (hφ p hp).2.1 v hvp
  · intro v hv hD'
    obtain ⟨p, hp, hvp⟩ := (hD v).1 hv
    rw [hψ v p hp hvp] at hD'
    obtain ⟨p1, hp1, h1⟩ := (hD _).1 hD'
    have hq := (hφ p hp).1
    have hmap := alg_p51_rtg_map T sel (φ p) p
      (fun u a h' ha => (hφ p hp).2.2 u a h' ha) hvp
    have hl : T.T.Q.level (φ p p) = T.T.Q.level p1 := by
      have := alg_p51_hlev T _ _ ((hsel _).1 hq)
      rw [this, hlevDel p1 hp1, (hDel p).1 hp |>.2.2]
    have := alg_p51_rtg_uniq T sel hsel hmap h1 hl
    obtain ⟨-, hnq⟩ := p51i_sel_mem T sel hsel hq
    refine ((hDel p1).1 hp1).2.1 ?_
    rw [← this, hnq]
    exact hq
  · intro v hv hvs
    obtain ⟨p, hp, hvp⟩ := (hD v).1 hv
    rcases Relation.ReflTransGen.cases_head hvp with h | ⟨c, hc, hcp⟩
    · subst h
      exact absurd hvs ((hDel v).1 hp).2.1
    · have hn := (p51i_sel_mem T sel hsel hc).2
      have hnp : Relation.ReflTransGen (fun x y => x ∈ sel y) (T.T.Q.next v) p := by
        rw [hn]; exact hcp
      rw [hψ v p hp hvp, hψ _ p hp hnp]
      exact (hφ p hp).2.2 _ v hnp hvs
  · intro v h1 h2 h3
    have hv := (hDel v).2 ⟨h1, h2, h3⟩
    rw [hψ v v hv Relation.ReflTransGen.refl]
    exact (hφ v hv).1

theorem p51i_shear {Q : FinQuiver} (V W : QRep k Q) (ι : Q.V → Type) [∀ y, Fintype (ι y)]
    [∀ y, DecidableEq (ι y)]
    (B : ∀ y, Module.Basis (ι y) k (V.at y)) (C : ∀ y, Module.Basis (ι y) k (W.at y))
    (ψ : ∀ y, ι y → ι y) (D : ∀ y, ι y → Prop) [∀ y, DecidablePred (D y)]
    (hD : ∀ y b, D y b → ¬ D y (ψ y b))
    (h : ∀ (α : Q.E) (b : ι (Q.src α)) (z : ι (Q.tgt α)),
      (C (Q.tgt α)).repr (W.map (Q.edge α) (C (Q.src α) b)) z +
        (if D _ b then (C (Q.tgt α)).repr (W.map (Q.edge α) (C (Q.src α) (ψ _ b))) z else 0) =
      (B (Q.tgt α)).repr (V.map (Q.edge α) (B (Q.src α) b)) z +
        ∑ b', if D _ b' ∧ ψ _ b' = z then
          (B (Q.tgt α)).repr (V.map (Q.edge α) (B (Q.src α) b)) b' else 0) :
    Nonempty (V ≅ W) := by
  classical
  let s : ∀ y, V.at y →ₗ[k] W.at y := fun y =>
    (B y).constr k (fun v => C y v + if D y v then C y (ψ y v) else 0)
  let t : ∀ y, W.at y →ₗ[k] V.at y := fun y =>
    (C y).constr k (fun v => B y v - if D y v then B y (ψ y v) else 0)
  have hs : ∀ y v, s y (B y v) = C y v + if D y v then C y (ψ y v) else 0 := fun y v => by
    simp only [s]; rw [Module.Basis.constr_basis]
  have ht : ∀ y v, t y (C y v) = B y v - if D y v then B y (ψ y v) else 0 := fun y v => by
    simp only [t]; rw [Module.Basis.constr_basis]
  have hts : ∀ y x, t y (s y x) = x := by
    intro y
    have : (t y).comp (s y) = LinearMap.id := by
      refine Module.Basis.ext (B y) fun v => ?_
      simp only [LinearMap.comp_apply, hs, LinearMap.id_apply]
      by_cases hv : D y v
      · rw [if_pos hv, map_add, ht, ht, if_pos hv, if_neg (hD y v hv)]
        abel
      · rw [if_neg hv, add_zero, ht, if_neg hv, sub_zero]
    exact fun x => LinearMap.congr_fun this x
  have hst : ∀ y x, s y (t y x) = x := by
    intro y
    have : (s y).comp (t y) = LinearMap.id := by
      refine Module.Basis.ext (C y) fun v => ?_
      simp only [LinearMap.comp_apply, ht, LinearMap.id_apply]
      by_cases hv : D y v
      · rw [if_pos hv, map_sub, hs, hs, if_pos hv, if_neg (hD y v hv)]
        abel
      · rw [if_neg hv, sub_zero, hs, if_neg hv, add_zero]
    exact fun x => LinearMap.congr_fun this x
  have hrs : ∀ y x z, (C y).repr (s y x) z = (B y).repr x z +
      ∑ b', if D y b' ∧ ψ y b' = z then (B y).repr x b' else 0 := by
    intro y x z
    have hx : s y x = ∑ i, (B y).repr x i • (C y i + if D y i then C y (ψ y i) else 0) := by
      conv_lhs => rw [← (B y).sum_repr x]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hs]
    have hin : ∀ i, (C y).repr (C y i + if D y i then C y (ψ y i) else 0) z =
        (if i = z then 1 else 0) + (if D y i ∧ ψ y i = z then 1 else 0) := by
      intro i
      rw [map_add, Finsupp.add_apply]
      by_cases hi : D y i
      · simp [hi, Module.Basis.repr_self, Finsupp.single_apply]
      · simp [hi, Module.Basis.repr_self, Finsupp.single_apply]
    rw [hx, map_sum, Finset.sum_apply']
    simp_rw [map_smul, Finsupp.smul_apply, smul_eq_mul, hin, mul_add, Finset.sum_add_distrib]
    congr 1
    · simp [mul_ite]
    · simp [mul_ite]
  have nat : ∀ α : Q.E, V.map (Q.edge α) ≫ ModuleCat.ofHom (s (Q.tgt α)) =
      ModuleCat.ofHom (s (Q.src α)) ≫ W.map (Q.edge α) := by
    intro α
    refine ModuleCat.hom_ext (Module.Basis.ext (B (Q.src α)) fun b => ?_)
    show s (Q.tgt α) (V.map (Q.edge α) (B (Q.src α) b)) =
      W.map (Q.edge α) (s (Q.src α) (B (Q.src α) b))
    rw [Module.Basis.ext_elem_iff (C (Q.tgt α))]
    intro z
    rw [hrs, hs]
    have := h α b z
    by_cases hb : D _ b
    · simp only [hb, if_true] at this ⊢
      simp only [map_add, Finsupp.add_apply]
      exact this.symm
    · simp only [hb, if_false, add_zero] at this ⊢
      exact this.symm
  let hom : V ⟶ W := QRep.homMk (fun y => ModuleCat.ofHom (s y)) nat
  have : IsIso hom := by
    have : ∀ x, IsIso (hom.app x) := fun x =>
      (LinearEquiv.ofLinear (s x) (t x) (LinearMap.ext (hst x)) (LinearMap.ext (hts x))).toModuleIso.isIso_hom
    exact NatIso.isIso_of_isIso_app hom
  exact ⟨asIso hom⟩


theorem p51i_comb {V : Type} [dec : ∀ P : Prop, Decidable P] (root : V) (nxt : V → V)
    (lev : V → ℕ) (sel : V → Finset V) (D : V → Prop) (ψ : V → V) (m : ℕ)
    (hs : ∀ a y, a ∈ sel y → a ≠ root ∧ nxt a = y)
    (h1 : ∀ v, D v → (v ≠ root ∧ v ∉ sel (nxt v) ∧ lev (nxt v) = m) ∨
      (v ∈ sel (nxt v) ∧ D (nxt v)))
    (h2 : ∀ v, D (nxt v) → v ∈ sel (nxt v) → D v)
    (h3 : ∀ v, D v → m + 1 ≤ lev v)
    (h4 : ∀ v, v ≠ root → v ∉ sel (nxt v) → lev (nxt v) = m → D v)
    (h7 : ∀ v, D v → v ∈ sel (nxt v) → ψ v ∈ sel (ψ (nxt v)))
    (h8 : ∀ v, v ≠ root → v ∉ sel (nxt v) → lev (nxt v) = m → ψ v ∈ sel (nxt v)) (b z : V) :
    ((if (b ≠ root ∧ nxt b = z ∧ (b ∈ sel (nxt b) ∨ lev (nxt b) < m)) then (1 : k) else 0) +
      (if D b then (if (ψ b ≠ root ∧ nxt (ψ b) = z ∧
        (ψ b ∈ sel (nxt (ψ b)) ∨ lev (nxt (ψ b)) < m)) then (1 : k) else 0) else 0)) =
    ((if (b ≠ root ∧ nxt b = z ∧ (b ∈ sel (nxt b) ∨ lev (nxt b) < m + 1)) then (1 : k) else 0) +
      (if (D (nxt b) ∧ ψ (nxt b) = z) then
        (if (b ≠ root ∧ nxt b = nxt b ∧ (b ∈ sel (nxt b) ∨ lev (nxt b) < m + 1)) then (1 : k)
          else 0) else 0)) := by
  by_cases hD : D b
  · rcases h1 b hD with ⟨hb0, hbs, hl⟩ | ⟨hbs, hDn⟩
    · have hq := h8 b hb0 hbs hl
      obtain ⟨hq0, hqn⟩ := hs _ _ hq
      have hnD : ¬ D (nxt b) := fun h => by have := h3 _ h; clear dec; omega
      have hn1 : ¬ (b ≠ root ∧ nxt b = z ∧ (b ∈ sel (nxt b) ∨ lev (nxt b) < m)) := fun h => by
        rcases h.2.2 with h' | h'
        · exact hbs h'
        · clear dec; omega
      have hc2 : (b ≠ root ∧ nxt b = z ∧ (b ∈ sel (nxt b) ∨ lev (nxt b) < m + 1)) ↔
          nxt b = z := ⟨fun h => h.2.1, fun h => ⟨hb0, h, Or.inr (by clear dec; omega)⟩⟩
      have hc3 : (ψ b ≠ root ∧ nxt (ψ b) = z ∧
          (ψ b ∈ sel (nxt (ψ b)) ∨ lev (nxt (ψ b)) < m)) ↔ nxt b = z := by
        rw [hqn]
        exact ⟨fun h => h.2.1, fun h => ⟨hq0, h, Or.inl hq⟩⟩
      have hn5 : ¬ (D (nxt b) ∧ ψ (nxt b) = z) := fun h => hnD h.1
      rw [if_neg hn1, if_pos hD, if_congr hc3 rfl rfl, if_congr hc2 rfl rfl,
        if_neg hn5, zero_add, add_zero]
    · obtain ⟨hb0, -⟩ := hs _ _ hbs
      have hq := h7 b hD hbs
      obtain ⟨hq0, hqn⟩ := hs _ _ hq
      have hc1 : (b ≠ root ∧ nxt b = z ∧ (b ∈ sel (nxt b) ∨ lev (nxt b) < m)) ↔
          nxt b = z := ⟨fun h => h.2.1, fun h => ⟨hb0, h, Or.inl hbs⟩⟩
      have hc2 : (b ≠ root ∧ nxt b = z ∧ (b ∈ sel (nxt b) ∨ lev (nxt b) < m + 1)) ↔
          nxt b = z := ⟨fun h => h.2.1, fun h => ⟨hb0, h, Or.inl hbs⟩⟩
      have hc3 : (ψ b ≠ root ∧ nxt (ψ b) = z ∧
          (ψ b ∈ sel (nxt (ψ b)) ∨ lev (nxt (ψ b)) < m)) ↔ ψ (nxt b) = z := by
        rw [hqn]
        exact ⟨fun h => h.2.1, fun h => ⟨hq0, h, Or.inl hq⟩⟩
      have hc4 : (b ≠ root ∧ nxt b = nxt b ∧ (b ∈ sel (nxt b) ∨ lev (nxt b) < m + 1)) :=
        ⟨hb0, rfl, Or.inl hbs⟩
      rw [if_congr hc1 rfl rfl, if_pos hD, if_congr hc3 rfl rfl, if_congr hc2 rfl rfl,
        if_pos hc4, if_congr (and_iff_right hDn) rfl rfl]
  · by_cases hDn : D (nxt b)
    · have hbs : b ∉ sel (nxt b) := fun h => hD (h2 b hDn h)
      have hl := h3 _ hDn
      have hn1 : ¬ (b ≠ root ∧ nxt b = z ∧ (b ∈ sel (nxt b) ∨ lev (nxt b) < m)) := fun h => by
        rcases h.2.2 with h' | h'
        · exact hbs h'
        · clear dec; omega
      have hn2 : ¬ (b ≠ root ∧ nxt b = z ∧ (b ∈ sel (nxt b) ∨ lev (nxt b) < m + 1)) := fun h => by
        rcases h.2.2 with h' | h'
        · exact hbs h'
        · clear dec; omega
      have hn4 : ¬ (b ≠ root ∧ nxt b = nxt b ∧ (b ∈ sel (nxt b) ∨ lev (nxt b) < m + 1)) :=
        fun h => by
        rcases h.2.2 with h' | h'
        · exact hbs h'
        · clear dec; omega
      rw [if_neg hn1, if_neg hD, if_neg hn2, if_neg hn4, ite_self]
    · by_cases hb0 : b = root
      · have hn1 : ¬ (b ≠ root ∧ nxt b = z ∧ (b ∈ sel (nxt b) ∨ lev (nxt b) < m)) :=
          fun h => h.1 hb0
        have hn2 : ¬ (b ≠ root ∧ nxt b = z ∧ (b ∈ sel (nxt b) ∨ lev (nxt b) < m + 1)) :=
          fun h => h.1 hb0
        have hn5 : ¬ (D (nxt b) ∧ ψ (nxt b) = z) := fun h => hDn h.1
        rw [if_neg hn1, if_neg hD, if_neg hn2, if_neg hn5]
      · have hiff : (b ∈ sel (nxt b) ∨ lev (nxt b) < m) ↔
            (b ∈ sel (nxt b) ∨ lev (nxt b) < m + 1) := by
          constructor
          · rintro (h | h)
            · exact Or.inl h
            · exact Or.inr (by clear dec; omega)
          · rintro (h | h)
            · exact Or.inl h
            · by_cases hl : lev (nxt b) < m
              · exact Or.inr hl
              · by_cases hbs : b ∈ sel (nxt b)
                · exact Or.inl hbs
                · exact absurd (h4 b hb0 hbs (by clear dec; omega)) hD
        have hc : (b ≠ root ∧ nxt b = z ∧ (b ∈ sel (nxt b) ∨ lev (nxt b) < m)) ↔
            (b ≠ root ∧ nxt b = z ∧ (b ∈ sel (nxt b) ∨ lev (nxt b) < m + 1)) :=
          and_congr_right fun _ => and_congr_right fun _ => hiff
        have hn5 : ¬ (D (nxt b) ∧ ψ (nxt b) = z) := fun h => hDn h.1
        rw [if_congr hc rfl rfl, if_neg hD, if_neg hn5]

theorem p51i_card {Q : RTree} (T : RTreeOver Q) (Kv : T.T.Q.V → Prop)
    [dec : ∀ P : Prop, Decidable P] (α : Q.Q.E) (b : {t : T.T.Q.V // T.f.v t = Q.Q.src α})
    (z : {t : T.T.Q.V // T.f.v t = Q.Q.tgt α}) :
    Nat.card {β : (T.toQuivOver.restrictEdges fun e => Kv (T.T.Q.src e)).T.E //
      (T.toQuivOver.restrictEdges fun e => Kv (T.T.Q.src e)).T.src β = b.1 ∧
      (T.toQuivOver.restrictEdges fun e => Kv (T.T.Q.src e)).T.tgt β = z.1 ∧
      (T.toQuivOver.restrictEdges fun e => Kv (T.T.Q.src e)).f.e β = α} =
    if (b.1 ≠ T.T.root ∧ T.T.Q.next b.1 = z.1 ∧ Kv b.1) then 1 else 0 := by
  by_cases hc : (b.1 ≠ T.T.root ∧ T.T.Q.next b.1 = z.1 ∧ Kv b.1)
  · rw [if_pos hc]
    obtain ⟨hb0, hn, hK⟩ := hc
    obtain ⟨e, he⟩ : ∃ e, T.T.Q.src e = b.1 := by
      by_contra h
      exact hb0 ((T.T.root_spec b.1).1 fun e he => h ⟨e, he⟩)
    refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun x y => ?_⟩, ⟨⟨⟨e, ?_⟩, ?_, ?_, ?_⟩⟩⟩
    · have hxy : T.T.Q.src x.1.1 = T.T.Q.src y.1.1 := x.2.1.trans y.2.1.symm
      exact Subtype.ext (Subtype.ext (basic_src_inj T.T hxy))
    · show Kv (T.T.Q.src e)
      rw [he]
      exact hK
    · exact he
    · show T.T.Q.tgt e = z.1
      rw [← alg_p51_next_eq T.T (e := e), he]
      exact hn
    · apply basic_src_inj Q
      show Q.Q.src (T.f.e e) = Q.Q.src α
      rw [T.f.src_comm, he]
      exact b.2
  · rw [if_neg hc]
    refine Nat.card_eq_zero.2 (Or.inl ⟨fun x => hc ?_⟩)
    obtain ⟨⟨e, hKe⟩, h1, h2, -⟩ := x
    have h1' : T.T.Q.src e = b.1 := h1
    refine ⟨fun hr => (T.T.root_spec b.1).2 hr e h1', ?_, ?_⟩
    · have h3 : T.T.Q.next (T.T.Q.src e) = T.T.Q.tgt e := alg_p51_next_eq T.T (e := e)
      rw [← h1']
      exact h3.trans h2
    · rw [← h1']
      exact hKe

theorem p51i_basis {Q : RTree} (T : RTreeOver Q) (Kv : T.T.Q.V → Prop)
    [dec : ∀ P : Prop, Decidable P] :
    ∃ B : ∀ y : Q.Q.V, Module.Basis {t : T.T.Q.V // T.f.v t = y} k
        ((lin k (T.toQuivOver.restrictEdges fun e => Kv (T.T.Q.src e)).f).at y),
      ∀ (α : Q.Q.E) (b : {t : T.T.Q.V // T.f.v t = Q.Q.src α})
        (z : {t : T.T.Q.V // T.f.v t = Q.Q.tgt α}),
        (B (Q.Q.tgt α)).repr ((lin k (T.toQuivOver.restrictEdges fun e => Kv (T.T.Q.src e)).f).map
          (Q.Q.edge α) (B (Q.Q.src α) b)) z =
        if (b.1 ≠ T.T.root ∧ T.T.Q.next b.1 = z.1 ∧ Kv b.1) then 1 else 0 := by
  obtain ⟨B, hB⟩ := trans_lin_coeff k (T.toQuivOver.restrictEdges fun e => Kv (T.T.Q.src e)).f
  refine ⟨B, fun α b z => ?_⟩
  refine (hB α b z).trans ?_
  rw [Fintype.card_eq_nat_card]
  refine (congrArg (Nat.cast : ℕ → k) (p51i_card T Kv α b z)).trans ?_
  split_ifs <;> simp


theorem p51i_lin_equiv {Q : FinQuiver} {S T : QuivOver Q} (eV : S.T.V ≃ T.T.V)
    (eE : S.T.E ≃ T.T.E) (h1 : ∀ a, T.T.src (eE a) = eV (S.T.src a))
    (h2 : ∀ a, T.T.tgt (eE a) = eV (S.T.tgt a)) (h3 : ∀ a, T.f.v (eV a) = S.f.v a)
    (h4 : ∀ a, T.f.e (eE a) = S.f.e a) :
    Nonempty (lin k S.f ≅ lin k T.f) := by
  obtain ⟨B, hB⟩ := trans_lin_coeff k S.f
  obtain ⟨C, hC⟩ := trans_lin_coeff k T.f
  let eqv : ∀ y : Q.V, {s : S.T.V // S.f.v s = y} ≃ {t : T.T.V // T.f.v t = y} := fun y =>
    { toFun := fun s => ⟨eV s.1, (h3 s.1).trans s.2⟩
      invFun := fun t => ⟨eV.symm t.1, by rw [← h3, Equiv.apply_symm_apply]; exact t.2⟩
      left_inv := fun s => Subtype.ext (eV.symm_apply_apply s.1)
      right_inv := fun t => Subtype.ext (eV.apply_symm_apply t.1) }
  refine lin_iso_of_coeff _ _ _ _ B C eqv ?_
  intro α b b'
  rw [hB α b b', hC α (eqv _ b) (eqv _ b')]
  refine congrArg Nat.cast (Fintype.card_congr
    { toFun := fun β => ⟨eE β.1, (h1 β.1).trans (congrArg eV β.2.1),
        (h2 β.1).trans (congrArg eV β.2.2.1), (h4 β.1).trans β.2.2.2⟩
      invFun := fun β => ⟨eE.symm β.1,
        eV.injective (by rw [← h1, Equiv.apply_symm_apply]; exact β.2.1),
        eV.injective (by rw [← h2, Equiv.apply_symm_apply]; exact β.2.2.1),
        by rw [← h4, Equiv.apply_symm_apply]; exact β.2.2.2⟩
      left_inv := fun β => Subtype.ext (eE.symm_apply_apply β.1)
      right_inv := fun β => Subtype.ext (eE.apply_symm_apply β.1) })

theorem p51i_top {Q : RTree} (T : RTreeOver Q) (K : T.T.Q.V → Prop)
    (hK : ∀ e : T.T.Q.E, K (T.T.Q.src e)) :
    Nonempty (lin k (T.toQuivOver.restrictEdges fun e => K (T.T.Q.src e)).f ≅ lin k T.f) :=
  p51i_lin_equiv k (S := T.toQuivOver.restrictEdges fun e => K (T.T.Q.src e))
    (T := T.toQuivOver) (Equiv.refl _)
    { toFun := fun a => a.1
      invFun := fun e => ⟨e, hK e⟩
      left_inv := fun a => rfl
      right_inv := fun e => rfl }
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem p51i_step {Q : RTree} (T : RTreeOver Q) (sel : T.T.Q.V → Finset T.T.Q.V)
    (hsel : IsAlg1Run true T.toQuivOver sel) (Kv : ℕ → T.T.Q.V → Prop)
    (hKv : ∀ n v, Kv n v ↔ (v ∈ sel (T.T.Q.next v) ∨ T.T.Q.level (T.T.Q.next v) < n)) (m : ℕ) :
    Nonempty (lin k (T.toQuivOver.restrictEdges fun e => Kv m (T.T.Q.src e)).f ≅
      lin k (T.toQuivOver.restrictEdges fun e => Kv (m + 1) (T.T.Q.src e)).f) := by
  haveI dd : ∀ P : Prop, Decidable P := fun P => Classical.propDecidable P
  obtain ⟨D, ψ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := p51i_elder_data T sel hsel m
  obtain ⟨B, hB⟩ := p51i_basis k T (Kv (m + 1))
  obtain ⟨C, hC⟩ := p51i_basis k T (Kv m)
  let ι : Q.Q.V → Type := fun y => {t : T.T.Q.V // T.f.v t = y}
  let ψ' : ∀ y, ι y → ι y := fun y b =>
    if hb : D b.1 then ⟨ψ b.1, (h5 b.1 hb).trans b.2⟩ else b
  have hψ' : ∀ y (b : ι y), D b.1 → (ψ' y b).1 = ψ b.1 := by
    intro y b hb
    simp only [ψ', dif_pos hb]
  obtain ⟨e⟩ := p51i_shear k (lin k (T.toQuivOver.restrictEdges fun e => Kv (m + 1) (T.T.Q.src e)).f)
    (lin k (T.toQuivOver.restrictEdges fun e => Kv m (T.T.Q.src e)).f) ι B C ψ'
    (fun y b => D b.1) (fun y b hb hb' => by
      have : (ψ' y b).1 = ψ b.1 := hψ' y b hb
      exact h6 b.1 hb (by rw [← this]; exact hb')) (by
    intro α b z
    have hS : (∑ b' : ι (Q.Q.tgt α), if D b'.1 ∧ ψ' _ b' = z then
        (if (b.1 ≠ T.T.root ∧ T.T.Q.next b.1 = b'.1 ∧ Kv (m + 1) b.1) then (1 : k) else 0)
        else 0) =
        if (D (T.T.Q.next b.1) ∧ ψ (T.T.Q.next b.1) = z.1) then
          (if (b.1 ≠ T.T.root ∧ T.T.Q.next b.1 = T.T.Q.next b.1 ∧ Kv (m + 1) b.1) then (1 : k)
            else 0) else 0 := by
      by_cases hc : b.1 ≠ T.T.root ∧ Kv (m + 1) b.1
      · have hfn : T.f.v (T.T.Q.next b.1) = Q.Q.tgt α :=
          (alg_p51_f_next T b.1).trans (by rw [b.2]; exact alg_p51_next_eq Q)
        let b0 : ι (Q.Q.tgt α) := ⟨T.T.Q.next b.1, hfn⟩
        have hiff : (D b0.1 ∧ ψ' _ b0 = z) ↔ (D (T.T.Q.next b.1) ∧ ψ (T.T.Q.next b.1) = z.1) := by
          constructor
          · rintro ⟨hd, he⟩
            refine ⟨hd, ?_⟩
            have := congrArg Subtype.val he
            rw [hψ' _ b0 hd] at this
            exact this
          · rintro ⟨hd, he⟩
            refine ⟨hd, Subtype.ext ?_⟩
            show (ψ' _ b0).1 = z.1
            rw [hψ' _ b0 hd]
            exact he
        rw [Finset.sum_eq_single b0]
        · exact if_congr hiff rfl rfl
        · intro b' _ hne
          have : ¬ (b.1 ≠ T.T.root ∧ T.T.Q.next b.1 = b'.1 ∧ Kv (m + 1) b.1) :=
            fun h => hne (Subtype.ext h.2.1.symm)
          rw [if_neg this, ite_self]
        · intro h
          exact absurd (Finset.mem_univ _) h
      · have hn : ∀ b' : ι (Q.Q.tgt α),
            ¬ (b.1 ≠ T.T.root ∧ T.T.Q.next b.1 = b'.1 ∧ Kv (m + 1) b.1) :=
          fun b' h => hc ⟨h.1, h.2.2⟩
        have hi : ¬ (b.1 ≠ T.T.root ∧ T.T.Q.next b.1 = T.T.Q.next b.1 ∧ Kv (m + 1) b.1) :=
          fun h => hc ⟨h.1, h.2.2⟩
        rw [Finset.sum_eq_zero (fun b' _ => by rw [if_neg (hn b'), ite_self]), if_neg hi, ite_self]
    have e2 : (if D b.1 then (if ((ψ' _ b).1 ≠ T.T.root ∧ T.T.Q.next (ψ' _ b).1 = z.1 ∧
        Kv m (ψ' _ b).1) then (1 : k) else 0) else 0) =
        (if D b.1 then (if (ψ b.1 ≠ T.T.root ∧ T.T.Q.next (ψ b.1) = z.1 ∧
        Kv m (ψ b.1)) then (1 : k) else 0) else 0) := by
      by_cases hb : D b.1
      · rw [if_pos hb, if_pos hb, hψ' _ b hb]
      · rw [if_neg hb, if_neg hb]
    simp only [hB α b, hC α b, hC α (ψ' _ b)]
    have key := p51i_comb k T.T.root T.T.Q.next T.T.Q.level sel D ψ m
      (fun a y ha => p51i_sel_mem T sel hsel ha) h1 h2 h3 h4 h7 h8 b.1 z.1
    rw [hS, e2]
    simp only [hKv] at key ⊢
    exact key)
  exact ⟨e.symm⟩


theorem p51i_chain {Q : RTree} (T : RTreeOver Q) (sel : T.T.Q.V → Finset T.T.Q.V)
    (hsel : IsAlg1Run true T.toQuivOver sel) (Kv : ℕ → T.T.Q.V → Prop)
    (hKv : ∀ n v, Kv n v ↔ (v ∈ sel (T.T.Q.next v) ∨ T.T.Q.level (T.T.Q.next v) < n)) (n : ℕ) :
    Nonempty (lin k (T.toQuivOver.restrictEdges fun e => Kv 0 (T.T.Q.src e)).f ≅
      lin k (T.toQuivOver.restrictEdges fun e => Kv n (T.T.Q.src e)).f) := by
  induction n with
  | zero => exact ⟨Iso.refl _⟩
  | succ n ih =>
    obtain ⟨a⟩ := ih
    obtain ⟨b⟩ := p51i_step k T sel hsel Kv hKv n
    exact ⟨a ≪≫ b⟩

theorem p51i_out {Q : RTree} (T : RTreeOver Q) (sel : T.T.Q.V → Finset T.T.Q.V)
    (Kv : ℕ → T.T.Q.V → Prop)
    (hKv : ∀ n v, Kv n v ↔ (v ∈ sel (T.T.Q.next v) ∨ T.T.Q.level (T.T.Q.next v) < n)) :
    Nonempty (lin k (alg1Output T.toQuivOver sel).f ≅
      lin k (T.toQuivOver.restrictEdges fun e => Kv 0 (T.T.Q.src e)).f) :=
  p51i_lin_equiv k (S := alg1Output T.toQuivOver sel)
    (T := T.toQuivOver.restrictEdges fun e => Kv 0 (T.T.Q.src e)) (Equiv.refl _)
    (Equiv.subtypeEquivRight fun e => by
      show T.T.Q.src e ∈ sel (T.T.Q.tgt e) ↔ Kv 0 (T.T.Q.src e)
      rw [hKv, ← alg_p51_next_eq T.T (e := e)]
      simp)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-- Proposition 5.1 (p. 15), correctness, first part, corrected: line 9 also checks
`f_T(x) = f_T(y)`. The output `S` of a run of Algorithm 1 has `k_S ≅ k_T`. Source proof: invariant
(1). Lines 6–7 delete a predecessor whose subtree is `⪯` a kept sibling, so the elder rule
(Proposition 4.3) applies. -/
theorem prop5_1_iso (Q : RTree) (T : RTreeOver Q)
    (sel : T.toQuivOver.T.V → Finset T.toQuivOver.T.V) (h : IsAlg1Run true T.toQuivOver sel) :
    Nonempty (lin k (alg1Output T.toQuivOver sel).f ≅ lin k T.f) := by
  obtain ⟨Kv, hKv⟩ : ∃ Kv : ℕ → T.T.Q.V → Prop, ∀ n v,
      Kv n v ↔ (v ∈ sel (T.T.Q.next v) ∨ T.T.Q.level (T.T.Q.next v) < n) :=
    ⟨fun n v => v ∈ sel (T.T.Q.next v) ∨ T.T.Q.level (T.T.Q.next v) < n, fun _ _ => Iff.rfl⟩
  obtain ⟨o⟩ := p51i_out k T sel Kv hKv
  obtain ⟨c⟩ := p51i_chain k T sel h Kv hKv (Fintype.card T.T.Q.V)
  obtain ⟨u⟩ := p51i_top k T (Kv (Fintype.card T.T.Q.V)) (fun e =>
    (hKv _ _).2 (Or.inr (alg_p51_level_lt T.T.Q _)))
  exact ⟨o ≪≫ c ≪≫ u⟩

end P2411_19319
