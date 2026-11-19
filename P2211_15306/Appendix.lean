import P2211_15306.Corollaries
import Mathlib.Topology.Baire.Lemmas

open CategoryTheory CategoryTheory.Limits P2112_11901 P2410_22242 P2208_00300
open scoped Classical NNReal ENNReal ZeroObject ModuleCat.Algebra

noncomputable section

namespace P2211_15306

variable {n : ℕ} {k : Type} [Field k]

private inductive WildNode
  | left | bottom | center | top | right | tip
  deriving DecidableEq

private instance : Fintype WildNode :=
  ⟨{.left, .bottom, .center, .top, .right, .tip}, by intro i; cases i <;> simp⟩

private def wildCoord : WildNode → Fin 4 × Fin 3
  | .left => (0, 1)
  | .bottom => (1, 0)
  | .center => (1, 1)
  | .top => (1, 2)
  | .right => (2, 1)
  | .tip => (3, 1)

private instance : PartialOrder WildNode :=
  PartialOrder.lift wildCoord (by
    intro i j h
    cases i <;> cases j <;> first | rfl | exact ((by decide : wildCoord _ ≠ wildCoord _) h).elim)

private instance (i j : WildNode) : Decidable (i ≤ j) :=
  inferInstanceAs (Decidable (wildCoord i ≤ wildCoord j))

private structure WildDiagram (k : Type) [Field k] where
  obj : WildNode → ModuleCat.{0} k
  l : obj .left ⟶ obj .center
  b : obj .bottom ⟶ obj .center
  t : obj .center ⟶ obj .top
  r : obj .center ⟶ obj .right
  e : obj .right ⟶ obj .tip

private def WildDiagram.arrow {k : Type} [Field k] (D : WildDiagram k) :
    (i j : WildNode) → D.obj i ⟶ D.obj j
  | .left, .left => 𝟙 _
  | .bottom, .bottom => 𝟙 _
  | .center, .center => 𝟙 _
  | .top, .top => 𝟙 _
  | .right, .right => 𝟙 _
  | .tip, .tip => 𝟙 _
  | .left, .center => D.l
  | .left, .top => D.l ≫ D.t
  | .left, .right => D.l ≫ D.r
  | .left, .tip => D.l ≫ D.r ≫ D.e
  | .bottom, .center => D.b
  | .bottom, .top => D.b ≫ D.t
  | .bottom, .right => D.b ≫ D.r
  | .bottom, .tip => D.b ≫ D.r ≫ D.e
  | .center, .top => D.t
  | .center, .right => D.r
  | .center, .tip => D.r ≫ D.e
  | .right, .tip => D.e
  | _, _ => 0

private def WildDiagram.diagram {k : Type} [Field k] (D : WildDiagram k) : PMod WildNode k where
  obj := D.obj
  map {_ _} _ := D.arrow _ _
  map_id i := by cases i <;> rfl
  map_comp {i j q} f g := by
    have hf := leOfHom f
    have hg := leOfHom g
    cases i <;> cases j <;> cases q <;>
      first | exact ((by decide : ¬ _ ≤ _) hf).elim | exact ((by decide : ¬ _ ≤ _) hg).elim |
        simp [WildDiagram.arrow, Category.assoc]

private def wildNat {k : Type} [Field k] {D E : WildDiagram k}
    (a : ∀ i, D.obj i ⟶ E.obj i)
    (hl : D.l ≫ a .center = a .left ≫ E.l)
    (hb : D.b ≫ a .center = a .bottom ≫ E.b)
    (ht : D.t ≫ a .top = a .center ≫ E.t)
    (hr : D.r ≫ a .right = a .center ≫ E.r)
    (he : D.e ≫ a .tip = a .right ≫ E.e) :
    D.diagram ⟶ E.diagram where
  app := a
  naturality i j f := by
    have hf := leOfHom f
    change D.arrow i j ≫ a j = a i ≫ E.arrow i j
    cases i <;> cases j <;>
      first | exact ((by decide : ¬ _ ≤ _) hf).elim |
        simp [WildDiagram.arrow, hl, hb, ht, hr, he,
          reassoc_of% hl, reassoc_of% hb, reassoc_of% ht, reassoc_of% hr]

section Matrices

variable {k V W : Type} [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {m : ℕ}

private def wildL : (Fin m → V) →ₗ[k] (Fin (m + 1) → V) where
  toFun x := Fin.snoc (α := fun _ => V) x 0
  map_add' x y := by funext i; cases i using Fin.lastCases <;> simp
  map_smul' c x := by funext i; cases i using Fin.lastCases <;> simp

private def wildR : (Fin m → V) →ₗ[k] (Fin (m + 1) → V) where
  toFun x := Fin.cons (α := fun _ => V) 0 x
  map_add' x y := by funext i; cases i using Fin.cases <;> simp
  map_smul' c x := by funext i; cases i using Fin.cases <;> simp

@[simp] private theorem wildL_castSucc (x : Fin m → V) (i : Fin m) :
    wildL (k := k) x i.castSucc = x i := Fin.snoc_castSucc (α := fun _ => V) 0 x i

@[simp] private theorem wildL_last (x : Fin m → V) :
    wildL (k := k) x (Fin.last m) = 0 := Fin.snoc_last (α := fun _ => V) 0 x

@[simp] private theorem wildR_succ (x : Fin m → V) (i : Fin m) :
    wildR (k := k) x i.succ = x i := Fin.cons_succ (α := fun _ => V) 0 x i

@[simp] private theorem wildR_zero (x : Fin m → V) :
    wildR (k := k) x 0 = 0 := Fin.cons_zero (α := fun _ => V) 0 x

private theorem wildL_single (i : Fin m) (v : V) :
    wildL (k := k) (Pi.single i v) = Pi.single i.castSucc v := by
  funext j
  cases j using Fin.lastCases <;> simp [Pi.single_apply]

private theorem wildR_single (i : Fin m) (v : V) :
    wildR (k := k) (Pi.single i v) = Pi.single i.succ v := by
  funext j
  cases j using Fin.cases <;> simp [Pi.single_apply]

private def wildReplicate (f : V →ₗ[k] W) : (Fin m → V) →ₗ[k] (Fin m → W) :=
  LinearMap.pi fun i => f.comp (LinearMap.proj i)

@[simp] private theorem wildReplicate_apply (f : V →ₗ[k] W) (x : Fin m → V) (i : Fin m) :
    wildReplicate f x i = f (x i) := rfl

private theorem wildBlock_scalar {d : ℕ}
    (f : (Fin (d + 1) → V) →ₗ[k] (Fin (d + 1) → W))
    (g : (Fin (d + 2) → V) →ₗ[k] (Fin (d + 2) → W))
    (hl : ∀ x, g (wildL (k := k) x) = wildL (k := k) (f x))
    (hr : ∀ x, g (wildR (k := k) x) = wildR (k := k) (f x)) :
    let u := (LinearMap.proj (R := k) (0 : Fin (d + 1))).comp
      (f.comp (LinearMap.single k (fun _ => V) 0))
    f = wildReplicate u ∧ g = wildReplicate u := by
  let u : V →ₗ[k] W := (LinearMap.proj (0 : Fin (d + 1))).comp
    (f.comp (LinearMap.single k (fun _ => V) 0))
  change f = wildReplicate u ∧ g = wildReplicate u
  have hL (j : Fin (d + 1)) (v : V) := hl (Pi.single j v)
  have hR (j : Fin (d + 1)) (v : V) := hr (Pi.single j v)
  simp only [wildL_single] at hL
  simp only [wildR_single] at hR
  let a (i j : ℕ) (hi : i ≤ d) (hj : j ≤ d) (v : V) : W :=
    f (Pi.single (⟨j, by omega⟩ : Fin (d + 1)) v) ⟨i, by omega⟩
  have hshift (i j : ℕ) (hi : i + 1 ≤ d) (hj : j + 1 ≤ d) (v : V) :
      a (i + 1) (j + 1) hi hj v = a i j (by omega) (by omega) v := by
    let p : Fin (d + 1) := ⟨i, by omega⟩
    let q : Fin (d + 1) := ⟨j, by omega⟩
    let p' : Fin (d + 1) := ⟨i + 1, by omega⟩
    let q' : Fin (d + 1) := ⟨j + 1, by omega⟩
    have h₁ := congrFun (hL q' v) p'.castSucc
    have h₂ := congrFun (hR q v) p.succ
    have hp : p'.castSucc = p.succ := Fin.ext rfl
    have hq : q'.castSucc = q.succ := Fin.ext rfl
    rw [wildL_castSucc, hp, hq] at h₁
    rw [wildR_succ] at h₂
    exact h₁.symm.trans h₂
  have htop (j : ℕ) (hj : j + 1 ≤ d) (v : V) : a 0 (j + 1) (by omega) hj v = 0 := by
    let q : Fin (d + 1) := ⟨j, by omega⟩
    let q' : Fin (d + 1) := ⟨j + 1, by omega⟩
    have h₁ := congrFun (hL q' v) (0 : Fin (d + 1)).castSucc
    have h₂ := congrFun (hR q v) 0
    rw [wildL_castSucc, show q'.castSucc = q.succ from Fin.ext rfl,
      show (0 : Fin (d + 1)).castSucc = 0 from Fin.ext rfl] at h₁
    rw [wildR_zero] at h₂
    exact h₁.symm.trans h₂
  have hbot (j : ℕ) (hj : j < d) (v : V) : a d j le_rfl (by omega) v = 0 := by
    let q : Fin (d + 1) := ⟨j, by omega⟩
    let q' : Fin (d + 1) := ⟨j + 1, by omega⟩
    have h₁ := congrFun (hL q' v) (Fin.last (d + 1))
    have h₂ := congrFun (hR q v) (Fin.last d).succ
    rw [wildL_last, show q'.castSucc = q.succ from Fin.ext rfl,
      show Fin.last (d + 1) = (Fin.last d).succ from Fin.ext rfl] at h₁
    rw [wildR_succ] at h₂
    exact h₂.symm.trans h₁
  have upper (i j : ℕ) (hij : i < j) (hj : j ≤ d) (v : V) :
      a i j (by omega) hj v = 0 := by
    induction i generalizing j with
    | zero =>
      cases j with
      | zero => omega
      | succ j => exact htop j hj v
    | succ i ih =>
      cases j with
      | zero => omega
      | succ j => exact (hshift i j (by omega) hj v).trans (ih j (by omega) (by omega))
  have lowerAux (s i j : ℕ) (hsi : d = i + s) (hji : j < i) (v : V) :
      a i j (by omega) (by omega) v = 0 := by
    induction s generalizing i j with
    | zero =>
      have e : i = d := by omega
      subst i
      exact hbot j hji v
    | succ s ih =>
      exact (hshift i j (by omega) (by omega) v).symm.trans
        (ih (i + 1) (j + 1) (by omega) (by omega))
  have diagonal (i : ℕ) (hi : i ≤ d) (v : V) : a i i hi hi v = u v := by
    induction i with
    | zero => rfl
    | succ i ih => exact (hshift i i hi hi v).trans (ih (by omega))
  have hf : f = wildReplicate u := by
    apply LinearMap.pi_ext
    intro j v
    funext i
    change a i.val j.val (by omega) (by omega) v = u ((Pi.single j v : Fin (d + 1) → V) i)
    rcases lt_trichotomy i.val j.val with h | h | h
    · rw [upper _ _ h (by omega)]
      simp [Pi.single_apply, show i ≠ j from fun e => (ne_of_lt h) (congrArg Fin.val e)]
    · have e : i = j := Fin.ext h
      subst j
      rw [diagonal _ (by omega), Pi.single_eq_same]
    · rw [lowerAux (d - i.val) _ _ (by omega) h]
      simp [Pi.single_apply, show i ≠ j from fun e => (ne_of_gt h) (congrArg Fin.val e)]
  refine ⟨hf, LinearMap.pi_ext fun j v => ?_⟩
  cases j using Fin.lastCases with
  | cast j =>
    rw [← wildL_single (k := k), hl, hf]
    funext i
    cases i using Fin.lastCases <;> simp
  | last =>
    have h : (Fin.last (d + 1)) = (Fin.last d).succ := Fin.ext rfl
    rw [h, ← wildR_single (k := k), hr, hf]
    funext i
    cases i using Fin.cases <;> simp

private def wildDifference (L : (Fin m → V) →ₗ[k] (Fin (m + 1) → V)) :
    ((Fin m → V) × (Fin (m + 1) → V)) →ₗ[k] (Fin (m + 1) → V) :=
  LinearMap.snd _ _ _ - L.comp (LinearMap.fst _ _ _)

@[simp] private theorem wildDifference_apply
    (L : (Fin m → V) →ₗ[k] (Fin (m + 1) → V)) (x : Fin m → V) (y : Fin (m + 1) → V) :
    wildDifference L (x, y) = y - L x := rfl

private def wildDecode (T : Fin m → V →ₗ[k] V) : (Fin (m + 1) → V) →ₗ[k] (Fin m → V) :=
  LinearMap.pi fun i =>
    LinearMap.proj i.succ - (T i).comp (LinearMap.proj (φ := fun _ : Fin (m + 1) => V) 0)

@[simp] private theorem wildDecode_apply (T : Fin m → V →ₗ[k] V)
    (y : Fin (m + 1) → V) (i : Fin m) :
    wildDecode T y i = y i.succ - T i (y 0) := rfl

private theorem wildDecode_rightInv (T : Fin m → V →ₗ[k] V) (x : Fin m → V) :
    wildDecode T (wildR (k := k) x) = x := by ext i; simp

end Matrices

section Encoding

variable {k A : Type} [Field k] [Ring A] [Algebra k A]
  {d : ℕ} (b : Fin (d + 1) → A)

private def wildAct (M : ModuleCat.{0} A) (a : A) : M →ₗ[k] M where
  toFun x := a • x
  map_add' _ _ := smul_add _ _ _
  map_smul' c x := smul_comm a c x

private def wildAt (M : ModuleCat.{0} A) (x : M) : A →ₗ[k] M where
  toFun a := a • x
  map_add' _ _ := add_smul _ _ _
  map_smul' c a := smul_assoc c a x

private def wildObjects (M : ModuleCat.{0} A) : WildNode → ModuleCat.{0} k
  | .left | .tip => ModuleCat.of k (Fin (d + 1) → M)
  | .bottom | .top | .right => ModuleCat.of k (Fin (d + 2) → M)
  | .center => ModuleCat.of k ((Fin (d + 1) → M) × (Fin (d + 2) → M))

private def wildDiagram (M : ModuleCat.{0} A) : WildDiagram k where
  obj := wildObjects (k := k) (d := d) M
  l := ModuleCat.ofHom (LinearMap.inl _ _ _)
  b := ModuleCat.ofHom (LinearMap.inr _ _ _)
  t := ModuleCat.ofHom (wildDifference wildL)
  r := ModuleCat.ofHom (wildDifference wildR)
  e := ModuleCat.ofHom (wildDecode fun i => wildAct M (b i))

private def wildComponent {M N : ModuleCat.{0} A} (h : M ⟶ N) :
    (i : WildNode) → (wildDiagram (k := k) b M).obj i ⟶ (wildDiagram (k := k) b N).obj i
  | .left | .tip => ModuleCat.ofHom (wildReplicate (h.hom.restrictScalars k))
  | .bottom | .top | .right => ModuleCat.ofHom (wildReplicate (h.hom.restrictScalars k))
  | .center => ModuleCat.ofHom ((wildReplicate (h.hom.restrictScalars k)).prodMap
    (wildReplicate (h.hom.restrictScalars k)))

private def wildFunctor : ModuleCat.{0} A ⥤ PMod WildNode k where
  obj M := (wildDiagram b M).diagram
  map {M N} h := by
    let u := h.hom.restrictScalars k
    refine wildNat (wildComponent b h) ?_ ?_ ?_ ?_ ?_
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change (wildReplicate u x, wildReplicate u 0) = (wildReplicate u x, 0)
      rw [map_zero]
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro y
      change (wildReplicate u 0, wildReplicate u y) = (0, wildReplicate u y)
      rw [map_zero]
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      rintro ⟨x, y⟩
      change wildReplicate u (y - wildL (k := k) x) = wildReplicate u y - wildL (k := k) (wildReplicate u x)
      funext i
      cases i using Fin.lastCases <;> simp
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      rintro ⟨x, y⟩
      change wildReplicate u (y - wildR (k := k) x) = wildReplicate u y - wildR (k := k) (wildReplicate u x)
      funext i
      cases i using Fin.cases <;> simp
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro y
      change wildReplicate u (wildDecode (fun i => wildAct M (b i)) y) =
        wildDecode (fun i => wildAct N (b i)) (wildReplicate u y)
      funext i
      change h.hom (y i.succ - b i • y 0) = h.hom (y i.succ) - b i • h.hom (y 0)
      rw [map_sub, map_smul]
  map_id M := by
    apply NatTrans.ext
    funext i
    cases i <;> apply ModuleCat.hom_ext <;> ext x j <;> rfl
  map_comp h g := by
    apply NatTrans.ext
    funext i
    cases i <;> apply ModuleCat.hom_ext <;> ext x j <;> rfl

private theorem wildNatural {D E : WildDiagram k} (a : D.diagram ⟶ E.diagram)
    {i j : WildNode} (h : i ≤ j) (x : D.obj i) :
    a.app j (D.arrow i j x) = E.arrow i j (a.app i x) :=
  congrArg (fun f => f x) (a.naturality (homOfLE h))

private theorem wildPfd {M : ModuleCat.{0} A} (hM : Module.Finite k M) :
    PFD ((wildFunctor (k := k) b).obj M) := by
  let _ := hM
  intro i
  cases i <;> change Module.Finite k (wildObjects (k := k) (d := d) M _) <;>
    first
    | change Module.Finite k (Fin (d + 1) → M); infer_instance
    | change Module.Finite k (Fin (d + 2) → M); infer_instance
    | change Module.Finite k ((Fin (d + 1) → M) × (Fin (d + 2) → M)); infer_instance

private theorem wildFull (hs : Submodule.span k (Set.range b) = ⊤)
    {M N : ModuleCat.{0} A} (a : (wildFunctor (k := k) b).obj M ⟶ (wildFunctor (k := k) b).obj N) :
    ∃ f : M ⟶ N, (wildFunctor (k := k) b).map f = a := by
  let X (M : ModuleCat.{0} A) := Fin (d + 1) → M
  let Y (M : ModuleCat.{0} A) := Fin (d + 2) → M
  let f : X M →ₗ[k] X N := (a.app .left).hom
  let g : Y M →ₗ[k] Y N := (a.app .bottom).hom
  let c : X M × Y M →ₗ[k] X N × Y N := (a.app .center).hom
  let t : Y M →ₗ[k] Y N := (a.app .top).hom
  let r : Y M →ₗ[k] Y N := (a.app .right).hom
  let e : X M →ₗ[k] X N := (a.app .tip).hom
  have hleft (x : X M) : c (x, 0) = (f x, 0) := wildNatural a (by decide : WildNode.left ≤ .center) x
  have hbottom (y : Y M) : c (0, y) = (0, g y) :=
    wildNatural a (by decide : WildNode.bottom ≤ .center) y
  have hcenter (x : X M) (y : Y M) : c (x, y) = (f x, g y) := by
    calc
      c (x, y) = c ((x, 0) + (0, y)) := by simp
      _ = (f x, g y) := by rw [map_add, hleft, hbottom]; simp
  have htop (x : X M) (y : Y M) : t (y - wildL (k := k) x) = g y - wildL (k := k) (f x) := by
    have h := wildNatural a (by decide : WildNode.center ≤ .top) (x, y)
    change t (y - wildL (k := k) x) = (c (x, y)).2 - wildL (k := k) (c (x, y)).1 at h
    simpa only [hcenter] using h
  have hright (x : X M) (y : Y M) : r (y - wildR (k := k) x) = g y - wildR (k := k) (f x) := by
    have h := wildNatural a (by decide : WildNode.center ≤ .right) (x, y)
    change r (y - wildR (k := k) x) = (c (x, y)).2 - wildR (k := k) (c (x, y)).1 at h
    simpa only [hcenter] using h
  have ht : t = g := LinearMap.ext fun y => by simpa using htop 0 y
  have hr : r = g := LinearMap.ext fun y => by simpa using hright 0 y
  rw [ht] at htop
  rw [hr] at hright
  obtain ⟨hf, hg⟩ := wildBlock_scalar f g
    (fun x => by simpa using htop x 0) (fun x => by simpa using hright x 0)
  let u : M →ₗ[k] N := (LinearMap.proj (0 : Fin (d + 1))).comp
    (f.comp (LinearMap.single k (fun _ => M) 0))
  change f = wildReplicate u at hf
  change g = wildReplicate u at hg
  let S := fun i => wildAct (k := k) M (b i)
  let T := fun i => wildAct (k := k) N (b i)
  have heq (y : Y M) : e (wildDecode S y) = wildDecode T (r y) :=
    wildNatural a (by decide : WildNode.right ≤ .tip) y
  rw [hr, hg] at heq
  have he : e = wildReplicate u := by
    apply LinearMap.ext
    intro x
    funext i
    have h := congrFun (heq (wildR (k := k) x)) i
    rw [wildDecode_rightInv] at h
    change e x i = u (wildR (k := k) x i.succ) - T i (u (wildR (k := k) x 0)) at h
    change e x i = u (x i)
    simpa only [wildR_succ, wildR_zero, map_zero, sub_zero] using h
  rw [he] at heq
  have hb (i : Fin (d + 1)) (x : M) : u (b i • x) = b i • u x := by
    let y : Fin (d + 2) → M := Fin.cons (α := fun _ => M) x fun _ => 0
    have h := congrFun (heq y) i
    change u (y i.succ - b i • y 0) = u (y i.succ) - b i • u (y 0) at h
    have h' : -u (b i • x) = -(b i • u x) := by
      simpa [y] using h
    exact neg_injective h'
  let w : M →ₗ[A] N :=
    { toFun := u
      map_add' := u.map_add
      map_smul' := fun z x => by
        exact DFunLike.congr_fun (LinearMap.ext_on_range hs
          (f := u.comp (wildAt M x)) (g := wildAt N (u x)) fun i => hb i x) z }
  refine ⟨ModuleCat.ofHom w, ?_⟩
  apply NatTrans.ext
  funext i
  cases i with
  | left => exact ModuleCat.hom_ext hf.symm
  | bottom => exact ModuleCat.hom_ext hg.symm
  | center =>
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨x, y⟩
    change (wildReplicate u x, wildReplicate u y) = c (x, y)
    rw [hcenter, hf, hg]
  | top => exact ModuleCat.hom_ext (ht.trans hg).symm
  | right => exact ModuleCat.hom_ext (hr.trans hg).symm
  | tip => exact ModuleCat.hom_ext he.symm

private def wildFullyFaithful (hs : Submodule.span k (Set.range b) = ⊤) :
    (wildFunctor (k := k) b).FullyFaithful := by
  let F := wildFunctor (k := k) b
  have hf {M N : ModuleCat.{0} A} (f g : M ⟶ N) (h : F.map f = F.map g) : f = g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact congrArg (fun a : F.obj M ⟶ F.obj N =>
      (a.app WildNode.left).hom (fun _ => x) (0 : Fin (d + 1))) h
  refine ⟨fun a => Classical.choose (wildFull b hs a), fun a => Classical.choose_spec (wildFull b hs a), ?_⟩
  intro M N f
  exact hf _ _ (Classical.choose_spec (wildFull b hs (F.map f)))

private instance : (wildFunctor (k := k) b).PreservesZeroMorphisms where
  map_zero M N := by
    apply NatTrans.ext
    funext i
    cases i <;> apply ModuleCat.hom_ext <;> apply LinearMap.ext <;> intro x <;> rfl

end Encoding

section Extension

open Limits

variable {k Q P : Type} [Field k] [PartialOrder Q] [PartialOrder P]

private theorem wildFreeCover [Fintype Q] (X : PMod Q k) (hX : PFD X) :
    ∃ (g : ℕ) (a : Fin g → Q) (p : free k (Fin g) a ⟶ X), Epi p := by
  classical
  letI (x : Q) : Module.Finite k (X.obj x) := hX x
  let I := (x : Q) × Fin (Module.finrank k (X.obj x))
  let g := Fintype.card I
  let i : Fin g ≃ I := (Fintype.equivFin I).symm
  let a (j : Fin g) : Q := (i j).1
  let v (j : Fin g) : X.obj (a j) := Module.finBasis k (X.obj (a j)) (i j).2
  let p := freeDesc X a v
  refine ⟨g, a, p, (NatTrans.epi_iff_epi_app p).mpr fun x =>
    (ModuleCat.epi_iff_surjective _).mpr ?_⟩
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← (Module.finBasis k (X.obj x)).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  let l := i.symm ⟨x, j⟩
  have hl : i l = ⟨x, j⟩ := i.apply_symm_apply _
  have h : a l ≤ x := (congrArg Sigma.fst hl).le
  refine ⟨((free k (Fin g) a).map (homOfLE h)) (gen _ a l), ?_⟩
  change (p.app x).hom (((free k (Fin g) a).map (homOfLE h)).hom (gen _ a l)) = _
  rw [app_map_gen, freeDesc_gen]
  suffices hh : ∀ (t : I), t = ⟨x, j⟩ → ∀ (ht : t.1 ≤ x),
      (X.map (homOfLE ht)).hom (Module.finBasis k (X.obj t.1) t.2) =
        Module.finBasis k (X.obj x) j from hh _ hl h
  intro t ht _
  subst t
  change (X.map (𝟙 x)).hom _ = _
  rw [X.map_id]
  rfl

private theorem wildFinitePresentation [Fintype Q] (X : PMod Q k) (hX : PFD X) :
    finitelyPresentedOver X := by
  obtain ⟨g, a, p, hp⟩ := wildFreeCover X hX
  letI := hp
  have hK : PFD (kernel p) := by
    intro x
    letI : Module.Finite k ((free k (Fin g) a).obj x) :=
      inferInstanceAs (Module.Finite k (Finsupp.supported k k {j | a j ≤ x}))
    letI : Mono ((kernel.ι p).app x) := (NatTrans.mono_iff_mono_app _).mp inferInstance x
    exact Module.Finite.of_injective ((kernel.ι p).app x).hom
      ((ModuleCat.mono_iff_injective _).mp inferInstance)
  obtain ⟨r, b, q, hq⟩ := wildFreeCover (kernel p) hK
  letI := hq
  have hz : (q ≫ kernel.ι p) ≫ p = 0 := by simp
  refine ⟨g, r, a, b, q ≫ kernel.ι p, p, hz, ?_, hp⟩
  apply (ShortComplex.exact_iff_epi_kernel_lift _).mpr
  change Epi (kernel.lift p (q ≫ kernel.ι p) hz)
  have he : kernel.lift p (q ≫ kernel.ι p) hz = q := by
    apply (cancel_mono (kernel.ι p)).mp
    exact kernel.lift_ι _ _ _
  rw [he]
  exact hq

private def wildLanFree (J : Q ⥤ P) {I : Type} (a : I → Q) :
    J.lan.obj (free k I a) ≅ free k I (J.obj ∘ a) := by
  let L := J.lan (H := ModuleCat.{0} k)
  let R := (CategoryTheory.Functor.whiskeringLeft Q P (ModuleCat.{0} k)).obj J
  let H : L ⊣ R := J.lanAdjunction (ModuleCat.{0} k)
  let X := free k I a
  let Y := free k I (J.obj ∘ a)
  let u : X ⟶ R.obj Y := freeDesc _ a (gen I (J.obj ∘ a))
  let f : L.obj X ⟶ Y := (H.homEquiv _ _).symm u
  let v (i : I) := (H.unit.app X).app (a i) (gen I a i)
  let g : Y ⟶ L.obj X := freeDesc _ (J.obj ∘ a) v
  have hf : H.unit.app X ≫ R.map f = u :=
    (H.homEquiv_unit X Y f).symm.trans (Equiv.apply_symm_apply _ _)
  have hu (i : I) : (u.app (a i)).hom (gen I a i) = gen I (J.obj ∘ a) i :=
    freeDesc_gen _ a _ i
  have hv (i : I) : (g.app ((J.obj ∘ a) i)).hom (gen I (J.obj ∘ a) i) = v i :=
    freeDesc_gen _ (J.obj ∘ a) _ i
  have hg : H.unit.app X = u ≫ R.map g := by
    apply free_hom_ext
    intro i
    change v i = (g.app ((J.obj ∘ a) i)).hom ((u.app (a i)).hom (gen I a i))
    rw [hu, hv]
  refine ⟨f, g, ?_, ?_⟩
  · apply (H.homEquiv X (L.obj X)).injective
    rw [H.homEquiv_unit, H.homEquiv_unit]
    change H.unit.app X ≫ R.map (f ≫ g) = H.unit.app X ≫ R.map (𝟙 (L.obj X))
    rw [R.map_comp, R.map_id, ← Category.assoc, hf, ← hg]
    exact (Category.comp_id (H.unit.app X)).symm
  · apply free_hom_ext
    intro i
    have hh := congrArg (fun l : X ⟶ R.obj Y => (l.app (a i)) (gen I a i)) hf
    change (f.app ((J.obj ∘ a) i)).hom (v i) = (u.app (a i)).hom (gen I a i) at hh
    change (f.app ((J.obj ∘ a) i)).hom ((g.app ((J.obj ∘ a) i)).hom (gen I (J.obj ∘ a) i)) = _
    rw [hv, hh, hu]
    rfl

private theorem wildLanPresentation (J : Q ⥤ P) (X : PMod Q k)
    (hX : finitelyPresentedOver X) : finitelyPresentedOver ((J.lan (H := ModuleCat.{0} k)).obj X) := by
  obtain ⟨g, r, a, b, f, p, hz, he, hp⟩ := hX
  let L := J.lan (H := ModuleCat.{0} k)
  letI : L.IsLeftAdjoint := (J.lanAdjunction (ModuleCat.{0} k)).isLeftAdjoint
  let S := ShortComplex.mk f p hz
  have he' : (S.map L).Exact ∧ Epi (L.map p) :=
    (S.map L).exact_and_epi_g_iff_g_is_cokernel.mpr
      ⟨CokernelCofork.mapIsColimit _ (he.gIsCokernel) L⟩
  let ea := wildLanFree (k := k) J a
  let eb := wildLanFree (k := k) J b
  let f' := eb.inv ≫ L.map f ≫ ea.hom
  let p' := ea.inv ≫ L.map p
  have hz' : f' ≫ p' = 0 := by
    simp only [f', p', Category.assoc, Iso.hom_inv_id_assoc, ← L.map_comp, hz, Functor.map_zero,
      comp_zero]
  let T := ShortComplex.mk f' p' hz'
  have e : T ≅ S.map L := ShortComplex.isoMk eb.symm ea.symm (Iso.refl _)
    (by simp [T, S, f']) (by simp [T, S, p'])
  letI := he'.2
  exact ⟨g, r, J.obj ∘ a, J.obj ∘ b, f', p', hz', (ShortComplex.exact_iff_of_iso e).mpr he'.1, inferInstance⟩

private def wildOrderEmbedding {n : ℕ} {R : Type} [PartialOrder R] (hn : 2 ≤ n)
    (j : Fin 4 ↪o R) : WildNode ↪o (Fin n → R) := by
  let f (x : WildNode) (i : Fin n) := if i.val = 0 then j (wildCoord x).1
    else if i.val = 1 then j (wildCoord x).2.castSucc else j 0
  have hle {x y : WildNode} : f x ≤ f y ↔ x ≤ y := by
    change f x ≤ f y ↔ wildCoord x ≤ wildCoord y
    constructor
    · intro h
      have h0 := h (⟨0, by omega⟩ : Fin n)
      have h1 := h (⟨1, by omega⟩ : Fin n)
      simp only [f, if_pos rfl] at h0
      change (if 1 = 0 then _ else if 1 = 1 then _ else _) ≤ _ at h1
      simp [f] at h1
      exact ⟨j.le_iff_le.mp h0, h1⟩
    · intro h i
      dsimp [f]
      split_ifs <;> first | exact j.monotone h.1 | exact j.monotone (Fin.castSucc_le_castSucc_iff.mpr h.2) | exact le_rfl
  exact { toFun := f
          inj' := fun _ _ h => le_antisymm (hle.mp h.le) (hle.mp h.ge)
          map_rel_iff' := hle }

private def wildLanFullyFaithful (G : Q ↪o P) : (G.monotone.functor.lan (H := ModuleCat.{0} k)).FullyFaithful := by
  let J := G.monotone.functor
  let hJ : J.FullyFaithful :=
    { preimage := fun f => homOfLE (G.le_iff_le.mp (leOfHom f))
      map_preimage := fun _ => Subsingleton.elim _ _
      preimage_map := fun _ => Subsingleton.elim _ _ }
  let _ : J.Full := hJ.full
  let _ : J.Faithful := hJ.faithful
  exact (J.lanAdjunction (ModuleCat k)).fullyFaithfulLOfIsIsoUnit

end Extension

section Indecomposable

open Limits

private theorem wildTrivialIdempotent {C : Type*} [Category C] [Abelian C] {M : C}
    (hM : Indecomposable M) (e : M ⟶ M) (he : e ≫ e = e) : e = 0 ∨ e = 𝟙 M := by
  let f := 𝟙 M - e
  let i := kernel.ι f
  let r := kernel.lift f e (by simp [f, Preadditive.comp_sub, he])
  have hri : r ≫ i = e := kernel.lift_ι _ _ _
  have hie : i ≫ e = i := by
    have h := kernel.condition f
    change i ≫ (𝟙 M - e) = 0 at h
    exact (sub_eq_zero.mp (by simpa only [Preadditive.comp_sub, Category.comp_id] using h)).symm
  have hir : i ≫ r = 𝟙 _ := by
    apply (cancel_mono i).mp
    simpa only [Category.assoc, Category.id_comp, hri] using hie
  letI : IsSplitMono i := IsSplitMono.mk' ⟨r, hir⟩
  have hb := isBilimitBinaryBiconeOfIsSplitMonoOfCokernel (cokernelIsCokernel i)
  rcases hM.2 _ _ (biprod.uniqueUpToIso _ _ hb) with h | h
  · left
    rw [← hri]
    have hr : r = 0 := h.eq_of_tgt _ _
    simp [hr]
  · right
    haveI : Epi i := Preadditive.epi_of_isZero_cokernel i h
    apply (cancel_epi i).mp
    simpa only [Category.comp_id] using hie

private theorem wildIndecomposable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
    (F : C ⥤ D) [F.PreservesZeroMorphisms] (hF : F.FullyFaithful) {M : C} (hM : Indecomposable M) :
    Indecomposable (F.obj M) := by
  refine ⟨fun h => hM.1 ((IsZero.iff_id_eq_zero _).mpr (hF.map_injective ?_)), ?_⟩
  · rw [F.map_id, F.map_zero]
    exact (IsZero.iff_id_eq_zero _).mp h
  · intro Y Z i
    let e := i.hom ≫ biprod.fst ≫ biprod.inl ≫ i.inv
    let a := hF.preimage e
    have ha : F.map a = e := hF.map_preimage e
    have hh : a ≫ a = a := hF.map_injective (by rw [F.map_comp, ha]; simp [e])
    have hy : biprod.inl ≫ i.inv ≫ e ≫ i.hom ≫ biprod.fst = 𝟙 Y := by simp [e]
    have hz : biprod.inr ≫ i.inv ≫ e ≫ i.hom ≫ biprod.snd = (0 : Z ⟶ Z) := by simp [e]
    rcases wildTrivialIdempotent hM a hh with h | h
    · left
      rw [← ha, h, F.map_zero] at hy
      exact (IsZero.iff_id_eq_zero _).mpr (by simpa using hy.symm)
    · right
      rw [← ha, h, F.map_id] at hz
      exact (IsZero.iff_id_eq_zero _).mpr (by simpa using hz)

end Indecomposable

/-- Appendix A, p. 24. Finite-dimensional representations of a finite-dimensional algebra embed into indecomposable persistence over a product of chains. -/
theorem wild_representation (P : Type) [LinearOrder P] (hP : Nonempty (Fin 4 ↪o P)) (hn : 2 ≤ n)
    (A : Type) [Ring A] [Algebra k A] [Module.Finite k A] :
    ∃ F : ModuleCat.{0} A ⥤ PMod (Fin n → P) k,
      (∀ M : ModuleCat.{0} A, Module.Finite k M → finitelyPresentedOver (F.obj M)) ∧
      (∀ M : ModuleCat.{0} A, Module.Finite k M → Indecomposable M → Indecomposable (F.obj M)) ∧
      (∀ M N : ModuleCat.{0} A, Module.Finite k M → Module.Finite k N →
        Nonempty (F.obj M ≅ F.obj N) → Nonempty (M ≅ N)) := by
  obtain ⟨j⟩ := hP
  obtain ⟨d, v, hv⟩ := Module.Finite.exists_fin (R := k) (M := A)
  let b := Fin.snoc (α := fun _ : Fin (d + 1) => A) v 0
  have hb : Submodule.span k (Set.range b) = ⊤ := by
    rw [← top_le_iff, ← hv]
    exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i.castSucc, Fin.snoc_castSucc _ _ _⟩)
  letI : Category (Fin n → P) := Preorder.smallCategory _
  let G := wildOrderEmbedding hn j
  let J : WildNode ⥤ (Fin n → P) := G.monotone.functor
  let L := J.lan (H := ModuleCat.{0} k)
  letI : L.IsLeftAdjoint := (J.lanAdjunction (ModuleCat.{0} k)).isLeftAdjoint
  let F := wildFunctor (k := k) b ⋙ L
  have hF : F.FullyFaithful := (wildFullyFaithful b hb).comp (wildLanFullyFaithful G)
  exact ⟨F, fun M hM => wildLanPresentation J _ (wildFinitePresentation _ (wildPfd b hM)),
    fun _ _ hM => wildIndecomposable F hF hM, fun _ _ _ _ ⟨e⟩ => ⟨hF.preimageIso e⟩⟩

def PrimitiveIdempotent {R : Type*} [Ring R] (x : R) : Prop :=
  IsIdempotentElem x ∧ x ≠ 0 ∧ ∀ i e, IsIdempotentElem i → IsIdempotentElem e →
    i * e = 0 → e * i = 0 → x = i + e → i = 0 ∨ e = 0

def IsRootElement {R : Type*} [Ring R] (x : R) : Prop :=
  ∀ y, IsIdempotentElem (x * y) → x * y = 0

def CompletelyPrimary (R : Type*) [Ring R] : Prop :=
  (∀ x y : R, IsRootElement x → IsRootElement y → IsRootElement (x + y)) ∧
    ∀ x : R, IsIdempotentElem x → x ≠ 0 → PrimitiveIdempotent x

private theorem root_iff_nonunit {R : Type*} [Ring R] [Nontrivial R]
    (h : ∀ a : R, IsIdempotentElem a → a = 0 ∨ a = 1) (x : R) :
    IsRootElement x ↔ ¬ IsUnit x := by
  constructor
  · intro hx hu
    obtain ⟨y, hy⟩ := hu.exists_right_inv
    exact one_ne_zero (hy.symm.trans (hx y (by rw [hy]; exact IsIdempotentElem.one)))
  · intro hx y hy
    rcases h (x * y) hy with hz | hxy
    · exact hz
    · exfalso
      have hyx : IsIdempotentElem (y * x) := by
        unfold IsIdempotentElem
        rw [mul_assoc y x, ← mul_assoc x y, hxy, one_mul]
      rcases h (y * x) hyx with hz | he
      · have hx0 : x = 0 := by
          calc
            x = (x * y) * x := by rw [hxy, one_mul]
            _ = 0 := by rw [mul_assoc, hz, mul_zero]
        rw [hx0, zero_mul] at hxy
        exact zero_ne_one hxy
      · exact hx ⟨⟨x, y, hxy, he⟩, rfl⟩

/-- Lemma A.1, pp. 24–25. A nonzero unital ring is local exactly when it is completely primary. -/
theorem lemmaA_1 (R : Type*) [Ring R] [Nontrivial R] : IsLocalRing R ↔ CompletelyPrimary R := by
  constructor
  · intro hR
    let _ : IsLocalRing R := hR
    have h : ∀ a : R, IsIdempotentElem a → a = 0 ∨ a = 1 := by
      intro a ha
      rcases IsLocalRing.isUnit_or_isUnit_one_sub_self a with hu | hu
      · exact Or.inr ((IsIdempotentElem.iff_eq_one_of_isUnit hu).mp ha)
      · have he := (IsIdempotentElem.iff_eq_one_of_isUnit hu).mp ha.one_sub
        exact Or.inl (calc
          a = 1 - (1 - a) := (sub_sub_cancel _ _).symm
          _ = 0 := by rw [he, sub_self])
    refine ⟨fun x y hx hy => (root_iff_nonunit h _).mpr
      (IsLocalRing.nonunits_add ((root_iff_nonunit h _).mp hx) ((root_iff_nonunit h _).mp hy)), ?_⟩
    intro x hx hne
    refine ⟨hx, hne, fun i e hi he hie _ _ => ?_⟩
    rcases h i hi with hzero | hone
    · exact Or.inl hzero
    · exact Or.inr (by simpa [hone] using hie)
  · rintro ⟨hadd, hprim⟩
    have h : ∀ a : R, IsIdempotentElem a → a = 0 ∨ a = 1 := by
      intro a ha
      exact ((hprim 1 IsIdempotentElem.one one_ne_zero).2.2 a (1 - a) ha ha.one_sub
        ha.mul_one_sub_self ha.one_sub_mul_self (by abel)).imp_right
          (fun hz => (sub_eq_zero.mp hz).symm)
    exact IsLocalRing.of_nonunits_add fun x y hx hy => (root_iff_nonunit h _).mp
      (hadd x y ((root_iff_nonunit h _).mpr hx) ((root_iff_nonunit h _).mpr hy))

def largeFiberClasses (C : ℕ) : Set (FiniteModuleSpace n k) :=
  {x | ∃ (M : PM n k) (hM : FinitelyPresented M) (p : Grade n),
    moduleClass M hM = x ∧ C ≤ Module.finrank k (M.obj p)}

private theorem exists_fiber_step (hn : 1 ≤ n) {M : PM n k} (hM : FinitelyPresented M)
    (p : Grade n) : ∃ d : ℝ≥0, 0 < d ∧ IsIso (step M
      (show p ≤ p + diagonal n (d + d) from fun _ => le_add_of_nonneg_right (d + d).property)) := by
  obtain ⟨S, ⟨e⟩⟩ := (lemma2_1 hn M (finitelyPresented_pfd hM)).mp hM
  let D := insert (1 : ℝ) (((S ×ˢ (Finset.univ : Finset (Fin n))).image
    fun q => q.1 - p q.2).filter (0 < ·))
  have hD : D.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let s := D.min' hD
  have hs : 0 < s := by
    rcases Finset.mem_insert.mp (Finset.min'_mem D hD) with he | he
    · change s = 1 at he
      rw [he]
      norm_num
    · exact (Finset.mem_filter.mp he).2
  let d : ℝ≥0 := ⟨s / 3, by positivity⟩
  refine ⟨d, show 0 < s / 3 by positivity, ?_⟩
  apply lemma2_2 (finiteGrid_hasFloors S)
    (show IsGridExtension (finiteGrid n S) M from ⟨restrict _ M, ⟨e⟩⟩)
  intro q hq i
  change (q i : ℝ) ≤ p i
  by_contra! hlt
  have hm : (q i : ℝ) - p i ∈ D := Finset.mem_insert_of_mem <| Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨((q i : ℝ), i), Finset.mem_product.mpr
      ⟨(q i).property, Finset.mem_univ i⟩, rfl⟩, sub_pos.mpr hlt⟩
  have hb : s ≤ (q i : ℝ) - p i := Finset.min'_le D _ hm
  have hi := hq i
  change (q i : ℝ) ≤ p i + ((d + d : ℝ≥0) : ℝ) at hi
  rw [NNReal.coe_add] at hi
  change (q i : ℝ) ≤ p i + (s / 3 + s / 3) at hi
  linarith

/-- Lemma A.2, p. 25. Modules with a fiber of size at least C form an open set. -/
theorem largeFiber_open (hn : 1 ≤ n) (C : ℕ) :
    IsOpen (largeFiberClasses (n := n) (k := k) C) := by
  apply EMetric.isOpen_iff.mpr
  rintro x ⟨M, hM, p, rfl, hp⟩
  obtain ⟨d, hd, hiso⟩ := exists_fiber_step hn hM p
  refine ⟨d, ENNReal.coe_pos.mpr hd, ?_⟩
  intro y
  refine Quotient.inductionOn y ?_
  rintro ⟨N, hN⟩ hy
  change edist (moduleClass N hN) (moduleClass M hM) < (d : ℝ≥0∞) at hy
  rw [edist_comm, edist_moduleClass] at hy
  obtain ⟨δ, hδ, ⟨a⟩⟩ := exists_interleaving_lt hy
  have hb : p + diagonal n δ + diagonal n δ ≤ p + diagonal n (d + d) := by
    intro i
    change p i + (δ : ℝ) + (δ : ℝ) ≤ p i + ((d + d : ℝ≥0) : ℝ)
    rw [NNReal.coe_add]
    linarith [NNReal.coe_lt_coe.mpr hδ]
  let f : M.obj p ⟶ N.obj (p + diagonal n δ) := a.forward.app p
  let g : N.obj (p + diagonal n δ) ⟶ M.obj (p + diagonal n δ + diagonal n δ) :=
    a.backward.app (p + diagonal n δ)
  have hfg : f ≫ g = step M (show p ≤ p + diagonal n δ + diagonal n δ from
    (le_add_of_nonneg_right (fun _ => δ.property)).trans
      (le_add_of_nonneg_right (fun _ => δ.property))) := a.forward_backward p
  let _ : IsIso (f ≫ g ≫ step M hb) := by
    rw [← Category.assoc, hfg]
    simpa only [step, ← CategoryTheory.Functor.map_comp, homOfLE_comp] using hiso
  have hf : Function.Injective f.hom := by
    intro u v huv
    apply (ConcreteCategory.bijective_of_isIso (f ≫ g ≫ step M hb)).1
    simp only [ModuleCat.comp_apply, huv]
  let _ := finitelyPresented_pfd hN (p + diagonal n δ)
  exact ⟨N, hN, _, rfl, hp.trans (LinearMap.finrank_le_finrank_of_injective hf)⟩

private theorem finitelyPresented_biprod {A B : PM n k} (hA : FinitelyPresented A)
    (hB : FinitelyPresented B) : FinitelyPresented (A ⊞ B) := by
  let F := pairFunction A B
  have hF (i : WalkingPair) : FinitelyPresented (F i) := by
    cases i
    · exact hA
    · exact hB
  let e : (∐ F) ≅ A ⊞ B := (biproduct.isoCoproduct F).symm ≪≫
    biprod.uniqueUpToIso A B
      ((Bicone.toBinaryBiconeIsBilimit _).symm (biproduct.isBilimit F))
  obtain ⟨T⟩ := finitelyPresented_coproduct F hF
  refine ⟨⟨T.generators, T.relations, T.genGrade, T.relGrade, T.relation, T.quotient ≫ e.hom,
    ?_, ?_⟩⟩
  · intro p
    exact (ConcreteCategory.bijective_of_isIso (e.hom.app p)).2.comp (T.surjective p)
  · intro p
    rw [T.exact p]
    ext v
    change (T.quotient.app p).hom v = 0 ↔ (e.hom.app p).hom ((T.quotient.app p).hom v) = 0
    rw [← map_zero (e.hom.app p).hom, (ConcreteCategory.bijective_of_isIso (e.hom.app p)).1.eq_iff]

private theorem appendix_short_box (hn : 1 ≤ n) (C : ℕ) (s : ℝ≥0) (hs : 0 < s) :
    ∃ Q : PM n k, FinitelyPresented Q ∧ IsTrivial s Q ∧
      ∃ j : (Fin C →₀ k) →ₗ[k] Q.obj 0, Function.Injective j := by
  let g (_ : Fin C) : Grade n := 0
  let r (_ : Fin C) : Grade n := diagonal n s
  let G := free k (Fin C) g
  let R := free k (Fin C) r
  have hgr (i : Fin C) : g i ≤ r i := fun _ => s.property
  let f : R ⟶ G :=
    { app := fun p => ModuleCat.ofHom <|
        Submodule.inclusion (Finsupp.supported_mono fun i hi => (hgr i).trans hi)
      naturality := by
        intro p q u
        apply ModuleCat.hom_ext
        ext v
        rfl }
  let Q := cokernel f
  let q := cokernel.π f
  have hsurj (p : Grade n) : Function.Surjective (q.app p).hom := by
    let E := (evaluation (Grade n) (ModuleCat k)).obj p
    exact (ModuleCat.epi_iff_surjective (E.map q)).mp inferInstance
  have hex (p : Grade n) : LinearMap.range (f.app p).hom = LinearMap.ker (q.app p).hom := by
    let E := (evaluation (Grade n) (ModuleCat k)).obj p
    exact ((ShortComplex.exact_cokernel f).map E).moduleCat_range_eq_ker
  have hz (p : Grade n) (v : G.obj p) (hv : v ∈ LinearMap.range (f.app p).hom) :
      (q.app p).hom v = 0 := LinearMap.mem_ker.mp (hex p ▸ hv)
  refine ⟨Q, ⟨⟨C, C, g, r, f, q, hsurj, hex⟩⟩, ?_, ?_⟩
  · apply NatTrans.ext
    funext p
    let y := p + diagonal n s
    have hpy : p ≤ y := fun _ => le_add_of_nonneg_right s.property
    change step Q hpy = 0
    by_cases hp : (0 : Grade n) ≤ p
    · have hy : diagonal n s ≤ y := fun i => le_add_of_nonneg_left (hp i)
      let _ : Subsingleton (Q.obj y) := ⟨fun u v => by
        obtain ⟨a, rfl⟩ := hsurj y u
        obtain ⟨b, rfl⟩ := hsurj y v
        have h (w : G.obj y) : w ∈ LinearMap.range (f.app y).hom :=
          ⟨⟨w.val, (Finsupp.mem_supported' k _).mpr (fun i hi => (hi hy).elim)⟩, Subtype.ext rfl⟩
        exact (hz y a (h a)).trans (hz y b (h b)).symm⟩
      exact (ModuleCat.isZero_of_subsingleton _).eq_of_tgt _ _
    · let _ : Subsingleton (Q.obj p) := ⟨fun u v => by
        obtain ⟨a, rfl⟩ := hsurj p u
        obtain ⟨b, rfl⟩ := hsurj p v
        apply congrArg (q.app p).hom
        exact Subtype.ext (Finsupp.ext fun i =>
          (((Finsupp.mem_supported' k a.val).mp a.property) i hp).trans
            ((((Finsupp.mem_supported' k b.val).mp b.property) i hp).symm))⟩
      exact (ModuleCat.isZero_of_subsingleton _).eq_of_src _ _
  · let j : (Fin C →₀ k) →ₗ[k] G.obj 0 :=
      { toFun := fun z => ⟨z, (Finsupp.mem_supported' k _).mpr (fun i hi =>
          (hi (show g i ≤ (0 : Grade n) from le_rfl)).elim)⟩
        map_add' := fun _ _ => Subtype.ext rfl
        map_smul' := fun _ _ => Subtype.ext rfl }
    refine ⟨(q.app 0).hom.comp j, ?_⟩
    have hp : ¬ diagonal n s ≤ (0 : Grade n) :=
      fun h => not_le_of_gt (NNReal.coe_pos.mpr hs) (h ⟨0, hn⟩)
    have hq : Function.Injective (q.app 0).hom := by
      apply LinearMap.ker_eq_bot.mp
      rw [← hex]
      apply le_antisymm ?_ bot_le
      rintro _ ⟨v, rfl⟩
      have hv : v = 0 := Subtype.ext (Finsupp.ext fun i =>
        ((Finsupp.mem_supported' k v.val).mp v.property) i hp)
      rw [hv, map_zero]
      exact Submodule.zero_mem _
    intro a b hab
    exact congrArg Subtype.val (hq hab)

/-- Lemma A.2, p. 25. A short box is an arbitrarily small way to add a large fiber. -/
theorem largeFiber_dense (hn : 1 ≤ n) (C : ℕ) :
    Dense (largeFiberClasses (n := n) (k := k) C) := by
  intro x
  refine Quotient.inductionOn x (fun M => EMetric.mem_closure_iff.mpr ?_)
  intro ε hε
  have hex : ∃ d : ℝ≥0, 0 < d ∧ (d : ℝ≥0∞) ≤ ε := by
    by_cases h : ε = ⊤
    · exact ⟨1, zero_lt_one, h ▸ le_top⟩
    · refine ⟨ε.toNNReal, ?_, (ENNReal.coe_toNNReal h).le⟩
      exact ENNReal.coe_pos.mp (by simpa only [ENNReal.coe_toNNReal h] using hε)
  obtain ⟨d, hd, hde⟩ := hex
  obtain ⟨Q, hQ, ht, j, hj⟩ := appendix_short_box (k := k) hn C d hd
  let N := Q ⊞ M.val
  have hN : FinitelyPresented N := finitelyPresented_biprod hQ M.property
  refine ⟨moduleClass N hN, ⟨N, hN, 0, rfl, ?_⟩, ?_⟩
  · let _ := finitelyPresented_pfd hN 0
    let f : Q ⟶ N := biprod.inl
    let r : N ⟶ Q := biprod.fst
    have hfr : f.app 0 ≫ r.app 0 = 𝟙 (Q.obj 0) := by
      rw [← NatTrans.comp_app, show f ≫ r = 𝟙 Q from biprod.inl_fst, NatTrans.id_app]
    have hf : Function.Injective (f.app 0).hom := by
      intro u v huv
      exact (show (f.app 0 ≫ r.app 0).hom u = (f.app 0 ≫ r.app 0).hom v by
        simp only [ModuleCat.comp_apply, huv]) |> fun h => by simpa [hfr] using h
    have h := LinearMap.finrank_le_finrank_of_injective (f := (f.app 0).hom.comp j) (hf.comp hj)
    simpa only [Module.finrank_finsupp_self, Fintype.card_fin] using h
  · change edist (moduleClass M.val M.property) (moduleClass N hN) < ε
    rw [edist_comm, edist_moduleClass]
    let e : (0 : PM n k) ⊞ M.val ≅ M.val :=
      ⟨biprod.snd, biprod.inr, by
        apply biprod.hom_ext'
        · exact (isZero_zero (PM n k)).eq_of_src _ _
        · simp, biprod.inr_snd⟩
    rw [← interleavingDist_congr (Iso.refl N) e]
    have hi := (trivial_iff_interleaved_zero d Q).mp ht
    have hq : interleavingDist Q 0 ≤ ((d / 2 : ℝ≥0) : ℝ≥0∞) :=
      iInf_le_of_le _ (iInf_le _ hi)
    have hd' : (d / 2 : ℝ≥0) < d := by
      have hpos := NNReal.coe_pos.mpr hd
      exact NNReal.coe_lt_coe.mp (by push_cast; linarith)
    exact ((lemma3_2 Q 0 M.val).trans hq).trans_lt ((ENNReal.coe_lt_coe.mpr hd').trans_le hde)

/-- Lemma A.2, p. 25. A finitely presented module has a uniform finite bound on its fiber dimensions. -/
theorem largeFiber_iInter_empty : (⋂ C, largeFiberClasses (n := n) (k := k) C) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x
  refine Quotient.inductionOn x ?_
  rintro ⟨M, hM⟩ hx
  obtain ⟨A⟩ := hM
  obtain ⟨N, hN, p, he, hp⟩ := Set.mem_iInter.mp hx (A.generators + 1)
  obtain ⟨e⟩ : Nonempty (N ≅ M) := Quotient.exact he
  let E := (evaluation (Grade n) (ModuleCat k)).obj p
  have hb : Module.finrank k (N.obj p) ≤ A.generators := by
    let V := (free k (Fin A.generators) A.genGrade).obj p
    let _ : Module.Finite k V := inferInstanceAs
      (Module.Finite k (Finsupp.supported k k {i | A.genGrade i ≤ p}))
    let j : V →ₗ[k] (Fin A.generators →₀ k) := Submodule.subtype _
    have h₁ := LinearMap.finrank_le_finrank_of_surjective (A.surjective p)
    have h₂ := LinearMap.finrank_le_finrank_of_injective (f := j) Subtype.val_injective
    have h₃ := (E.mapIso e).toLinearEquiv.finrank_eq
    rw [Module.finrank_finsupp_self, Fintype.card_fin] at h₂
    exact h₃.le.trans (h₁.trans h₂)
  omega

private theorem finiteModuleSpace_nonempty (hn : 1 ≤ n) : Nonempty (FiniteModuleSpace n k) := by
  obtain ⟨Q, hQ, _⟩ := appendix_short_box (k := k) hn 0 1 zero_lt_one
  exact ⟨moduleClass Q hQ⟩

private theorem largeFiber_iInter_residual (hn : 1 ≤ n) :
    (⋂ C, largeFiberClasses (n := n) (k := k) C) ∈ residual (FiniteModuleSpace n k) :=
  countable_iInter_mem.mpr fun C =>
    residual_of_dense_open (largeFiber_open hn C) (largeFiber_dense hn C)

/-- Lemma A.2, p. 25. The finitely presented interleaving space is not Baire. -/
theorem lemmaA_2 (hn : 1 ≤ n) : ¬ BaireSpace (FiniteModuleSpace n k) := by
  intro hB
  let _ := hB
  obtain ⟨x⟩ := finiteModuleSpace_nonempty (k := k) hn
  have h := dense_iInter_of_isOpen_nat
    (largeFiber_open (n := n) (k := k) hn) (largeFiber_dense hn)
  rw [largeFiber_iInter_empty] at h
  have hx := h x
  rw [closure_empty] at hx
  exact hx

/-- Remark 1.5, pp. 3–4. Indecomposability on the finitely presented space is a countable intersection of open dense conditions. -/
theorem indecomposable_iInter (hn : 2 ≤ n) :
    indecomposableClasses (n := n) (k := k) =
      ⋂ j : ℕ, nearlyIndecomposableClasses (1 / (j + 1 : ℕ) : ℝ≥0) := by
  ext x
  rw [Set.mem_iInter]
  constructor
  · rintro ⟨M, hM, rfl, hI⟩ j
    refine ⟨M, hM, rfl, (remark1_5 (by omega) hM).mp hI _ ?_⟩
    positivity
  · intro h
    obtain ⟨M, hM, hMx, _⟩ := h 0
    refine ⟨M, hM, hMx, (remark1_5 (by omega) hM).mpr fun ε hε => ?_⟩
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN, hNx, A, B, hA, ⟨δ, hδ, hB⟩, ⟨e⟩⟩ := h j
    obtain ⟨i⟩ : Nonempty (M ≅ N) := Quotient.exact (hMx.trans hNx.symm)
    refine ⟨A, B, hA, ⟨δ, hδ.trans ?_, hB⟩, ⟨i ≪≫ e⟩⟩
    simpa only [Nat.cast_add, Nat.cast_one] using hj

/-- Remark 1.5, p. 4. Use Corollary 1.1 on each term of the countable intersection. -/
theorem indecomposable_residual (hn : 2 ≤ n) :
    indecomposableClasses (n := n) (k := k) ∈ residual (FiniteModuleSpace n k) := by
  rw [indecomposable_iInter hn]
  exact countable_iInter_mem.mpr fun j =>
    let h := corollary1_1 (n := n) (k := k) hn (ε := 1 / (j + 1 : ℕ)) (by positivity)
    residual_of_dense_open h.1 h.2

/-- Remark 1.5, p. 4, and Lemma A.2. A dense copy of the finitely presented space is meagre in any ambient space.
**Gap (error).** In a Baire ambient space, finitely presented indecomposables cannot form a residual subset of the closure of the finitely presented modules. -/
theorem finiteModuleSpace_image_meagre (hn : 1 ≤ n) {X : Type*} [TopologicalSpace X]
    (f : FiniteModuleSpace n k → X) (hf : Topology.IsEmbedding f) (hd : DenseRange f) :
    IsMeagre (Set.range f) := by
  have h := largeFiber_iInter_residual (n := n) (k := k) hn
  rw [largeFiber_iInter_empty] at h
  have hm : IsMeagre (Set.univ : Set (FiniteModuleSpace n k)) := by
    simpa only [IsMeagre, Set.compl_univ] using h
  simpa only [Set.image_univ] using hf.isInducing.isMeagre_image hm

/-- Remark 1.5, p. 4. The meagre dense embedded image cannot contain a residual set of a Baire space. -/
theorem finitelyPresented_indecomposable_not_residual (hn : 1 ≤ n) {X : Type*} [TopologicalSpace X]
    [BaireSpace X] (f : FiniteModuleSpace n k → X) (hf : Topology.IsEmbedding f) (hd : DenseRange f) :
    f '' indecomposableClasses ∉ residual X := by
  let _ : Nonempty X := (finiteModuleSpace_nonempty (k := k) hn).map f
  intro h
  exact not_isMeagre_of_mem_residual h
    ((finiteModuleSpace_image_meagre hn f hf hd).mono (Set.image_subset_range _ _))

end P2211_15306
