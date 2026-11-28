import P2211_15306.Decomposition
import Mathlib.CategoryTheory.IsConnected

open CategoryTheory CategoryTheory.Limits P2112_11901 P2410_22242 P2208_00300
open scoped Classical ZeroObject

noncomputable section

namespace P2211_15306

universe u v w

section Functors

variable {P : Type w} [PartialOrder P]

def inclusion {S T : Set P} (h : S ⊆ T) : S ⥤ T :=
  (show Monotone (fun x : S => (⟨x.val, h x.property⟩ : T)) from fun _ _ e => e).functor

def intoPoset (S : Set P) : S ⥤ P := (show Monotone (Subtype.val : S → P) from fun _ _ h => h).functor

def onSet {C : Type u} [Category.{v} C] (M : P ⥤ C) (S : Set P) : S ⥤ C := intoPoset S ⋙ M

def onLeftOverlap {C : Type u} [Category.{v} C] {U V : Set P} (M : U ⥤ C) : (U ∩ V : Set P) ⥤ C :=
  inclusion Set.inter_subset_left ⋙ M

def onRightOverlap {C : Type u} [Category.{v} C] {U V : Set P} (N : V ⥤ C) : (U ∩ V : Set P) ⥤ C :=
  inclusion Set.inter_subset_right ⋙ N

def GlueCover (U V : Set P) : Prop :=
  U ∪ V = Set.univ ∧
    (∀ u ∈ U, ∀ v ∈ V, u ≤ v → IsConnected (↥((U ∩ V) ∩ Set.Icc u v))) ∧
    (∀ v ∈ V, ∀ u ∈ U, v ≤ u → IsConnected (↥((U ∩ V) ∩ Set.Icc v u)))

private theorem glueMem {U V : Set P} (h : U ∪ V = Set.univ) (x : P) : x ∈ U ∨ x ∈ V :=
  show x ∈ U ∪ V by rw [h]; trivial

private theorem glueFactor {U V : Set P} (h : GlueCover U V) {x y : P} (hxy : x ≤ y) :
    (x ∈ U ∧ y ∈ U) ∨ (x ∈ V ∧ y ∈ V) ∨
      ∃ c ∈ U ∩ V, x ≤ c ∧ c ≤ y ∧ ((x ∈ U ∧ y ∈ V) ∨ (x ∈ V ∧ y ∈ U)) := by
  rcases glueMem h.1 x with hx | hx <;> rcases glueMem h.1 y with hy | hy
  · exact Or.inl ⟨hx, hy⟩
  · letI := h.2.1 x hx y hy hxy
    let c := Classical.arbitrary (↥((U ∩ V) ∩ Set.Icc x y))
    exact Or.inr (Or.inr ⟨c.val, c.property.1, c.property.2.1, c.property.2.2, Or.inl ⟨hx, hy⟩⟩)
  · letI := h.2.2 x hx y hy hxy
    let c := Classical.arbitrary (↥((U ∩ V) ∩ Set.Icc x y))
    exact Or.inr (Or.inr ⟨c.val, c.property.1, c.property.2.1, c.property.2.2, Or.inr ⟨hx, hy⟩⟩)
  · exact Or.inr (Or.inl ⟨hx, hy⟩)

/-- Lemma 3.3, pp. 9–10. An overlap with connected intermediate subposets gives strict gluing. -/
theorem lemma3_3 {C : Type u} [Category.{v} C] {U V : Set P} (h : GlueCover U V)
    (M : U ⥤ C) (N : V ⥤ C) (e : onLeftOverlap (V := V) M = onRightOverlap (U := U) N) :
    ∃! L : P ⥤ C, onSet L U = M ∧ onSet L V = N := by
  let side (i : Bool) : Set P := if i then V else U
  let loc (i : Bool) : side i ⥤ C := match i with | false => M | true => N
  let obj (x : P) : C :=
    if hx : x ∈ U then M.obj ⟨x, hx⟩ else N.obj ⟨x, (glueMem h.1 x).resolve_left hx⟩
  have obj_eq (i : Bool) {x : P} (hx : x ∈ side i) : obj x = (loc i).obj ⟨x, hx⟩ := by
    cases i
    · exact dite_eq_left hx
    · by_cases hu : x ∈ U
      · exact (show obj x = M.obj ⟨x, hu⟩ from dite_eq_left hu).trans (Functor.congr_obj e ⟨x, hu, hx⟩)
      · exact dite_eq_right hu
  let m (i : Bool) {x y : P} (hx : x ∈ side i) (hy : y ∈ side i) (hxy : x ≤ y) : obj x ⟶ obj y :=
    eqToHom (obj_eq i hx) ≫ (loc i).map (homOfLE hxy) ≫ eqToHom (obj_eq i hy).symm
  have mid (i : Bool) {x : P} (hx : x ∈ side i) : m i hx hx le_rfl = 𝟙 (obj x) := by
    simp [m]
  have mcomp (i : Bool) {x y z : P} (hx : x ∈ side i) (hy : y ∈ side i) (hz : z ∈ side i)
      (hxy : x ≤ y) (hyz : y ≤ z) : m i hx hy hxy ≫ m i hy hz hyz = m i hx hz (hxy.trans hyz) := by
    simp [m, Category.assoc, ← Functor.map_comp_assoc]
  have magree (i j : Bool) {x y : P} (hxi : x ∈ side i) (hyi : y ∈ side i)
      (hxj : x ∈ side j) (hyj : y ∈ side j) (hxy : x ≤ y) : m i hxi hyi hxy = m j hxj hyj hxy := by
    have aux {x y : P} (hx : x ∈ U) (hy : y ∈ U) (hx' : x ∈ V) (hy' : y ∈ V) (hxy : x ≤ y) :
        m false hx hy hxy = m true hx' hy' hxy := by
      let f := M.map (homOfLE hxy : (⟨x, hx⟩ : U) ⟶ ⟨y, hy⟩)
      let g := N.map (homOfLE hxy : (⟨x, hx'⟩ : V) ⟶ ⟨y, hy'⟩)
      have he : HEq f g := CategoryTheory.Functor.hcongr_hom e
        (homOfLE hxy : (⟨x, hx, hx'⟩ : (U ∩ V : Set P)) ⟶ ⟨y, hy, hy'⟩)
      have hf : HEq (m false hx hy hxy) f :=
        (conj_eqToHom_iff_heq _ _ (obj_eq false hx) (obj_eq false hy)).mp rfl
      have hg : HEq (m true hx' hy' hxy) g :=
        (conj_eqToHom_iff_heq _ _ (obj_eq true hx') (obj_eq true hy')).mp rfl
      exact eq_of_heq (hf.trans (he.trans hg.symm))
    cases i <;> cases j
    · rfl
    · exact aux hxi hyi hxj hyj hxy
    · exact (aux hxj hyj hxi hyi hxy).symm
    · rfl
  have both {x : P} (hx : x ∈ U ∩ V) (i : Bool) : x ∈ side i := by
    cases i
    · exact hx.1
    · exact hx.2
  have overlap {x : P} (i : Bool) (hi : x ∈ side i) (hj : x ∈ side (!i)) : x ∈ U ∩ V := by
    cases i
    · exact ⟨hi, hj⟩
    · exact ⟨hj, hi⟩
  have sides (i j : Bool) : j = i ∨ j = !i := by cases i <;> cases j <;> decide
  let good {x y : P} (f : obj x ⟶ obj y) : Prop :=
    (∃ (i : Bool) (hx : x ∈ side i) (hy : y ∈ side i) (hxy : x ≤ y), f = m i hx hy hxy) ∨
    (∃ (i : Bool) (c : P) (hc : c ∈ U ∩ V) (hx : x ∈ side i) (hy : y ∈ side (!i))
      (hxc : x ≤ c) (hcy : c ≤ y), f = m i hx (both hc i) hxc ≫ m (!i) (both hc (!i)) hy hcy)
  have good_direct (i : Bool) {x y : P} (hx : x ∈ side i) (hy : y ∈ side i) (hxy : x ≤ y) :
      good (m i hx hy hxy) := Or.inl ⟨i, hx, hy, hxy, rfl⟩
  have good_via (i : Bool) {x c y : P} (hc : c ∈ U ∩ V) (hx : x ∈ side i) (hy : y ∈ side (!i))
      (hxc : x ≤ c) (hcy : c ≤ y) : good (m i hx (both hc i) hxc ≫ m (!i) (both hc (!i)) hy hcy) :=
    Or.inr ⟨i, c, hc, hx, hy, hxc, hcy, rfl⟩
  have via_direct (i j : Bool) {x c y : P} (hc : c ∈ U ∩ V) (hx : x ∈ side i) (hy : y ∈ side (!i))
      (hxc : x ≤ c) (hcy : c ≤ y) (hx' : x ∈ side j) (hy' : y ∈ side j) :
      m i hx (both hc i) hxc ≫ m (!i) (both hc (!i)) hy hcy = m j hx' hy' (hxc.trans hcy) := by
    rcases sides i j with hij | hij
    · subst j
      rw [magree (!i) i (both hc (!i)) hy (both hc i) hy' hcy, mcomp]
    · subst j
      rw [magree i (!i) hx (both hc i) hx' (both hc (!i)) hxc, mcomp]
  have same_via (i : Bool) {x y c d : P} (hc : c ∈ U ∩ V) (hd : d ∈ U ∩ V)
      (hx : x ∈ side i) (hy : y ∈ side (!i)) (hxc : x ≤ c) (hcy : c ≤ y) (hxd : x ≤ d) (hdy : d ≤ y) :
      m i hx (both hc i) hxc ≫ m (!i) (both hc (!i)) hy hcy =
        m i hx (both hd i) hxd ≫ m (!i) (both hd (!i)) hy hdy := by
    haveI : IsConnected (↥((U ∩ V) ∩ Set.Icc x y)) := by
      cases i
      · exact h.2.1 x hx y hy (hxc.trans hcy)
      · exact h.2.2 x hx y hy (hxc.trans hcy)
    let F (z : (↥((U ∩ V) ∩ Set.Icc x y))) :=
      m i hx (both z.property.1 i) z.property.2.1 ≫ m (!i) (both z.property.1 (!i)) hy z.property.2.2
    refine constant_of_preserves_morphisms F (fun a b f => ?_) ⟨c, hc, hxc, hcy⟩ ⟨d, hd, hxd, hdy⟩
    have hab : a.val ≤ b.val := f.le
    dsimp only [F]
    rw [← mcomp (!i) (both a.property.1 (!i)) (both b.property.1 (!i)) hy hab b.property.2.2,
      ← Category.assoc, magree (!i) i (both a.property.1 (!i)) (both b.property.1 (!i))
        (both a.property.1 i) (both b.property.1 i) hab, mcomp]
  have good_unique {x y : P} (f g : obj x ⟶ obj y) (hf : good f) (hg : good g) : f = g := by
    rcases hf with ⟨i, hx, hy, hxy, rfl⟩ | ⟨i, c, hc, hx, hy, hxc, hcy, rfl⟩ <;>
      rcases hg with ⟨j, hx', hy', hxy', rfl⟩ | ⟨j, d, hd, hx', hy', hxd, hdy, rfl⟩
    · exact magree i j hx hy hx' hy' hxy
    · exact (via_direct j i hd hx' hy' hxd hdy hx hy).symm
    · exact via_direct i j hc hx hy hxc hcy hx' hy'
    · rcases sides i j with hij | hij
      · subst j
        exact same_via i hc hd hx hy hxc hcy hxd hdy
      · subst j
        have hy'' : y ∈ side i := by simpa only [Bool.not_not] using hy'
        exact (via_direct i i hc hx hy hxc hcy hx hy'').trans
          (via_direct (!i) i hd hx' hy' hxd hdy hx hy'').symm
  have good_append {x y z : P} (f : obj x ⟶ obj y) (hf : good f) (i : Bool)
      (hy : y ∈ side i) (hz : z ∈ side i) (hyz : y ≤ z) : good (f ≫ m i hy hz hyz) := by
    rcases hf with ⟨j, hx, hy', hxy, rfl⟩ | ⟨j, c, hc, hx, hy', hxc, hcy, rfl⟩
    · rcases sides j i with hij | hij
      · subst i
        rw [mcomp]
        exact good_direct j hx hz (hxy.trans hyz)
      · subst i
        exact good_via j (overlap j hy' hy) hx hz hxy hyz
    · rcases sides (!j) i with hij | hij
      · subst i
        rw [Category.assoc, mcomp]
        exact good_via j hc hx hz hxc (hcy.trans hyz)
      · have hij' : i = j := hij.trans (Bool.not_not j)
        clear hij
        subst i
        rw [magree (!j) j (both hc (!j)) hy' (both hc j) hy hcy, mcomp, mcomp]
        exact good_direct j hx hz ((hxc.trans hcy).trans hyz)
  have good_comp {x y z : P} (f : obj x ⟶ obj y) (g : obj y ⟶ obj z) (hf : good f) (hg : good g) :
      good (f ≫ g) := by
    rcases hg with ⟨i, hy, hz, hyz, rfl⟩ | ⟨i, c, hc, hy, hz, hyc, hcz, rfl⟩
    · exact good_append f hf i hy hz hyz
    · rw [← Category.assoc]
      exact good_append _ (good_append f hf i hy (both hc i) hyc) (!i) (both hc (!i)) hz hcz
  have have_good {x y : P} (hxy : x ≤ y) : ∃ f : obj x ⟶ obj y, good f := by
    rcases glueFactor h hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨c, hc, hxc, hcy, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩
    · exact ⟨_, good_direct false hx hy hxy⟩
    · exact ⟨_, good_direct true hx hy hxy⟩
    · exact ⟨_, good_via false hc hx hy hxc hcy⟩
    · exact ⟨_, good_via true hc hx hy hxc hcy⟩
  let L : P ⥤ C := {
    obj := obj
    map := fun f => (have_good f.le).choose
    map_id := fun x => by
      change (have_good le_rfl).choose = 𝟙 (obj x)
      apply good_unique _ _ (have_good le_rfl).choose_spec
      rcases glueMem h.1 x with hx | hx
      · rw [← mid false hx]
        exact good_direct false hx hx le_rfl
      · rw [← mid true hx]
        exact good_direct true hx hx le_rfl
    map_comp := fun f g => good_unique _ _ (have_good (f ≫ g).le).choose_spec
      (good_comp _ _ (have_good f.le).choose_spec (have_good g.le).choose_spec) }
  have restrict (i : Bool) : onSet L (side i) = loc i := by
    refine CategoryTheory.Functor.ext (fun x => obj_eq i x.property) (fun x y f => ?_)
    exact good_unique _ _ (have_good f.le).choose_spec (good_direct i x.property y.property f.le)
  refine ⟨L, ⟨restrict false, restrict true⟩, fun A hA => ?_⟩
  have hU : onSet A U = onSet L U := hA.1.trans (restrict false).symm
  have hV : onSet A V = onSet L V := hA.2.trans (restrict true).symm
  have ho (x : P) : A.obj x = L.obj x := by
    rcases glueMem h.1 x with hx | hx
    · exact Functor.congr_obj hU ⟨x, hx⟩
    · exact Functor.congr_obj hV ⟨x, hx⟩
  have hm (i : Bool) {x y : P} (hx : x ∈ side i) (hy : y ∈ side i) (hxy : x ≤ y) :
      A.map (homOfLE hxy) = eqToHom (ho x) ≫ L.map (homOfLE hxy) ≫ eqToHom (ho y).symm := by
    cases i
    · exact Functor.congr_hom hU (homOfLE hxy : (⟨x, hx⟩ : U) ⟶ ⟨y, hy⟩)
    · exact Functor.congr_hom hV (homOfLE hxy : (⟨x, hx⟩ : V) ⟶ ⟨y, hy⟩)
  refine CategoryTheory.Functor.ext ho (fun x y f => ?_)
  rcases glueFactor h f.le with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨c, hc, hxc, hcy, hside⟩
  · exact hm false hx hy f.le
  · exact hm true hx hy f.le
  · have hf : f = homOfLE hxc ≫ homOfLE hcy := Subsingleton.elim _ _
    rw [hf, A.map_comp, L.map_comp]
    rcases hside with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [hm false hx hc.1 hxc, hm true hc.2 hy hcy]
      simp [Category.assoc]
    · rw [hm true hx hc.2 hxc, hm false hc.1 hy hcy]
      simp [Category.assoc]

/-- Lemma 3.3, pp. 9–10. Natural transformations also glue when their restrictions agree. -/
theorem glue_hom {C : Type u} [Category.{v} C] {U V : Set P} (h : GlueCover U V)
    {A B : P ⥤ C} (f : onSet A U ⟶ onSet B U) (g : onSet A V ⟶ onSet B V)
    (e : ∀ x : (U ∩ V : Set P), f.app ⟨x.val, x.property.1⟩ = g.app ⟨x.val, x.property.2⟩) :
    ∃! t : A ⟶ B, (∀ x : U, t.app x.val = f.app x) ∧ (∀ x : V, t.app x.val = g.app x) := by
  let app (x : P) : A.obj x ⟶ B.obj x :=
    if hx : x ∈ U then f.app ⟨x, hx⟩ else g.app ⟨x, (glueMem h.1 x).resolve_left hx⟩
  have hU (x : U) : app x.val = f.app x := dite_eq_left x.property
  have hV (x : V) : app x.val = g.app x := by
    by_cases hx : x.val ∈ U
    · exact Eq.trans (show app x.val = f.app ⟨x.val, hx⟩ from dite_eq_left hx) (e ⟨x.val, hx, x.property⟩)
    · exact dite_eq_right hx
  have sameU {x y : P} (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≤ y) :
      A.map (homOfLE hxy) ≫ app y = app x ≫ B.map (homOfLE hxy) := by
    rw [hU ⟨x, hx⟩, hU ⟨y, hy⟩]
    exact f.naturality (homOfLE hxy : (⟨x, hx⟩ : U) ⟶ ⟨y, hy⟩)
  have sameV {x y : P} (hx : x ∈ V) (hy : y ∈ V) (hxy : x ≤ y) :
      A.map (homOfLE hxy) ≫ app y = app x ≫ B.map (homOfLE hxy) := by
    rw [hV ⟨x, hx⟩, hV ⟨y, hy⟩]
    exact g.naturality (homOfLE hxy : (⟨x, hx⟩ : V) ⟶ ⟨y, hy⟩)
  let t : A ⟶ B := {
    app := app
    naturality := fun {x y} m => by
      rcases glueFactor h m.le with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨c, hc, hxc, hcy, hside⟩
      · exact sameU hx hy m.le
      · exact sameV hx hy m.le
      · have hm : m = homOfLE hxc ≫ homOfLE hcy := Subsingleton.elim _ _
        rw [hm, A.map_comp, B.map_comp, Category.assoc]
        rcases hside with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · rw [sameV hc.2 hy hcy, ← Category.assoc, sameU hx hc.1 hxc, Category.assoc]
        · rw [sameU hc.1 hy hcy, ← Category.assoc, sameV hx hc.2 hxc, Category.assoc] }
  refine ⟨t, ⟨hU, hV⟩, fun t' ht' => ?_⟩
  apply NatTrans.ext
  funext x
  rcases glueMem h.1 x with hx | hx
  · exact (ht'.1 ⟨x, hx⟩).trans (hU ⟨x, hx⟩).symm
  · exact (ht'.2 ⟨x, hx⟩).trans (hV ⟨x, hx⟩).symm

end Functors

variable {P : Type} [PartialOrder P] {n : ℕ} {k : Type} [Field k]

private theorem glue_isZero_restrict {X : PMod P k} (S : Set P) (hX : IsZero X) : IsZero (onSet X S) :=
  (Functor.isZero_iff (onSet X S)).mpr fun x => (Functor.isZero_iff X).mp hX x.val

private theorem glue_isZero_cover {U V : Set P} (h : U ∪ V = Set.univ) {X : PMod P k}
    (hU : IsZero (onSet X U)) (hV : IsZero (onSet X V)) : IsZero X := by
  apply (Functor.isZero_iff X).mpr
  intro x
  rcases glueMem h x with hx | hx
  · exact (Functor.isZero_iff _).mp hU ⟨x, hx⟩
  · exact (Functor.isZero_iff _).mp hV ⟨x, hx⟩

private theorem glue_pfd_of_retract {X Y : PMod P k} (hY : PFD Y) (f : X ⟶ Y) (g : Y ⟶ X)
    (h : f ≫ g = 𝟙 X) : PFD X := by
  intro x
  haveI := hY x
  have hx : f.app x ≫ g.app x = 𝟙 (X.obj x) := NatTrans.congr_app h x
  apply Module.Finite.of_injective (f.app x).hom
  intro a b hab
  have he (c : X.obj x) : (g.app x) ((f.app x) c) = c := by
    change (f.app x ≫ g.app x) c = c
    rw [hx]
    rfl
  change (f.app x) a = (f.app x) b at hab
  rw [← he a, ← he b, hab]

private theorem glue_biprod_restrict (S : Set P) (X Y : PMod P k) :
    Nonempty (onSet (X ⊞ Y) S ≅ onSet X S ⊞ onSet Y S) := by
  let R := (Functor.whiskeringLeft S P (ModuleCat.{0} k)).obj (intoPoset S)
  letI : PreservesBinaryBiproduct X Y R := preservesBinaryBiproduct_of_preservesBinaryProduct R
  exact ⟨R.mapBiprod X Y⟩

private theorem glue_sum_iso {C : Type*} [Category C] {I J : Type} (F : I → C) (G : J → C)
    [HasCoproducts C] : Nonempty ((∐ F) ⨿ (∐ G) ≅ ∐ Sum.elim F G) := by
  let H (i : I ⊕ J) : C := match i with | .inl a => F a | .inr b => G b
  let l (i : I) : F i ⟶ ∐ H := Sigma.ι H (.inl i)
  let r (j : J) : G j ⟶ ∐ H := Sigma.ι H (.inr j)
  let w (i : I ⊕ J) : H i ⟶ (∐ F) ⨿ (∐ G) :=
    match i with | .inl a => Sigma.ι F a ≫ coprod.inl | .inr b => Sigma.ι G b ≫ coprod.inr
  have h : H = Sum.elim F G := funext (fun i => by cases i <;> rfl)
  have he : (∐ H) = ∐ Sum.elim F G := congrArg (fun W : I ⊕ J → C => ∐ W) h
  refine ⟨(?_ : (∐ F) ⨿ (∐ G) ≅ ∐ H) ≪≫ eqToIso he⟩
  refine {
    hom := coprod.desc (Sigma.desc l) (Sigma.desc r)
    inv := Sigma.desc w
    hom_inv_id := ?_
    inv_hom_id := ?_ }
  · apply coprod.hom_ext <;> apply Sigma.hom_ext <;> intro i
    · simp only [Category.assoc, Category.comp_id, coprod.inl_desc_assoc, Sigma.ι_comp_desc_assoc]
      exact Sigma.ι_comp_desc w (Sum.inl i)
    · simp only [Category.assoc, Category.comp_id, coprod.inr_desc_assoc, Sigma.ι_comp_desc_assoc]
      exact Sigma.ι_comp_desc w (Sum.inr i)
  · apply Sigma.hom_ext
    rintro (i | j) <;> simp only [Category.comp_id, Sigma.ι_comp_desc_assoc]
    · change (Sigma.ι F i ≫ coprod.inl) ≫ coprod.desc (Sigma.desc l) (Sigma.desc r) = l i
      rw [Category.assoc, coprod.inl_desc, Sigma.ι_comp_desc]
    · change (Sigma.ι G j ≫ coprod.inr) ≫ coprod.desc (Sigma.desc l) (Sigma.desc r) = r j
      rw [Category.assoc, coprod.inr_desc, Sigma.ι_comp_desc]

private theorem glue_isZero_of_sum_components {Q : Type} [PartialOrder Q]
    {X : PMod Q k} (B : IndecomposableDecomposition X) (S : Set Q)
    (hB : ∀ i, IsZero (onSet (B.summand i) S)) : IsZero (onSet X S) := by
  obtain ⟨b⟩ := B.decomposition
  let R := (Functor.whiskeringLeft S Q (ModuleCat.{0} k)).obj (intoPoset S)
  let e : onSet X S ≅ ∐ (fun i => onSet (B.summand i) S) := R.mapIso b ≪≫ PreservesCoproduct.iso R _
  apply IsZero.of_iso _ e
  rw [IsZero.iff_id_eq_zero]
  apply Sigma.hom_ext
  intro i
  exact (hB i).eq_of_src _ _

private theorem glue_summand_zero_of_restrict_zero {Q : Type} [PartialOrder Q]
    {X : PMod Q k} (B : IndecomposableDecomposition X) (S : Set Q) (hX : IsZero (onSet X S))
    (i : B.Index) : IsZero (onSet (B.summand i) S) := by
  obtain ⟨b⟩ := B.decomposition
  let R := (Functor.whiskeringLeft S Q (ModuleCat.{0} k)).obj (intoPoset S)
  let π : (∐ B.summand) ⟶ B.summand i := Sigma.desc fun j => if h : j = i then eqToHom (congrArg B.summand h) else 0
  have hπ : Sigma.ι B.summand i ≫ π = 𝟙 (B.summand i) := by simp [π]
  have he : (Sigma.ι B.summand i ≫ b.inv) ≫ (b.hom ≫ π) = 𝟙 (B.summand i) := by
    simpa using hπ
  have he' := congrArg (fun f => R.map f) he
  have hzero : IsZero (R.obj X) := hX
  rw [R.map_comp, R.map_id, hzero.eq_of_tgt (R.map (Sigma.ι B.summand i ≫ b.inv)) 0, zero_comp] at he'
  exact (IsZero.iff_id_eq_zero _).mpr he'.symm

/-- Lemma 3.4, p. 10. Every summand on one side must meet the indecomposable side. -/
theorem lemma3_4 {U V : Set P} (h : U ∪ V = Set.univ) (hne : (U ∩ V).Nonempty)
    (L : PMod P k) (hL : PFD L) (hV : Indecomposable (onSet L V))
    (A : IndecomposableDecomposition (onSet L U))
    (hA : ∀ i, ¬ IsZero (onLeftOverlap (V := V) (A.summand i))) :
    Indecomposable L := by
  refine ⟨fun hz => hV.1 (glue_isZero_restrict V hz), ?_⟩
  haveI : Nonempty (U ∩ V : Set P) := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  have aux (X Y : PMod P k) (e : L ≅ X ⊞ Y) (hz : IsZero (onSet Y V)) : IsZero Y := by
    have hX : PFD X := glue_pfd_of_retract hL (biprod.inl ≫ e.inv) (e.hom ≫ biprod.fst) (by simp)
    have hY : PFD Y := glue_pfd_of_retract hL (biprod.inr ≫ e.inv) (e.hom ≫ biprod.snd) (by simp)
    obtain ⟨BX⟩ := theorem2_1_exists (onSet X U) (fun x => hX x.val)
    obtain ⟨BY⟩ := theorem2_1_exists (onSet Y U) (fun x => hY x.val)
    let R := (Functor.whiskeringLeft U P (ModuleCat.{0} k)).obj (intoPoset U)
    obtain ⟨bX⟩ := BX.decomposition
    obtain ⟨bY⟩ := BY.decomposition
    let B : IndecomposableDecomposition (onSet L U) := {
      Index := BX.Index ⊕ BY.Index
      summand := Sum.elim BX.summand BY.summand
      indecomposable := fun i => Sum.recOn i BX.indecomposable BY.indecomposable
      decomposition := ⟨R.mapIso e ≪≫ (glue_biprod_restrict U X Y).some ≪≫
        biprod.mapIso bX bY ≪≫ biprod.isoCoprod _ _ ≪≫ (glue_sum_iso BX.summand BY.summand).some⟩ }
    obtain ⟨p, hp⟩ := theorem2_1_unique (onSet L U) (fun x => hL x.val) A B
    apply glue_isZero_cover h _ hz
    let W : Set U := {x | x.val ∈ V}
    have hW : IsZero (onSet (onSet Y U) W) :=
      (Functor.isZero_iff _).mpr fun x => (Functor.isZero_iff _).mp hz ⟨x.val.val, x.property⟩
    have hEmpty (i : BY.Index) : False := by
      let j := p.symm (Sum.inr i)
      obtain ⟨eq⟩ := hp j
      have hej : p j = Sum.inr i := p.apply_symm_apply _
      have eq' : A.summand j ≅ BY.summand i := eq ≪≫ eqToIso (congrArg B.summand hej)
      have hz' := glue_summand_zero_of_restrict_zero BY W hW i
      apply hA j
      refine (Functor.isZero_iff _).mpr fun x => IsZero.of_iso ?_ (eq'.app ⟨x.val, x.property.1⟩)
      exact (Functor.isZero_iff _).mp hz' ⟨⟨x.val, x.property.1⟩, x.property.2⟩
    exact glue_isZero_of_sum_components BY Set.univ (fun i => (hEmpty i).elim) |> fun hh =>
      (Functor.isZero_iff _).mpr fun x => (Functor.isZero_iff _).mp hh ⟨x, Set.mem_univ _⟩
  intro X Y e
  let R := (Functor.whiskeringLeft V P (ModuleCat.{0} k)).obj (intoPoset V)
  rcases hV.2 (onSet X V) (onSet Y V) (R.mapIso e ≪≫ (glue_biprod_restrict V X Y).some) with hX | hY
  · exact Or.inl (aux Y X (e ≪≫ biprod.braiding X Y) hX)
  · exact Or.inr (aux X Y e hY)

abbrev GridEndpoint := WithBot (WithTop ℤ)

def gridEndpoint (z : ℤ) : GridEndpoint := ((z : WithTop ℤ) : GridEndpoint)

/-- Definition 3.5, p. 10. A hyperrectangle can be unbounded in any coordinate. -/
structure GridRectangle (n : ℕ) where
  lower : Fin n → GridEndpoint
  upper : Fin n → GridEndpoint
  ordered : lower ≤ upper

def GridRectangle.carrier (S : GridRectangle n) : Set (GridLattice n) :=
  {x | ∀ i, S.lower i ≤ gridEndpoint (x i) ∧ gridEndpoint (x i) ≤ S.upper i}

def GridRectangle.up (S : GridRectangle n) : Set (GridLattice n) :=
  {x | ∀ i, S.lower i ≤ gridEndpoint (x i) ∧ gridEndpoint (x i - 1) ≤ S.upper i}

def GridRectangle.down (S : GridRectangle n) : Set (GridLattice n) :=
  {x | ∀ i, S.lower i ≤ gridEndpoint (x i + 1) ∧ gridEndpoint (x i) ≤ S.upper i}

def GridRectangle.expanded (S : GridRectangle n) : Set (GridLattice n) := S.up ∪ S.down

def GridRectangle.boundary (S : GridRectangle n) : Set (GridLattice n) := S.expanded \ S.carrier

private theorem gridEndpoint_le {a b : ℤ} : gridEndpoint a ≤ gridEndpoint b ↔ a ≤ b := by
  exact Iff.trans WithBot.coe_le_coe WithTop.coe_le_coe

private theorem gridEndpoint_mono : Monotone gridEndpoint := fun _ _ h => gridEndpoint_le.mpr h

private theorem rect_subset_up (S : GridRectangle n) : S.carrier ⊆ S.up :=
  fun _ h i => ⟨(h i).1, (gridEndpoint_mono (by omega)).trans (h i).2⟩

private theorem rect_subset_down (S : GridRectangle n) : S.carrier ⊆ S.down :=
  fun _ h i => ⟨(h i).1.trans (gridEndpoint_mono (by omega)), (h i).2⟩

private theorem rect_subset_expanded (S : GridRectangle n) : S.carrier ⊆ S.expanded :=
  fun _ h => Or.inl (rect_subset_up S h)

private theorem rect_upperClamp {x y : ℤ} {b : GridEndpoint} (hxy : x ≤ y) (hb : gridEndpoint x ≤ b) :
    ∃ c : ℤ, x ≤ c ∧ c ≤ y ∧ gridEndpoint (c - 1) ≤ b ∧
      (∀ z : ℤ, z ≤ y → gridEndpoint (z - 1) ≤ b → z ≤ c) ∧
      (¬ gridEndpoint y ≤ b → ¬ gridEndpoint c ≤ b) := by
  cases b with
  | none =>
    exfalso
    exact WithBot.coe_ne_bot (WithBot.le_bot_iff.mp (show gridEndpoint x ≤ ⊥ from hb))
  | some b =>
    cases b with
    | top => exact ⟨y, hxy, le_rfl, WithBot.coe_le_coe.mpr le_top, fun _ hz _ => hz, fun hn => (hn (WithBot.coe_le_coe.mpr le_top)).elim⟩
    | coe b =>
      change gridEndpoint x ≤ gridEndpoint b at hb
      have hb' := gridEndpoint_le.mp hb
      refine ⟨min y (b + 1), le_min hxy (by omega), min_le_left _ _, gridEndpoint_le.mpr (by omega),
        fun z hzy hzb => le_min hzy (by have := gridEndpoint_le.mp hzb; omega), ?_⟩
      change (¬ gridEndpoint y ≤ gridEndpoint b) → (¬ gridEndpoint (min y (b + 1)) ≤ gridEndpoint b)
      simpa only [gridEndpoint_le] using (show ¬y ≤ b → ¬ min y (b + 1) ≤ b by omega)

private theorem rect_lowerClamp {x y : ℤ} {a : GridEndpoint} (hxy : x ≤ y) (ha : a ≤ gridEndpoint y) :
    ∃ c : ℤ, x ≤ c ∧ c ≤ y ∧ a ≤ gridEndpoint (c + 1) ∧
      (∀ z : ℤ, x ≤ z → a ≤ gridEndpoint (z + 1) → c ≤ z) ∧
      (¬ a ≤ gridEndpoint x → ¬ a ≤ gridEndpoint c) := by
  cases a with
  | none => exact ⟨x, le_rfl, hxy, bot_le, fun _ hz _ => hz, by simp⟩
  | some a =>
    cases a with
    | top =>
      exfalso
      exact WithTop.coe_ne_top (top_le_iff.mp (WithBot.coe_le_coe.mp ha))
    | coe a =>
      change gridEndpoint a ≤ gridEndpoint y at ha
      have ha' := gridEndpoint_le.mp ha
      refine ⟨max x (a - 1), le_max_left _ _, max_le hxy (by omega), gridEndpoint_le.mpr (by omega),
        fun z hxz haz => max_le hxz (by have := gridEndpoint_le.mp haz; omega), ?_⟩
      change (¬ gridEndpoint a ≤ gridEndpoint x) → (¬ gridEndpoint a ≤ gridEndpoint (max x (a - 1)))
      simpa only [gridEndpoint_le] using (show ¬ a ≤ x → ¬ a ≤ max x (a - 1) by omega)

private theorem rect_upperCross (S : GridRectangle n) {x y : GridLattice n}
    (hx : x ∈ S.carrier) (hy : y ∉ S.carrier) (hxy : x ≤ y) :
    ∃ c : (↥((S.expanded ∩ S.carrierᶜ) ∩ Set.Icc x y)), ∀ z : (↥((S.expanded ∩ S.carrierᶜ) ∩ Set.Icc x y)), z ≤ c := by
  choose c hxc hcy hcu hcmax hcout using fun i => rect_upperClamp (hxy i) (hx i).2
  have hcin : c ∈ S.up := fun i => ⟨(hx i).1.trans (gridEndpoint_mono (hxc i)), hcu i⟩
  have hn : c ∉ S.carrier := by
    intro hc
    apply hy
    intro i
    exact ⟨(hx i).1.trans (gridEndpoint_mono (hxy i)), by
      by_contra h
      exact hcout i h (hc i).2⟩
  refine ⟨⟨c, ⟨Or.inl hcin, hn⟩, hxc, hcy⟩, fun z i => hcmax i (z.val i) (z.property.2.2 i) ?_⟩
  rcases z.property.1.1 with hz | hz
  · exact (hz i).2
  · exact (gridEndpoint_mono (by omega)).trans (hz i).2

private theorem rect_lowerCross (S : GridRectangle n) {x y : GridLattice n}
    (hx : x ∉ S.carrier) (hy : y ∈ S.carrier) (hxy : x ≤ y) :
    ∃ c : (↥((S.expanded ∩ S.carrierᶜ) ∩ Set.Icc x y)), ∀ z : (↥((S.expanded ∩ S.carrierᶜ) ∩ Set.Icc x y)), c ≤ z := by
  choose c hxc hcy hcl hcmin hcout using fun i => rect_lowerClamp (hxy i) (hy i).1
  have hcin : c ∈ S.down := fun i => ⟨hcl i, (gridEndpoint_mono (hcy i)).trans (hy i).2⟩
  have hn : c ∉ S.carrier := by
    intro hc
    apply hx
    intro i
    exact ⟨by by_contra h; exact hcout i h (hc i).1,
      (gridEndpoint_mono (hxy i)).trans (hy i).2⟩
  refine ⟨⟨c, ⟨Or.inr hcin, hn⟩, hxc, hcy⟩, fun z i => hcmin i (z.val i) (z.property.2.1 i) ?_⟩
  rcases z.property.1.1 with hz | hz
  · exact (hz i).1.trans (gridEndpoint_mono (by omega))
  · exact (hz i).1

private theorem rect_connected_of_extremal {Q : Type} [PartialOrder Q] (c : Q)
    (h : (∀ z, z ≤ c) ∨ (∀ z, c ≤ z)) : IsConnected Q := by
  letI : Nonempty Q := ⟨c⟩
  refine IsConnected.of_constant_of_preserves_morphisms (fun F hf x y => ?_)
  rcases h with h | h
  · exact (hf (homOfLE (h x))).trans (hf (homOfLE (h y))).symm
  · exact (hf (homOfLE (h x))).symm.trans (hf (homOfLE (h y)))

/-- Corollary 3.6, p. 11. The expanded rectangle and exterior satisfy the gluing hypotheses. -/
theorem corollary3_6 (S : GridRectangle n) : GlueCover S.expanded S.carrierᶜ := by
  refine ⟨Set.eq_univ_of_forall fun x => ?_, ?_, ?_⟩
  · by_cases hx : x ∈ S.carrier
    · exact Or.inl (rect_subset_expanded S hx)
    · exact Or.inr hx
  · intro x hx y hy hxy
    by_cases hx' : x ∈ S.carrier
    · obtain ⟨c, hc⟩ := rect_upperCross S hx' hy hxy
      exact rect_connected_of_extremal c (Or.inl hc)
    · exact rect_connected_of_extremal ⟨x, ⟨hx, hx'⟩, le_rfl, hxy⟩ (Or.inr fun z => z.property.2.1)
  · intro x hx y hy hxy
    by_cases hy' : y ∈ S.carrier
    · obtain ⟨c, hc⟩ := rect_lowerCross S hx hy' hxy
      exact rect_connected_of_extremal c (Or.inr hc)
    · exact rect_connected_of_extremal ⟨y, ⟨hy, hy'⟩, hxy, le_rfl⟩ (Or.inl fun z => z.property.2.2)

/-- Corollary 3.7(1), pp. 11–12. A replacement on an expanded rectangle glues to the exterior.
**Gap (error).** The printed uniqueness conclusion only fixes the interior and exterior.

**Change.** Requires the glued functor to agree with the replacement on the expanded rectangle. -/
theorem corollary3_7_glue (S : GridRectangle n) {U : Set (GridLattice n)} (hU : S.expanded ⊆ U)
    (M : PMod (GridLattice n) k) (N : PMod ↥U k)
    (e : inclusion (show U \ S.carrier ⊆ U from Set.diff_subset) ⋙ N = onSet M (U \ S.carrier)) :
    ∃! L : PMod (GridLattice n) k,
      onSet L S.expanded = inclusion hU ⋙ N ∧ onSet L S.carrierᶜ = onSet M S.carrierᶜ := by
  apply lemma3_3 (corollary3_6 S)
  let I : (S.expanded ∩ S.carrierᶜ : Set (GridLattice n)) ⥤ (U \ S.carrier : Set (GridLattice n)) :=
    inclusion (fun _ hx => ⟨hU hx.1, hx.2⟩)
  exact congrArg (fun F => I ⋙ F) e

private theorem glue_free_step_surj {P : Type} [PartialOrder P] {k : Type} [Field k]
    {I : Type} (a : I → P) {x y : P} (h : x ≤ y) (ha : ∀ i, a i ≤ y → a i ≤ x) :
    Function.Surjective ((free k I a).map (homOfLE h)).hom := by
  intro z
  refine ⟨⟨z.val, fun i hi => ha i (z.property hi)⟩, ?_⟩
  exact Subtype.ext rfl

private theorem glue_linear_naturality {P : Type} [PartialOrder P] {k : Type} [Field k]
    {X Y : PMod P k} (f : X ⟶ Y) {x y : P} (h : x ≤ y) (v : X.obj x) :
    (f.app y).hom ((X.map (homOfLE h)).hom v) = (Y.map (homOfLE h)).hom ((f.app x).hom v) :=
  congrArg (fun q : X.obj x ⟶ Y.obj y => q.hom v) (f.naturality (homOfLE h))

private theorem glue_fp_of_floor {P : Type} [PartialOrder P] {k : Type} [Field k]
    {X : PMod P k} (hX : PFD X) (B : Finset P)
    (hfloor : ∀ x, (∀ a ∈ B, ¬ a ≤ x) ∧ IsZero (X.obj x) ∨
      ∃ b ∈ B, ∃ hb : b ≤ x, (∀ a ∈ B, a ≤ x → a ≤ b) ∧ IsIso (X.map (homOfLE hb))) :
    finitelyPresentedOver X := by
  letI (b : P) := hX b
  let I := (b : ↥B) × Fin (Module.finrank k (X.obj b.val))
  let g := Fintype.card I
  let i : Fin g ≃ I := (Fintype.equivFin I).symm
  let a (j : Fin g) : P := (i j).1.val
  let x (j : Fin g) : X.obj (a j) := Module.finBasis k (X.obj (a j)) (i j).2
  let p := freeDesc X a x
  have hpa (b : ↥B) : Function.Surjective (p.app b.val).hom := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← (Module.finBasis k (X.obj b.val)).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    let l := i.symm ⟨b, j⟩
    have hl : i l = ⟨b, j⟩ := i.apply_symm_apply _
    have h : a l ≤ b.val := (congrArg (fun y : I => y.1.val) hl).le
    refine ⟨((free k (Fin g) a).map (homOfLE h)).hom (gen _ a l), ?_⟩
    rw [app_map_gen, freeDesc_gen]
    suffices hh : ∀ (t : I), t = ⟨b, j⟩ → ∀ (ht : t.1.val ≤ b.val),
        (X.map (homOfLE ht)).hom (Module.finBasis k (X.obj t.1.val) t.2) =
          Module.finBasis k (X.obj b.val) j from hh _ hl h
    intro t ht _
    subst t
    change (X.map (𝟙 b.val)).hom _ = _
    rw [CategoryTheory.Functor.map_id]
    rfl
  have hep (y : P) : Function.Surjective (p.app y).hom := by
    rcases hfloor y with ⟨_, hz⟩ | ⟨b, hb, hby, _, hi⟩
    · intro v
      have hzero := (IsZero.iff_id_eq_zero _).mp hz
      exact ⟨0, (map_zero _).trans (congrArg (fun f : X.obj y ⟶ X.obj y => f.hom v) hzero).symm⟩
    · letI := hi
      intro v
      obtain ⟨w, hw⟩ := (ModuleCat.epi_iff_surjective (X.map (homOfLE hby))).mp inferInstance v
      obtain ⟨z, hz⟩ := hpa ⟨b, hb⟩ w
      exact ⟨((free k (Fin g) a).map (homOfLE hby)).hom z,
        (glue_linear_naturality p hby z).trans ((congrArg (fun s => (X.map (homOfLE hby)).hom s) hz).trans hw)⟩
  let F := free k (Fin g) a
  let K (b : P) := LinearMap.ker (p.app b).hom
  letI (b : P) : Module.Finite k (F.obj b) :=
    inferInstanceAs (Module.Finite k (Finsupp.supported k k {l | a l ≤ b}))
  letI (b : P) : Module.Finite k (K b) := Module.Finite.of_injective (K b).subtype Subtype.val_injective
  let J := (b : ↥B) × Fin (Module.finrank k (K b.val))
  let r := Fintype.card J
  let j : Fin r ≃ J := (Fintype.equivFin J).symm
  let c (l : Fin r) : P := (j l).1.val
  let v (l : Fin r) : K (c l) := Module.finBasis k (K (c l)) (j l).2
  let q := freeDesc (free k (Fin g) a) c (fun l => (v l).val)
  have hz : q ≫ p = 0 := by
    apply free_hom_ext
    intro l
    change (p.app (c l)).hom ((q.app (c l)).hom (gen (Fin r) c l)) = 0
    rw [freeDesc_gen]
    exact (v l).property
  have hqr (b : ↥B) : K b.val ≤ LinearMap.range (q.app b.val).hom := by
    nth_rw 1 [← (K b.val).range_subtype]
    rw [← Submodule.map_top (K b.val).subtype, ← (Module.finBasis k (K b.val)).span_eq,
      Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
    let t := j.symm ⟨b, l⟩
    have ht : j t = ⟨b, l⟩ := j.apply_symm_apply _
    have h : c t ≤ b.val := (congrArg (fun y : J => y.1.val) ht).le
    refine ⟨((free k (Fin r) c).map (homOfLE h)).hom (gen _ c t), ?_⟩
    rw [app_map_gen, freeDesc_gen]
    suffices hh : ∀ (d : J), d = ⟨b, l⟩ → ∀ (hd : d.1.val ≤ b.val),
        (F.map (homOfLE hd)).hom (Module.finBasis k (K d.1.val) d.2).val =
          (Module.finBasis k (K b.val) l).val from hh _ ht h
    intro d hd _
    subst d
    change (F.map (𝟙 b.val)).hom _ = _
    rw [CategoryTheory.Functor.map_id]
    rfl
  refine ⟨g, r, a, c, q, p, hz, ?_, (NatTrans.epi_iff_epi_app p).mpr
    (fun y => (ModuleCat.epi_iff_surjective _).mpr (hep y))⟩
  let S := ShortComplex.mk q p hz
  change S.Exact
  suffices hs : ∀ y : P, LinearMap.range (q.app y).hom = K y by
    rw [S.exact_iff_isZero_homology, IsZero.iff_id_eq_zero]
    refine NatTrans.ext (funext fun y => ?_)
    let E := (evaluation P (ModuleCat.{0} k)).obj y
    have he : (S.map E).Exact := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr (hs y)
    exact (((S.map E).exact_iff_isZero_homology.mp he).of_iso (S.mapHomologyIso E).symm).eq_of_src _ _
  intro y
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    exact congrArg (fun f : free k (Fin r) c ⟶ X => (f.app y).hom z) hz
  · intro z hz'
    rcases hfloor y with ⟨hn, _⟩ | ⟨b, hb, hby, hf, hi⟩
    · have hz0 : z = 0 := by
        apply Subtype.ext
        ext l
        by_contra hl
        exact hn (a l) (i l).1.property (z.property (Finsupp.mem_support_iff.mpr hl))
      exact ⟨0, (map_zero _).trans hz0.symm⟩
    · letI := hi
      obtain ⟨w, hw⟩ := glue_free_step_surj (k := k) a hby (fun l => hf _ (i l).1.property) z
      have hwk : w ∈ K b := by
        change (p.app b).hom w = 0
        apply (ModuleCat.mono_iff_injective (X.map (homOfLE hby))).mp inferInstance
        rw [← glue_linear_naturality p hby, hw, map_zero]
        exact hz'
      obtain ⟨u, hu⟩ := hqr ⟨b, hb⟩ hwk
      exact ⟨((free k (Fin r) c).map (homOfLE hby)).hom u,
        (glue_linear_naturality q hby u).trans ((congrArg (fun s => ((free k (Fin g) a).map (homOfLE hby)).hom s) hu).trans hw)⟩

private theorem glue_cover_subtype {P : Type} [PartialOrder P] {U V T : Set P}
    (h : GlueCover U V) (hT : U ∩ V ⊆ T) :
    GlueCover {x : T | x.val ∈ U} {x : T | x.val ∈ V} := by
  constructor
  · exact Set.eq_univ_of_forall (fun x => glueMem h.1 x.val)
  have aux (x y : T) (hc : IsConnected (↥((U ∩ V) ∩ Set.Icc x.val y.val))) :
      IsConnected (↥(({x : T | x.val ∈ U} ∩ {x : T | x.val ∈ V}) ∩ Set.Icc x y)) := by
    let E : ↥((U ∩ V) ∩ Set.Icc x.val y.val) ≃o
        ↥(({x : T | x.val ∈ U} ∩ {x : T | x.val ∈ V}) ∩ Set.Icc x y) :=
      { toFun := fun a => ⟨⟨a.val, hT a.property.1⟩, a.property⟩
        invFun := fun a => ⟨a.val.val, a.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    letI := hc
    exact isConnected_of_equivalent E.equivalence
  exact ⟨fun x hx y hy hxy => aux x y (h.2.1 x.val hx y.val hy hxy),
    fun x hx y hy hxy => aux x y (h.2.2 x.val hx y.val hy hxy)⟩

private theorem glue_eq_restrict {P : Type} [PartialOrder P] {C : Type*} [Category C]
    {U V T : Set P} (h : GlueCover U V) (hU : U ⊆ T) {L M : P ⥤ C} {N : T ⥤ C}
    (hN : inclusion (show T ∩ V ⊆ T from Set.inter_subset_left) ⋙ N = onSet M (T ∩ V))
    (hL : onSet L U = inclusion hU ⋙ N) (hM : onSet L V = onSet M V) : onSet L T = N := by
  let A : Set T := {x | x.val ∈ U}
  let B : Set T := {x | x.val ∈ V}
  have cov : GlueCover A B := glue_cover_subtype h (Set.inter_subset_left.trans hU)
  let J : A ⥤ U := (show Monotone (fun x : A => (⟨x.val.val, x.property⟩ : U)) from fun _ _ h => h).functor
  let K : B ⥤ (T ∩ V : Set P) :=
    (show Monotone (fun x : B => (⟨x.val.val, x.val.property, x.property⟩ : (T ∩ V : Set P))) from fun _ _ h => h).functor
  let H : B ⥤ V := (show Monotone (fun x : B => (⟨x.val.val, x.property⟩ : V)) from fun _ _ h => h).functor
  have eA : onSet (onSet L T) A = onSet N A := congrArg (fun F => J ⋙ F) hL
  have eB : onSet (onSet L T) B = onSet N B :=
    (show onSet (onSet L T) B = K ⋙ onSet M (T ∩ V) from congrArg (fun F => H ⋙ F) hM).trans
      (congrArg (fun F => K ⋙ F) hN).symm
  have e : onLeftOverlap (V := B) (onSet N A) = onRightOverlap (U := A) (onSet N B) := rfl
  exact (lemma3_3 cov _ _ e).unique ⟨eA, eB⟩ ⟨rfl, rfl⟩

private theorem glue_fp_cells {P : Type} [PartialOrder P] {k : Type} [Field k]
    {X : PMod P k} (hX : finitelyPresentedOver X) :
    ∃ (g r : ℕ) (a : Fin g → P) (b : Fin r → P), PFD X ∧
      (∀ x, (∀ i, ¬ a i ≤ x) → IsZero (X.obj x)) ∧
      (∀ {x y : P} (h : x ≤ y), (∀ i, a i ≤ y → a i ≤ x) →
        (∀ j, b j ≤ y → b j ≤ x) → IsIso (X.map (homOfLE h))) := by
  obtain ⟨g, r, a, b, f, p, hz, he, hp⟩ := hX
  let S := ShortComplex.mk f p hz
  have hps (t : P) : Function.Surjective (p.app t).hom := by
    exact (ModuleCat.epi_iff_surjective _).mp ((NatTrans.epi_iff_epi_app _).mp hp t)
  have hpf : PFD X := by
    intro t
    letI : Module.Finite k ((free k (Fin g) a).obj t) :=
      inferInstanceAs (Module.Finite k (Finsupp.supported k k {l | a l ≤ t}))
    exact Module.Finite.of_surjective (p.app t).hom (hps t)
  refine ⟨g, r, a, b, hpf, ?_, ?_⟩
  · intro t ht
    apply (IsZero.iff_id_eq_zero _).mpr
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro u
    obtain ⟨v, hv⟩ := hps t u
    have h0 : v = 0 := by
      apply Subtype.ext
      ext i
      by_contra hi
      exact ht i (v.property (Finsupp.mem_support_iff.mpr hi))
    change u = 0
    rw [← hv, h0, map_zero]
  · intro x y h ha hb
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    change Function.Bijective (X.map (homOfLE h)).hom
    have hE : LinearMap.range (f.app y).hom = LinearMap.ker (p.app y).hom :=
      (ShortComplex.moduleCat_exact_iff_range_eq_ker (S.map ((evaluation P (ModuleCat.{0} k)).obj y))).mp
        (he.map ((evaluation P (ModuleCat.{0} k)).obj y))
    refine ⟨(injective_iff_map_eq_zero _).mpr ?_, ?_⟩
    · intro v hv
      obtain ⟨w, hw⟩ := hps x v
      have hw' := glue_linear_naturality p h w
      rw [hw, hv] at hw'
      have hmem : ((free k (Fin g) a).map (homOfLE h)).hom w ∈ LinearMap.range (f.app y).hom :=
        hE.ge (LinearMap.mem_ker.mpr hw')
      obtain ⟨u, hu⟩ := hmem
      obtain ⟨u', hu'⟩ := glue_free_step_surj (k := k) b h hb u
      have hw'' := glue_linear_naturality f h u'
      rw [hu', hu] at hw''
      have hw''' : w = (f.app x).hom u' := Subtype.ext (congrArg (fun z => z.val) hw'')
      rw [← hw, hw''']
      exact congrArg (fun f' : free k (Fin r) b ⟶ X => (f'.app x).hom u') hz
    · intro v
      obtain ⟨w, hw⟩ := hps y v
      obtain ⟨w', hw'⟩ := glue_free_step_surj (k := k) a h ha w
      exact ⟨(p.app x).hom w', (glue_linear_naturality p h w').symm.trans
        ((congrArg (p.app y).hom hw').trans hw)⟩

private theorem glue_grade_bound {I : Type} [Finite I] (a : I → ℤ) :
    ∃ d : ℕ, ∀ i, -(d : ℤ) ≤ a i ∧ a i ≤ (d : ℤ) := by
  letI := Fintype.ofFinite I
  refine ⟨Finset.univ.sup (fun i => (a i).natAbs), fun i => ?_⟩
  have h : (a i).natAbs ≤ Finset.univ.sup (fun i => (a i).natAbs) :=
    Finset.le_sup (f := fun i => (a i).natAbs) (Finset.mem_univ i)
  omega

private theorem glue_wall_bound {I : Type} [Finite I] (e : I → GridEndpoint) :
    ∃ d : ℕ, ∀ i z, e i = gridEndpoint z → z ≤ (d : ℤ) := by
  let f (i : I) : ℤ := ((e i).unbotD ⊤).untopD 0
  obtain ⟨d, hd⟩ := glue_grade_bound f
  refine ⟨d, fun i z h => ?_⟩
  have he : f i = z := by simp [f, h, gridEndpoint]
  exact he ▸ (hd i).2

private theorem glue_in_box {n : ℕ} {d : ℤ} :
    (Set.Finite {x : GridLattice n | ∀ i, -d ≤ x i ∧ x i ≤ d}) := by
  let f (x : ↥{x : GridLattice n | ∀ i, -d ≤ x i ∧ x i ≤ d}) : Fin n → Set.Icc (-d) d :=
    fun i => ⟨x.val i, x.property i⟩
  haveI := Finite.of_injective f (fun x y h => Subtype.ext (funext fun i => congrArg (fun p => (p i).val) h))
  exact Set.toFinite _

private theorem glue_floor_carrier {n : ℕ} (S : GridRectangle n) (d : ℤ)
    (hl : ∀ i z, S.lower i = gridEndpoint z → z ≤ d)
    (hu : ∀ i z, S.upper i = gridEndpoint z → z < d) (x : GridLattice n) :
    (fun i => min (x i) d) ∈ S.carrier ↔ x ∈ S.carrier := by
  simp only [GridRectangle.carrier, Set.mem_setOf_eq]
  have hlow (i : Fin n) : S.lower i ≤ gridEndpoint (min (x i) d) ↔ S.lower i ≤ gridEndpoint (x i) := by
    have he := hl i
    cases heq : S.lower i with
    | none => exact ⟨fun _ => bot_le, fun _ => bot_le⟩
    | some a =>
      cases a with
      | top =>
        exact ⟨fun h => (WithTop.coe_ne_top (top_le_iff.mp (WithBot.coe_le_coe.mp h))).elim,
          fun h => (WithTop.coe_ne_top (top_le_iff.mp (WithBot.coe_le_coe.mp h))).elim⟩
      | coe a =>
        change gridEndpoint a ≤ gridEndpoint (min (x i) d) ↔ gridEndpoint a ≤ gridEndpoint (x i)
        simpa only [gridEndpoint_le, le_min_iff, he a heq, and_true]
  have hup (i : Fin n) : gridEndpoint (min (x i) d) ≤ S.upper i ↔ gridEndpoint (x i) ≤ S.upper i := by
    have he := hu i
    cases heq : S.upper i with
    | none =>
      exact ⟨fun h => (WithBot.coe_ne_bot (WithBot.le_bot_iff.mp h)).elim,
        fun h => (WithBot.coe_ne_bot (WithBot.le_bot_iff.mp h)).elim⟩
    | some a =>
      cases a with
      | top => exact ⟨fun _ => WithBot.coe_le_coe.mpr le_top, fun _ => WithBot.coe_le_coe.mpr le_top⟩
      | coe a =>
        change gridEndpoint (min (x i) d) ≤ gridEndpoint a ↔ gridEndpoint (x i) ≤ gridEndpoint a
        have had := he a heq
        simp only [gridEndpoint_le, min_le_iff, not_le.mpr had, or_false]
  exact forall_congr' fun i => (hlow i).and (hup i)

private theorem glue_iso_map_congr {Q : Type} [PartialOrder Q] {k : Type} [Field k]
    {F G : PMod Q k} (e : F = G) {x y : Q} (h : x ≤ y) :
    IsIso (F.map (homOfLE h)) ↔ IsIso (G.map (homOfLE h)) := by
  subst G
  rfl

private theorem glue_fp_rectangle {n : ℕ} {k : Type} [Field k]
    (S : GridRectangle n) {U : Set (GridLattice n)} (hU : S.expanded ⊆ U)
    {M L : PMod (GridLattice n) k} {N : PMod ↥U k}
    (hlocal : onSet L U = N)
    (houtside : onSet L S.carrierᶜ = onSet M S.carrierᶜ)
    (hM : finitelyPresentedOver M) (hN : finitelyPresentedOver N) : finitelyPresentedOver L := by
  letI : CategoryTheory.Category (GridLattice n) := Preorder.smallCategory _
  obtain ⟨_, _, aM, bM, hPM, hZM, hIM⟩ := glue_fp_cells hM
  obtain ⟨_, _, aN, bN, hPN, hZN, hIN⟩ := glue_fp_cells hN
  let a (i : Fin n × _) : ℤ := aM i.2 i.1
  let b (i : Fin n × _) : ℤ := bM i.2 i.1
  let c (i : Fin n × _) : ℤ := (aN i.2).val i.1
  let e (i : Fin n × _) : ℤ := (bN i.2).val i.1
  obtain ⟨da, ha⟩ := glue_grade_bound a
  obtain ⟨db, hb⟩ := glue_grade_bound b
  obtain ⟨dc, hc⟩ := glue_grade_bound c
  obtain ⟨de, he⟩ := glue_grade_bound e
  obtain ⟨dl, hl⟩ := glue_wall_bound S.lower
  obtain ⟨du, hu⟩ := glue_wall_bound S.upper
  let d : ℤ := (da + db + dc + de + dl + du + 1 : ℕ)
  let B := (glue_in_box (n := n) (d := d)).toFinset
  have hda (i j) : -d ≤ aM j i ∧ aM j i ≤ d := by
    have h := ha (i, j)
    dsimp [a] at h
    dsimp [d]
    omega
  have hdb (i j) : (bM j i) ≤ d := by
    have h := hb (i, j)
    dsimp [b] at h
    dsimp [d]
    omega
  have hdc (i j) : -d ≤ (aN j).val i ∧ (aN j).val i ≤ d := by
    have h := hc (i, j)
    dsimp [c] at h
    dsimp [d]
    omega
  have hde (i j) : (bN j).val i ≤ d := by
    have h := he (i, j)
    dsimp [e] at h
    dsimp [d]
    omega
  have comp (x : GridLattice n) : (fun i => min (x i) d) ∈ S.carrier ↔ x ∈ S.carrier :=
    glue_floor_carrier S d (fun i z h => by have := hl i z h; dsimp [d]; omega)
      (fun i z h => by have := hu i z h; dsimp [d]; omega) x
  have hobj_in (x : GridLattice n) (hx : x ∈ S.carrier) :
      L.obj x = N.obj ⟨x, hU (rect_subset_expanded S hx)⟩ :=
    CategoryTheory.Functor.congr_obj hlocal ⟨x, hU (rect_subset_expanded S hx)⟩
  have hobj_out (x : GridLattice n) (hx : x ∉ S.carrier) : L.obj x = M.obj x :=
    CategoryTheory.Functor.congr_obj houtside ⟨x, hx⟩
  have hPL : PFD L := by
    intro x
    by_cases hx : x ∈ S.carrier
    · exact (hobj_in x hx).symm ▸ hPN _
    · exact (hobj_out x hx).symm ▸ hPM _
  apply glue_fp_of_floor hPL B
  intro x
  by_cases hxs : ∀ i, -d ≤ x i
  · let z : GridLattice n := fun i => min (x i) d
    have hzx : z ≤ x := fun i => min_le_left _ _
    have hzB : z ∈ B := by
      rw [Set.Finite.mem_toFinset]
      exact fun i => ⟨le_min (hxs i) (by dsimp [d]; omega), min_le_right _ _⟩
    refine Or.inr ⟨z, hzB, hzx, ?_, ?_⟩
    · intro t ht htx
      have ht' : ∀ i, -d ≤ t i ∧ t i ≤ d := (Set.Finite.mem_toFinset _).mp ht
      exact fun i => le_min (htx i) (ht' i).2
    · by_cases hx : x ∈ S.carrier
      · have hz : z ∈ S.carrier := (comp x).mpr hx
        have hsN : (⟨z, hU (rect_subset_expanded S hz)⟩ : U) ≤ ⟨x, hU (rect_subset_expanded S hx)⟩ := hzx
        exact (glue_iso_map_congr hlocal hsN).mpr (hIN hsN
          (fun j hj i => le_min (hj i) (hdc i j).2) (fun j hj i => le_min (hj i) (hde i j)))
      · have hz : z ∉ S.carrier := fun h => hx ((comp x).mp h)
        have hs : (⟨z, hz⟩ : ↥S.carrierᶜ) ≤ ⟨x, hx⟩ := hzx
        exact (glue_iso_map_congr houtside hs).mpr (hIM hzx
          (fun j hj i => le_min (hj i) (hda i j).2) (fun j hj i => le_min (hj i) (hdb i j)))
  · push_neg at hxs
    obtain ⟨i, hi⟩ := hxs
    refine Or.inl ⟨?_, ?_⟩
    · intro t ht htx
      have ht' : ∀ i, -d ≤ t i ∧ t i ≤ d := (Set.Finite.mem_toFinset _).mp ht
      exact (not_le.mpr hi) ((ht' i).1.trans (htx i))
    · by_cases hx : x ∈ S.carrier
      · exact (hobj_in x hx).symm ▸ hZN _ (fun j hj => (not_le.mpr hi) ((hdc i j).1.trans (hj i)))
      · exact (hobj_out x hx).symm ▸ hZM _ (fun j hj => (not_le.mpr hi) ((hda i j).1.trans (hj i)))

/-- Corollary 3.7(1), pp. 11–12. Gluing finitely presented patches gives a finitely presented module. -/
theorem corollary3_7_finitelyPresented (S : GridRectangle n) {U : Set (GridLattice n)} (hU : S.expanded ⊆ U)
    {M L : PMod (GridLattice n) k} {N : PMod ↥U k}
    (e : inclusion (show U \ S.carrier ⊆ U from Set.diff_subset) ⋙ N = onSet M (U \ S.carrier))
    (hinside : onSet L S.expanded = inclusion hU ⋙ N)
    (houtside : onSet L S.carrierᶜ = onSet M S.carrierᶜ)
    (hM : finitelyPresentedOver M) (hN : finitelyPresentedOver N) : finitelyPresentedOver L := by
  have hlocal : onSet L U = N := glue_eq_restrict (corollary3_6 S) hU e hinside houtside
  exact glue_fp_rectangle S hU hlocal houtside hM hN

private theorem glue_isZero_of_retract_cat {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    {X Y : C} (i : X ⟶ Y) (p : Y ⟶ X) (h : i ≫ p = 𝟙 X) (hy : IsZero Y) : IsZero X := by
  apply (IsZero.iff_id_eq_zero X).mpr
  rw [← h, hy.eq_of_tgt i 0, zero_comp]

private theorem glue_local_retract {n : ℕ} {k : Type} [Field k]
    (S : GridRectangle n) {U : Set (GridLattice n)} (hU : S.expanded ⊆ U)
    {F N : PMod ↥U k} (hz : ∀ x : U, x.val ∉ S.carrier → IsZero (F.obj x))
    (a : inclusion hU ⋙ F ⟶ inclusion hU ⋙ N) (b : inclusion hU ⋙ N ⟶ inclusion hU ⋙ F)
    (hab : a ≫ b = 𝟙 (inclusion hU ⋙ F)) : ∃ (i : F ⟶ N) (p : N ⟶ F), i ≫ p = 𝟙 F := by
  let ia (x : U) : F.obj x ⟶ N.obj x := if h : x.val ∈ S.expanded then a.app ⟨x.val, h⟩ else 0
  let pb (x : U) : N.obj x ⟶ F.obj x := if h : x.val ∈ S.expanded then b.app ⟨x.val, h⟩ else 0
  have ie (x : U) (h : x.val ∈ S.expanded) : ia x = a.app ⟨x.val, h⟩ := dif_pos h
  have pe (x : U) (h : x.val ∈ S.expanded) : pb x = b.app ⟨x.val, h⟩ := dif_pos h
  have hi0 (x : U) (h : x.val ∉ S.carrier) : ia x = 0 := (hz x h).eq_of_src _ _
  have hp0 (x : U) (h : x.val ∉ S.carrier) : pb x = 0 := (hz x h).eq_of_tgt _ _
  have ha (x y : U) (hx : x.val ∈ S.expanded) (hy : y.val ∈ S.expanded) (h : x ≤ y) :
      F.map (homOfLE h) ≫ ia y = ia x ≫ N.map (homOfLE h) := by
    rw [ie x hx, ie y hy]
    exact a.naturality (homOfLE h : (⟨x.val, hx⟩ : ↥S.expanded) ⟶ ⟨y.val, hy⟩)
  have hb (x y : U) (hx : x.val ∈ S.expanded) (hy : y.val ∈ S.expanded) (h : x ≤ y) :
      N.map (homOfLE h) ≫ pb y = pb x ≫ F.map (homOfLE h) := by
    rw [pe x hx, pe y hy]
    exact b.naturality (homOfLE h : (⟨x.val, hx⟩ : ↥S.expanded) ⟶ ⟨y.val, hy⟩)
  have bridge (x y : U) (h : x ≤ y) (hx : x.val ∈ S.expanded) (hy : y.val ∉ S.expanded) :
      ∃ c : U, c.val ∈ S.expanded ∧ c.val ∉ S.carrier ∧ x ≤ c ∧ c ≤ y := by
    letI := (corollary3_6 S).2.1 x.val hx y.val (fun h => hy (rect_subset_expanded S h)) h
    let c := Classical.arbitrary (↥((S.expanded ∩ S.carrierᶜ) ∩ Set.Icc x.val y.val))
    exact ⟨⟨c.val, hU c.property.1.1⟩, c.property.1.1, c.property.1.2, c.property.2.1, c.property.2.2⟩
  have bridge' (x y : U) (h : x ≤ y) (hx : x.val ∉ S.expanded) (hy : y.val ∈ S.expanded) :
      ∃ c : U, c.val ∈ S.expanded ∧ c.val ∉ S.carrier ∧ x ≤ c ∧ c ≤ y := by
    letI := (corollary3_6 S).2.2 x.val (fun h => hx (rect_subset_expanded S h)) y.val hy h
    let c := Classical.arbitrary (↥((S.expanded ∩ S.carrierᶜ) ∩ Set.Icc x.val y.val))
    exact ⟨⟨c.val, hU c.property.1.1⟩, c.property.1.1, c.property.1.2, c.property.2.1, c.property.2.2⟩
  let i : F ⟶ N := {
    app := ia
    naturality := by
      intro x y f
      have h := leOfHom f
      change F.map (homOfLE h) ≫ ia y = ia x ≫ N.map (homOfLE h)
      by_cases hx : x.val ∈ S.expanded
      · by_cases hy : y.val ∈ S.expanded
        · exact ha x y hx hy h
        · have hyo : y.val ∉ S.carrier := fun h => hy (rect_subset_expanded S h)
          obtain ⟨c, hc, hco, hxc, hcy⟩ := bridge x y h hx hy
          rw [hi0 y hyo, comp_zero, show homOfLE h = homOfLE hxc ≫ homOfLE hcy from Subsingleton.elim _ _,
            CategoryTheory.Functor.map_comp, ← Category.assoc, ← ha x c hx hc hxc, hi0 c hco, comp_zero, zero_comp]
      · exact (hz x (fun h => hx (rect_subset_expanded S h))).eq_of_src _ _ }
  let p : N ⟶ F := {
    app := pb
    naturality := by
      intro x y f
      have h := leOfHom f
      change N.map (homOfLE h) ≫ pb y = pb x ≫ F.map (homOfLE h)
      by_cases hy : y.val ∈ S.expanded
      · by_cases hx : x.val ∈ S.expanded
        · exact hb x y hx hy h
        · have hxo : x.val ∉ S.carrier := fun h => hx (rect_subset_expanded S h)
          obtain ⟨c, hc, hco, hxc, hcy⟩ := bridge' x y h hx hy
          rw [hp0 x hxo, zero_comp, show homOfLE h = homOfLE hxc ≫ homOfLE hcy from Subsingleton.elim _ _,
            CategoryTheory.Functor.map_comp, Category.assoc, hb c y hc hy hcy, hp0 c hco, zero_comp, comp_zero]
      · exact (hz y (fun h => hy (rect_subset_expanded S h))).eq_of_tgt _ _ }
  refine ⟨i, p, NatTrans.ext (funext fun x => ?_)⟩
  change ia x ≫ pb x = 𝟙 (F.obj x)
  by_cases hx : x.val ∈ S.expanded
  · rw [ie x hx, pe x hx]
    exact NatTrans.congr_app hab ⟨x.val, hx⟩
  · exact (hz x (fun h => hx (rect_subset_expanded S h))).eq_of_tgt _ _

private theorem glue_indec_retract {P : Type} [PartialOrder P] {k : Type} [Field k]
    {X Y : PMod P k} (hY : Indecomposable Y) (hX : ¬ IsZero X)
    (a : X ⟶ Y) (b : Y ⟶ X) (h : a ≫ b = 𝟙 X) : Nonempty (X ≅ Y) := by
  letI : IsSplitMono a := IsSplitMono.mk' ⟨b, h⟩
  have hb := isBilimitBinaryBiconeOfIsSplitMonoOfCokernel (cokernelIsCokernel a)
  rcases hY.2 _ _ (biprod.uniqueUpToIso _ _ hb) with hx | hc
  · exact (hX hx).elim
  · haveI : Epi a := Preadditive.epi_of_isZero_cokernel a hc
    have hr : b ≫ a = 𝟙 Y := by
      apply (cancel_epi a).mp
      rw [← Category.assoc, h, Category.id_comp, Category.comp_id]
    exact ⟨⟨a, b, h, hr⟩⟩

private theorem glue_sigma_projection {I : Type} (F : I → PMod P k) (i : I) :
    ∃ p : (∐ F) ⟶ F i,
      Sigma.ι F i ≫ p = 𝟙 _ ∧ ∀ j, j ≠ i → Sigma.ι F j ≫ p = 0 := by
  let p : ∀ j, F j ⟶ F i := fun j => if h : j = i then eqToHom (congrArg F h) else 0
  exact ⟨Sigma.desc p, by simp [p], fun j h => by simp [p, h]⟩

private theorem glue_sigma_fiber {I : Type} (F : I → PMod P k) (r : P) :
    ∃ e : (∐ F).obj r ≅ ModuleCat.of k (Π₀ i, (F i).obj r),
      ∀ i, (Sigma.ι F i).app r ≫ e.hom = ModuleCat.ofHom (DirectSum.lof k I (fun j => (F j).obj r) i) := by
  let E := (evaluation P (ModuleCat k)).obj r
  let V (i : I) := E.obj (F i)
  let e := PreservesCoproduct.iso E F
  have h (i : I) : (Sigma.ι F i).app r ≫ e.hom = Sigma.ι V i := by
    change E.map (Sigma.ι F i) ≫ e.hom = _
    have hh : E.map (Sigma.ι F i) ≫ inv e.inv = Sigma.ι V i := by
      simpa only [e, ← PreservesCoproduct.inv_hom] using
        (map_ι_comp_inv_sigmaComparison (G := E) (f := F) i)
    have hinv : inv e.inv = e.hom := IsIso.inv_eq_of_hom_inv_id e.inv_hom_id
    simpa only [hinv] using hh
  exact ⟨e ≪≫ ModuleCat.coprodIsoDirectSum V, fun i => by
    change (Sigma.ι F i).app r ≫ e.hom ≫ (ModuleCat.coprodIsoDirectSum V).hom = _
    rw [← Category.assoc, h, ModuleCat.ι_coprodIsoDirectSum_hom]⟩

private theorem glue_sigma_component {I : Type} (F : I → PMod P k) (i : I) (r : P)
    (e : (∐ F).obj r ≅ ModuleCat.of k (Π₀ i, (F i).obj r))
    (he : ∀ j, (Sigma.ι F j).app r ≫ e.hom =
      ModuleCat.ofHom (DirectSum.lof k I (fun a => (F a).obj r) j))
    (p : (∐ F) ⟶ F i) (hp : Sigma.ι F i ≫ p = 𝟙 _)
    (hp' : ∀ j, j ≠ i → Sigma.ι F j ≫ p = 0) (x : (∐ F).obj r) :
    (p.app r).hom x = (e.hom.hom x) i := by
  let E := (evaluation P (ModuleCat k)).obj r
  let c := ModuleCat.ofHom (DirectSum.component k I (fun a => (F a).obj r) i)
  have hc : p.app r = e.hom ≫ c := by
    apply (isColimitOfHasCoproductOfPreservesColimit E F).hom_ext
    rintro ⟨j⟩
    change (Sigma.ι F j).app r ≫ p.app r = (Sigma.ι F j).app r ≫ e.hom ≫ c
    rw [← Category.assoc, he]
    by_cases hj : j = i
    · subst j
      change (Sigma.ι F i ≫ p).app r = _
      rw [hp]
      ext y
      change y = DirectSum.component k I (fun a => (F a).obj r) i
        (DirectSum.lof k I (fun a => (F a).obj r) i y)
      rw [DirectSum.component.of, dif_pos rfl]
    · change (Sigma.ι F j ≫ p).app r = _
      rw [hp' j hj]
      ext y
      change 0 = DirectSum.component k I (fun a => (F a).obj r) i
        (DirectSum.lof k I (fun a => (F a).obj r) j y)
      rw [DirectSum.component.of, dif_neg hj]
  rw [hc]
  rfl

private theorem glue_nonzero_fiber {X : PMod P k} (hX : ¬ IsZero X) :
    ∃ r, ∃ x : X.obj r, x ≠ 0 := by
  by_contra! h
  apply hX
  apply Functor.isZero
  intro r
  apply (IsZero.iff_id_eq_zero _).2
  ext x
  exact h r x

private theorem glue_exchange_index {I : Type} (F : I → PMod P k) {X : PMod P k}
    (hX : Indecomposable X) (hXfin : PFD X) (i : X ⟶ ∐ F) (p : (∐ F) ⟶ X)
    (hip : i ≫ p = 𝟙 X) (pr : ∀ j, (∐ F) ⟶ F j)
    (hpr : ∀ j, Sigma.ι F j ≫ pr j = 𝟙 _)
    (hpr0 : ∀ j l, l ≠ j → Sigma.ι F l ≫ pr j = 0) :
    ∃ j, IsIso (i ≫ pr j ≫ Sigma.ι F j ≫ p) := by
  obtain ⟨r, x, hx⟩ := glue_nonzero_fiber hX.1
  obtain ⟨e, he⟩ := glue_sigma_fiber F r
  let y := (i.app r).hom x
  let z := e.hom.hom y
  let f (j : I) := i ≫ pr j ≫ Sigma.ι F j ≫ p
  let t := ∑ j ∈ z.support, f j
  have hcomp (j : I) : ((pr j).app r).hom y = z j :=
    glue_sigma_component F j r e he (pr j) (hpr j) (hpr0 j) y
  have hy : ∑ j ∈ z.support, ((Sigma.ι F j).app r).hom (z j) = y := by
    have hinj : Function.Injective e.hom.hom :=
      (ConcreteCategory.isIso_iff_bijective e.hom).mp inferInstance |>.1
    apply hinj
    rw [map_sum]
    have hj (j : I) : e.hom.hom (((Sigma.ι F j).app r).hom (z j)) =
        DirectSum.lof k I (fun j => (F j).obj r) j (z j) := by
      exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (he j)) (z j)
    simp_rw [hj]
    exact DirectSum.sum_support_of z
  have ht : (t.app r).hom x = x := by
    change ((∑ j ∈ z.support, f j).app r).hom x = _
    rw [NatTrans.app_sum, ModuleCat.hom_sum, LinearMap.sum_apply]
    have hf (j : I) : ((f j).app r).hom x = (p.app r).hom (((Sigma.ι F j).app r).hom (z j)) := by
      change (p.app r).hom (((Sigma.ι F j).app r).hom (((pr j).app r).hom y)) = _
      rw [hcomp]
    simp_rw [hf]
    rw [← map_sum, hy]
    exact comp_eq_apply hip r x
  have hnot : ¬ IsIso (𝟙 X - t) := by
    intro h
    letI := h
    have hinj := ((ConcreteCategory.isIso_iff_bijective ((𝟙 X - t).app r)).mp inferInstance).1
    apply hx
    apply hinj
    simp [ht, NatTrans.app_sub]
  letI : IsLocalRing (End X) := (lemma2_3 X hXfin).mp hX
  have hunit : IsUnit (End.of t) := by
    have hadd : End.of t + (1 - End.of t) = (1 : End X) := add_sub_cancel ..
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one hadd with h | h
    · exact h
    · exact False.elim (hnot ((CategoryTheory.isUnit_iff_isIso _).mp h))
  have hsum : ∑ j ∈ z.support, End.of (f j) = End.of t := by
    apply End.ext
    exact map_sum (End.addEquiv (X := X)) _ _
  rw [← hsum] at hunit
  obtain ⟨j, _, hj⟩ := IsLocalRing.exists_of_isUnit_sum hunit
  exact ⟨j, (CategoryTheory.isUnit_iff_isIso _).mp hj⟩


private theorem glue_decomposition_retract {P : Type} [PartialOrder P] {k : Type} [Field k]
    {X Y : PMod P k} (hX : Indecomposable X) (hfin : PFD X) (A : IndecomposableDecomposition Y)
    (i : X ⟶ Y) (p : Y ⟶ X) (h : i ≫ p = 𝟙 X) : ∃ j, Nonempty (X ≅ A.summand j) := by
  obtain ⟨e⟩ := A.decomposition
  let a := i ≫ e.hom
  let b := e.inv ≫ p
  have hab : a ≫ b = 𝟙 X := by simpa [a, b, Category.assoc] using h
  choose pr hpr hpr0 using glue_sigma_projection A.summand
  obtain ⟨j, hj⟩ := glue_exchange_index A.summand hX hfin a b hab pr hpr hpr0
  let r := a ≫ pr j
  let s := Sigma.ι A.summand j ≫ b
  haveI : IsIso (r ≫ s) := by simpa only [r, s, Category.assoc] using hj
  have hrs : r ≫ (s ≫ inv (r ≫ s)) = 𝟙 X := by rw [← Category.assoc, IsIso.hom_inv_id]
  exact ⟨j, glue_indec_retract (A.indecomposable j) hX.1 r _ hrs⟩

/-- Corollary 3.7(2), pp. 11–12. A local replacement with no summand confined to the interior is indecomposable. -/
theorem corollary3_7_indecomposable (S : GridRectangle n) {U : Set (GridLattice n)} (hU : S.expanded ⊆ U)
    {M L : PMod (GridLattice n) k} {N : PMod ↥U k} (hL : PFD L)
    (hinside : onSet L S.expanded = inclusion hU ⋙ N)
    (houtside : onSet L S.carrierᶜ = onSet M S.carrierᶜ)
    (hM : Indecomposable (onSet M S.carrierᶜ))
    (A : IndecomposableDecomposition N)
    (hA : ∀ i, ¬ IsZero (inclusion (show U \ S.carrier ⊆ U from Set.diff_subset) ⋙ A.summand i)) :
    Indecomposable L := by
  letI : CategoryTheory.Category (GridLattice n) := Preorder.smallCategory _
  have hV : Indecomposable (onSet L S.carrierᶜ) := houtside.symm ▸ hM
  refine ⟨fun hz => hV.1 (glue_isZero_restrict _ hz), ?_⟩
  have aux {X : PMod (GridLattice n) k} (i : X ⟶ L) (p : L ⟶ X) (hip : i ≫ p = 𝟙 X)
      (hX : IsZero (onSet X S.carrierᶜ)) : IsZero X := by
    have hz (x : GridLattice n) (hx : x ∉ S.carrier) : IsZero (X.obj x) :=
      (Functor.isZero_iff (onSet X S.carrierᶜ)).mp hX ⟨x, hx⟩
    let F := onSet X U
    let E := inclusion hU
    let R := (Functor.whiskeringLeft ↥S.expanded (GridLattice n) (ModuleCat.{0} k)).obj (intoPoset S.expanded)
    let q : R.obj L ≅ E ⋙ N := eqToIso hinside
    let a : E ⋙ F ⟶ E ⋙ N := R.map i ≫ q.hom
    let b : E ⋙ N ⟶ E ⋙ F := q.inv ≫ R.map p
    have ae : a ≫ b = 𝟙 (E ⋙ F) := by
      change (R.map i ≫ q.hom) ≫ q.inv ≫ R.map p = 𝟙 (R.obj X)
      simp only [Category.assoc, Iso.hom_inv_id_assoc, ← R.map_comp, hip, R.map_id]
    obtain ⟨f, g, hfg⟩ := glue_local_retract S hU (fun x => hz x.val) a b ae
    have hfin : PFD F := fun x => glue_pfd_of_retract hL i p hip x.val
    obtain ⟨B⟩ := theorem2_1_exists F hfin
    obtain ⟨e⟩ := B.decomposition
    have hs (j : B.Index) : False := by
      obtain ⟨q, hq, _⟩ := glue_sigma_projection B.summand j
      let j₁ := Sigma.ι B.summand j ≫ e.inv
      let j₂ := e.hom ≫ q
      have he : j₁ ≫ j₂ = 𝟙 (B.summand j) := by simpa [j₁, j₂, Category.assoc] using hq
      have hr : (j₁ ≫ f) ≫ (g ≫ j₂) = 𝟙 (B.summand j) := by
        calc
          _ = j₁ ≫ (f ≫ g) ≫ j₂ := by simp only [Category.assoc]
          _ = _ := by rw [hfg, Category.id_comp, he]
      obtain ⟨l, ⟨d⟩⟩ := glue_decomposition_retract (B.indecomposable j)
        (glue_pfd_of_retract hfin j₁ j₂ he) A (j₁ ≫ f) (g ≫ j₂) hr
      apply hA l
      apply (Functor.isZero_iff _).mpr
      intro x
      let y : U := ⟨x.val, x.property.1⟩
      exact IsZero.of_iso (glue_isZero_of_retract_cat (j₁.app y) (j₂.app y)
        (NatTrans.congr_app he y) (hz x.val x.property.2)) (d.app y).symm
    have hF : IsZero F := by
      apply IsZero.of_iso _ e
      rw [IsZero.iff_id_eq_zero]
      apply Sigma.hom_ext
      intro j
      exact (hs j).elim
    apply (Functor.isZero_iff X).mpr
    intro x
    by_cases hx : x ∈ S.carrier
    · exact (Functor.isZero_iff F).mp hF ⟨x, hU (rect_subset_expanded S hx)⟩
    · exact hz x hx
  intro X Y e
  let R := (Functor.whiskeringLeft ↥S.carrierᶜ (GridLattice n) (ModuleCat.{0} k)).obj (intoPoset S.carrierᶜ)
  rcases hV.2 _ _ (R.mapIso e ≪≫ (glue_biprod_restrict S.carrierᶜ X Y).some) with hX | hY
  · exact Or.inl (aux (biprod.inl ≫ e.inv) (e.hom ≫ biprod.fst) (by simp) hX)
  · exact Or.inr (aux (biprod.inr ≫ e.inv) (e.hom ≫ biprod.snd) (by simp) hY)

private theorem glue_fp_two_fibers {P : Type} [PartialOrder P] {X : PMod P ℚ} (d : P ≃o ℤ)
    (hfin : PFD X) (hz : ∀ x, d x ≠ 0 → d x ≠ 1 → IsZero (X.obj x)) : finitelyPresentedOver X := by
  let B : Finset P := {d.symm 0, d.symm 1, d.symm 2}
  apply glue_fp_of_floor hfin B
  intro x
  have aux (t : ℤ) (ht : t ∈ ({0, 1, 2} : Finset ℤ)) (htx : t ≤ d x)
      (hmax : ∀ u ∈ ({0, 1, 2} : Finset ℤ), u ≤ d x → u ≤ t)
      (hi : ∀ h : d.symm t ≤ x, IsIso (X.map (homOfLE h))) :
      ∃ b ∈ B, ∃ h : b ≤ x, (∀ a ∈ B, a ≤ x → a ≤ b) ∧ IsIso (X.map (homOfLE h)) := by
    have hB : ∀ p : P, p ∈ B ↔ d p ∈ ({0, 1, 2} : Finset ℤ) := by
      intro p
      simp only [B, Finset.mem_insert, Finset.mem_singleton]
      constructor <;> rintro (h | h | h)
      · exact Or.inl (by simp [h])
      · exact Or.inr (Or.inl (by simp [h]))
      · exact Or.inr (Or.inr (by simp [h]))
      · exact Or.inl (d.injective (by simp [h]))
      · exact Or.inr (Or.inl (d.injective (by simp [h])))
      · exact Or.inr (Or.inr (d.injective (by simp [h])))
    have h : d.symm t ≤ x := d.le_iff_le.mp (by simpa using htx)
    refine ⟨d.symm t, (hB _).mpr (by simpa using ht), h, ?_, hi h⟩
    intro a ha hax
    exact d.le_iff_le.mp (by simpa using hmax (d a) ((hB a).mp ha) (d.monotone hax))
  by_cases hn : d x < 0
  · refine Or.inl ⟨?_, hz x (by omega) (by omega)⟩
    intro a ha hax
    have h := d.monotone hax
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> simp only [OrderIso.apply_symm_apply] at h <;> omega
  · right
    by_cases h0 : d x = 0
    · apply aux 0 (by simp) (by omega)
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro u (rfl | rfl | rfl) <;> omega
      · intro h
        haveI := homOfLE_isIso_of_eq h (d.injective (by simp [h0]))
        infer_instance
    · by_cases h1 : d x = 1
      · apply aux 1 (by simp) (by omega)
        · simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro u (rfl | rfl | rfl) <;> omega
        · intro h
          haveI := homOfLE_isIso_of_eq h (d.injective (by simp [h1]))
          infer_instance
      · apply aux 2 (by simp) (by omega)
        · simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro u (rfl | rfl | rfl) <;> omega
        · intro h
          have hx := hz x h0 h1
          have hy := hz (d.symm 2) (by simp) (by simp)
          rw [hy.eq_of_src (X.map (homOfLE h)) (hy.iso hx).hom]
          infer_instance

/-- Corollary 3.7, pp. 11–12. The restrictions to the singleton interior and its exterior do not determine the arrow to the collar. -/
theorem corollary3_7_counterexample :
    ∃ (S : GridRectangle 1) (U : Set (GridLattice 1)) (_ : S.expanded ⊆ U)
      (M L₁ L₂ : PMod (GridLattice 1) ℚ) (N : PMod ↥U ℚ),
      (∃ h : S.carrier ⊆ U, onSet L₁ S.carrier = inclusion h ⋙ N ∧
        onSet L₂ S.carrier = inclusion h ⋙ N) ∧
      (inclusion (show U \ S.carrier ⊆ U from Set.diff_subset) ⋙ N = onSet M (U \ S.carrier)) ∧
      onSet L₁ S.carrierᶜ = onSet M S.carrierᶜ ∧ onSet L₂ S.carrierᶜ = onSet M S.carrierᶜ ∧
      finitelyPresentedOver M ∧ finitelyPresentedOver N ∧
      finitelyPresentedOver L₁ ∧ finitelyPresentedOver L₂ ∧ ¬ Nonempty (L₁ ≅ L₂) := by
  letI : CategoryTheory.Category (GridLattice 1) := Preorder.smallCategory _
  let d : GridLattice 1 ≃o ℤ := OrderIso.funUnique (Fin 1) ℤ
  let U : Set (GridLattice 1) := Set.univ
  let S : GridRectangle 1 := ⟨fun _ => gridEndpoint 0, fun _ => gridEndpoint 0, le_rfl⟩
  have hs (x : GridLattice 1) : x ∈ S.carrier ↔ d x = 0 := by
    change (∀ i : Fin 1, gridEndpoint 0 ≤ gridEndpoint (x i) ∧ gridEndpoint (x i) ≤ gridEndpoint 0) ↔ x 0 = 0
    simp only [gridEndpoint_le]
    constructor
    · intro h
      exact le_antisymm (h 0).2 (h 0).1
    · intro h i
      rw [Subsingleton.elim i (0 : Fin 1), h]
      exact ⟨le_rfl, le_rfl⟩
  let V (x : GridLattice 1) : Submodule ℚ ℚ := if d x = 0 ∨ d x = 1 then ⊤ else ⊥
  let E (t : Bool) (x y : ℤ) : Prop := x = y ∨ (t = true ∧ x = 0 ∧ y = 1)
  let s (t : Bool) (x y : GridLattice 1) : ℚ := if E t (d x) (d y) then 1 else 0
  have hs_mem (t : Bool) {x y : GridLattice 1} (a : V x) : s t x y • a.val ∈ V y := by
    by_cases h : E t (d x) (d y)
    · rw [show s t x y = 1 from if_pos h, one_smul]
      rcases h with h | ⟨_, _, hy⟩
      · have he : x = y := d.injective h
        subst y
        exact a.property
      · change a.val ∈ (if d y = 0 ∨ d y = 1 then (⊤ : Submodule ℚ ℚ) else ⊥)
        rw [if_pos (Or.inr hy)]
        exact Submodule.mem_top
    · rw [show s t x y = 0 from if_neg h, zero_smul]
      exact (V y).zero_mem
  let sm (t : Bool) (x y : GridLattice 1) : ModuleCat.of ℚ (V x) ⟶ ModuleCat.of ℚ (V y) :=
    ModuleCat.ofHom (LinearMap.codRestrict (V y) (s t x y • (V x).subtype) (hs_mem t))
  have hmul (t : Bool) {x y z : GridLattice 1} (hxy : x ≤ y) (hyz : y ≤ z) :
      s t x z = s t y z * s t x y := by
    have hp : E t (d x) (d z) ↔ E t (d x) (d y) ∧ E t (d y) (d z) := by
      have h₁ := d.monotone hxy
      have h₂ := d.monotone hyz
      dsimp only [E]
      constructor
      · rintro (he | ⟨ht, hx, hz⟩)
        · exact ⟨Or.inl (by omega), Or.inl (by omega)⟩
        · by_cases hy : d y = 0
          · exact ⟨Or.inl (hx.trans hy.symm), Or.inr ⟨ht, hy, hz⟩⟩
          · exact ⟨Or.inr ⟨ht, hx, by omega⟩, Or.inl (by omega)⟩
      · rintro ⟨h, h'⟩
        rcases h with he | ⟨ht, hx, hy⟩
        · simpa only [he] using h'
        · exact Or.inr ⟨ht, hx, by rcases h' with he | ⟨_, h, _⟩ <;> omega⟩
    by_cases hx : E t (d x) (d y) <;> by_cases hy : E t (d y) (d z) <;> simp [s, hp, hx, hy]
  let X (t : Bool) : PMod (GridLattice 1) ℚ :=
    { obj := fun x => ModuleCat.of ℚ (V x)
      map := fun {x y} _ => sm t x y
      map_id := by
        intro x
        apply ModuleCat.hom_ext
        ext a
        change s t x x • a.val = a.val
        simp [s, E]
      map_comp := by
        intro x y z f g
        apply ModuleCat.hom_ext
        ext a
        change s t x z • a.val = s t y z • (s t x y • a.val)
        rw [hmul t f.le g.le, smul_smul] }
  have hz (x : GridLattice 1) (h0 : d x ≠ 0) (h1 : d x ≠ 1) : IsZero (ModuleCat.of ℚ (V x)) := by
    have hh : V x = ⊥ := if_neg (by simp [h0, h1])
    haveI : Subsingleton (V x) := by rw [hh]; infer_instance
    exact ModuleCat.isZero_of_subsingleton _
  have hf (x : GridLattice 1) : Module.Finite ℚ (V x) :=
    Module.Finite.of_injective (V x).subtype Subtype.val_injective
  have hp (t : Bool) : finitelyPresentedOver (X t) := glue_fp_two_fibers d hf hz
  let N := onSet (X false) U
  let du : U ≃o ℤ :=
    { toFun := fun x => d x.val
      invFun := fun z => ⟨d.symm z, Set.mem_univ _⟩
      left_inv := fun x => Subtype.ext (d.symm_apply_apply x.val)
      right_inv := d.apply_symm_apply
      map_rel_iff' := d.le_iff_le }
  have hN : finitelyPresentedOver N := glue_fp_two_fibers du (fun x => hf x.val) (fun x => hz x.val)
  have agree (T : Set (GridLattice 1)) (ho : ∀ x y, x ∈ T → y ∈ T → ¬(d x = 0 ∧ d y = 1)) :
      onSet (X true) T = onSet (X false) T := by
    have hobj (x : T) : (onSet (X true) T).obj x = (onSet (X false) T).obj x := rfl
    refine CategoryTheory.Functor.ext hobj (fun x y f => ?_)
    have hm : sm true x.val y.val = sm false x.val y.val := by
      apply ModuleCat.hom_ext
      ext a
      change s true x.val y.val • a.val = s false x.val y.val • a.val
      simp [s, E, ho x.val y.val x.property y.property]
    exact (conj_eqToHom_iff_heq _ _ (hobj x) (hobj y)).mpr (heq_of_eq hm)
  have hSi : S.carrier ⊆ U := Set.subset_univ _
  have hext : onSet (X true) S.carrierᶜ = onSet (X false) S.carrierᶜ :=
    agree _ (fun x y hx hy h => hx ((hs x).mpr h.1))
  have hint : onSet (X true) S.carrier = onSet (X false) S.carrier :=
    agree _ (fun x y hx hy h => by have hh := (hs y).mp hy; omega)
  refine ⟨S, U, Set.subset_univ _, X false, X true, X false, N, ⟨hSi, hint, rfl⟩, rfl,
    hext, rfl, hp false, hN, hp true, hp false, ?_⟩
  rintro ⟨q⟩
  let x := d.symm 0
  let y := d.symm 1
  have hx : d x = 0 := d.apply_symm_apply _
  have hy : d y = 1 := d.apply_symm_apply _
  have hxy : x ≤ y := d.le_iff_le.mp (by rw [hx, hy]; decide)
  let f := homOfLE hxy
  have hne : x ≠ y := fun h => by have hd := congrArg d h; omega
  have hmap : (X false).map f = 0 := by
    apply ModuleCat.hom_ext
    ext a
    change s false x y • a.val = 0
    simp [s, E, hx, hy, hne, show d x ≠ d y by omega]
  let a : (X true).obj x := ⟨1, by
    change (1 : ℚ) ∈ (if d x = 0 ∨ d x = 1 then (⊤ : Submodule ℚ ℚ) else ⊥)
    rw [if_pos (Or.inl hx)]
    exact Submodule.mem_top⟩
  have h := q.hom.naturality f
  rw [hmap, comp_zero] at h
  have hi : Function.Injective (q.hom.app y).hom :=
    ((ConcreteCategory.isIso_iff_bijective (q.hom.app y)).mp inferInstance).1
  have hz' : (q.hom.app y).hom (((X true).map f).hom a) = (q.hom.app y).hom 0 := by
    rw [map_zero]
    exact congrArg (fun m : (X true).obj x ⟶ (X false).obj y => m.hom a) h
  have h1 : s true x y • (1 : ℚ) = 0 := congrArg (fun z => z.val) (hi hz')
  norm_num [s, E, hx, hy] at h1

end P2211_15306
