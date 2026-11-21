import P2505_13412.StringWordCore

open CategoryTheory CategoryTheory.Limits
open scoped Classical

noncomputable section

namespace P2505_13412.BoundQuiver

variable {Q : BoundQuiver} {k : Type} [Field k]

abbrev Classification (M : Q.Rep k) : Prop :=
  ∃ (I : Type) (D : I → AtomicRep Q k), Nonempty (Iso M (sum fun i => (D i).rep))

structure AtomicAssembly (M : Q.Rep k) where
  Index : Type
  atom : Index → AtomicRep Q k
  hom : (i : Index) → Map (atom i).rep M
  injective : ∀ i v, Function.Injective ((hom i).app v).hom
  independent : ∀ v, iSupIndep fun i => LinearMap.range ((hom i).app v).hom
  spans : ∀ v, (⨆ i, LinearMap.range ((hom i).app v).hom) = ⊤

namespace AtomicAssembly

variable {M : Q.Rep k}

private def sumMap (A : AtomicAssembly M) : Map (sum fun i => (A.atom i).rep) M where
  app v := Sigma.desc fun i => (A.hom i).app v
  comm a := by
    let Z (v : Q.Vertex) := fun i => (A.atom i).rep.obj v
    apply Sigma.hom_ext
    intro i
    change Sigma.ι (Z (Q.source a)) i ≫
      (Sigma.desc (fun j => (A.atom j).rep.map a ≫ Sigma.ι (Z (Q.target a)) j) ≫
        Sigma.desc (fun j => (A.hom j).app (Q.target a))) =
      Sigma.ι (Z (Q.source a)) i ≫
        (Sigma.desc (fun j => (A.hom j).app (Q.source a)) ≫ M.map a)
    rw [Sigma.ι_comp_desc_assoc, Category.assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc]
    exact (A.hom i).comm a

private theorem sumMap_isIso (A : AtomicAssembly M) (v : Q.Vertex) : IsIso (A.sumMap.app v) := by
  let Z := fun i => (A.atom i).rep.obj v
  let L := fun i => ((A.hom i).app v).hom
  let P := fun i => LinearMap.range (L i)
  let E : (Π₀ i, Z i) ≃ₗ[k] M.obj v :=
    (DFinsupp.mapRange.linearEquiv fun i => LinearEquiv.ofInjective (L i) (A.injective i v)).trans
      ((A.independent v).linearEquiv (A.spans v))
  let F := ModuleCat.coprodIsoDirectSum Z ≪≫ E.toModuleIso
  have h (i : A.Index) (x : Z i) : E (DFinsupp.single i x) = L i x := by
    change DFinsupp.lsum k (fun j => (P j).subtype)
      (DFinsupp.mapRange (fun j => LinearEquiv.ofInjective (L j) (A.injective j v))
        (fun j => map_zero (LinearEquiv.ofInjective (L j) (A.injective j v))) (DFinsupp.single i x)) = L i x
    rw [DFinsupp.mapRange_single, DFinsupp.lsum_single]
    rfl
  have he : A.sumMap.app v = F.hom := by
    apply Sigma.hom_ext
    intro i
    change Sigma.ι Z i ≫ Sigma.desc (fun j => (A.hom j).app v) =
      Sigma.ι Z i ≫ ((ModuleCat.coprodIsoDirectSum Z).hom ≫ E.toModuleIso.hom)
    rw [Sigma.ι_comp_desc, ← Category.assoc, ModuleCat.ι_coprodIsoDirectSum_hom]
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun x => (h i x).symm
  rw [he]
  exact CategoryTheory.Iso.isIso_hom F

theorem classifies (A : AtomicAssembly M) : Classification M := by
  let F := A.sumMap
  let inst (v : Q.Vertex) : IsIso (F.app v) := A.sumMap_isIso v
  refine ⟨A.Index, A.atom, ⟨⟨⟨fun v => inv (F.app v), ?_⟩, fun v => inferInstance⟩⟩⟩
  intro a
  apply (cancel_mono (F.app (Q.target a))).mp
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rw [F.comm a, IsIso.inv_hom_id_assoc]

end AtomicAssembly

end P2505_13412.BoundQuiver
