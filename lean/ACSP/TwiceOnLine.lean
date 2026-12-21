import ACSP.LineBundleEndomorphisms
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

/-! # Applying a symmetry twice gives a scalar endomorphism of a line bundle -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped TensorProduct
noncomputable section
variable {X : Scheme.{0}} {L M N : X.Modules} {U V W : X.Opens}
variable {s : X ⟶ X} {k : Type} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)}
    {e : Spec (CommRingCat.of k) ⟶ X}
    (α : L ⟶ (Scheme.Modules.pushforward s).obj L)
    (inv : s ≫ s = 𝟙 X)

theorem twice_ring (inv : s ≫ s = 𝟙 X) (U : X.Opens) :
    s.app U ≫ s.appLE (s ⁻¹ᵁ U) U (twiceLE inv U) = 𝟙 _ := by
  have step (f : X ⟶ X) (eq : f = 𝟙 X) (a : U ≤ f ⁻¹ᵁ U) :
      f.appLE U U a = 𝟙 _ := by
    subst f
    erw [Scheme.Hom.appLE,Scheme.Hom.id_app,Category.id_comp]
    exact X.presheaf.map_id _
  exact (Scheme.Hom.comp_appLE s s U U (twiceLE inv U)).symm.trans
    (step _ inv (twiceLE inv U))

def twiceLinear (U : X.Opens) : Γ(L,U) →ₗ[Γ(X,U)] Γ(L,U) where
  toFun x := pullSection α (twiceLE inv U) (α.app U x)
  map_add' := by intro x y; erw [map_add,map_add]
  map_smul' := by
    intro c x
    have eq : s.appLE _ U (twiceLE inv U) (s.app U c) = c :=
      congrArg (fun g : Γ(X,U) ⟶ Γ(X,U) => g c) (twice_ring inv U)
    rw [α.app_smul]
    change pullSection α (twiceLE inv U)
      (s.app U c • (show Γ(L,s ⁻¹ᵁ U) from α.app U x)) = c • _
    erw [pull_smul,eq]

def twiceMap : L ⟶ L :=
  show SheafOfModules.Hom L L from ⟨{
    app := fun U => ModuleCat.ofHom (twiceLinear α inv U.unop)
    naturality := by
      intro U V i
      ext x
      exact (SectionProduct.twice_res α inv (leOfHom i.unop) x).symm }⟩

theorem twice_injective [IsIso α] (U : X.Opens) :
    Function.Injective ((twiceMap α inv).app U) := by
  have eq : U = s ⁻¹ᵁ (s ⁻¹ᵁ U) := by
    refine le_antisymm (twiceLE inv U) ?_
    intro z hz
    change s (s z) ∈ U at hz
    rwa [← Scheme.Hom.comp_apply,inv] at hz
  have : IsIso (homOfLE (twiceLE inv U)) := by
    exact (show IsIso (eqToHom eq) from inferInstance)
  exact (ConcreteCategory.bijective_of_isIso (L.presheaf.map (homOfLE (twiceLE inv U)).op)).injective.comp
    ((ConcreteCategory.bijective_of_isIso (α.app (s ⁻¹ᵁ U))).injective.comp
      (ConcreteCategory.bijective_of_isIso (α.app U)).injective)

theorem global_constant [AlgebraicGeometry.IsIntegral X] [UniversallyClosed p]
    (rat : e ≫ p = 𝟙 _) (x : Γ(X,⊤)) : ∃ c : k, ∀ U : X.Opens,
    X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op x = scalars p U c := by
  let := (isField_of_universallyClosed k p).toField
  let j := (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ p.appTop
  let t := e.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of k)).hom
  have eq : j ≫ t = 𝟙 _ := by
    unfold j t
    rw [Category.assoc,← Category.assoc p.appTop,← Scheme.Hom.comp_appTop,rat,
      Scheme.Hom.id_appTop,Category.id_comp,Iso.inv_hom_id]
  have h : x = j.hom (t.hom x) := by
    apply t.hom.injective
    exact (congrArg (fun g : CommRingCat.of k ⟶ CommRingCat.of k => g.hom (t.hom x)) eq).symm
  exact ⟨t.hom x,fun U => congrArg (X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op) h⟩

end
end ACSP.Inversion.ProjectivePair.Cech
