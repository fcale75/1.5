import ACSP.PrimeSectionProducts

/-! # Multiplication by constants on a sheaf over k -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
variable {X : Scheme.{0}} {s : X ⟶ X} {k : Type} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (M : X.Modules)

def scalarMap (a : k) : M ⟶ M :=
  show SheafOfModules.Hom M M from ⟨{
    app := fun U => ModuleCat.ofHom ((scalars p U.unop a) •
      (LinearMap.id : Γ(M,U.unop) →ₗ[Γ(X,U.unop)] Γ(M,U.unop)))
    naturality := by
      intro U V f
      ext x
      have h : V.unop ≤ U.unop := leOfHom f.unop
      exact ((restrict p M h).map_smul a (show Γ(M,U.unop) from x)).symm }⟩

theorem scalarMap_apply (a : k) (U : X.Opens) (x : Sections p M U) :
    onSections p (scalarMap p M a) U x = a • x := rfl

theorem scalar_pull (over : s ≫ p = p) (U : X.Opens) (a : k) :
    s.app U (scalars p U a) = scalars p (s ⁻¹ᵁ U) a := by
  have e : p.appTop ≫ s.appTop = p.appTop := by rw [← Scheme.Hom.comp_appTop,over]
  have t : X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op ≫ s.app U =
      s.appTop ≫ X.presheaf.map (homOfLE le_top).op := by
    exact s.naturality (homOfLE (show U ≤ ⊤ from le_top)).op
  let b := (Scheme.ΓSpecIso (CommRingCat.of k)).inv
  have eq : (b ≫ p.appTop ≫ X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op) ≫
      s.app U = b ≫ p.appTop ≫ X.presheaf.map (homOfLE le_top).op := by
    rw [Category.assoc,Category.assoc,t,← Category.assoc p.appTop,e]
  exact congrArg (fun f : CommRingCat.of k ⟶ Γ(X,s ⁻¹ᵁ U) => f.hom a) eq

theorem scalar_equivariant (over : s ≫ p = p)
    (η : M ⟶ (Scheme.Modules.pushforward s).obj M) (a : k) :
    Equivariant (scalarMap p M a) η η := by
  apply Scheme.Modules.hom_ext
  intro U
  ext x
  change η.app U (scalars p U a • x) =
    scalars p (s ⁻¹ᵁ U) a • (show Γ(M,s ⁻¹ᵁ U) from η.app U x)
  refine (η.app_smul (scalars p U a) x).trans ?_
  rw [← scalar_pull p over]
  rfl

end
end ACSP.Inversion.ProjectivePair.Cech
