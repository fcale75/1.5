import ACSP.DirectImageFiber

/-! # Only classes obtained from a morphism out of the complementary line

A theta lift over the complementary factor takes such a class to
another one by postcomposition. Restriction needs a single proportionality
constant on these products. It does not require generation of the direct
image sheaf or of its first cohomology by them. -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
variable {X : Scheme.{0}} {o : X} {s : X ⟶ X} {k : Type} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {M P Q : X.Modules} {D : Atlas X s o}
    (B : BasisAtZero p M D)

variable [CharP k 2] {Z : Type} [AddCommGroup Z] [Module k Z]
    (edge : firstCohomology p D P →ₗ[k] Z)

def productClasses (M : X.Modules) (edge : firstCohomology p D P →ₗ[k] Z) : Set Z :=
  {w | ∃ (μ : M ⟶ P) (z : firstCohomology p D M), edge (firstMap p D μ z) = w}

theorem productClasses_stable (M : X.Modules) (a : P ⟶ P) [IsIso a]
    (g : Z ≃ₗ[k] Z) (act : ∀ y, g (edge y) = edge (firstMap p D a y)) (w : Z) :
    g w ∈ productClasses M edge ↔ w ∈ productClasses M edge := by
  constructor
  · rintro ⟨μ,z,h⟩
    refine ⟨μ ≫ inv a,z,g.injective ?_⟩
    rw [act,firstMap_comp,Category.assoc,IsIso.inv_hom_id,Category.comp_id,h]
  rintro ⟨μ,z,rfl⟩
  exact ⟨μ ≫ a,z,by rw [act,firstMap_comp]⟩

theorem translated_product [AlgebraicGeometry.IsIntegral X] [UniversallyClosed p]
    (line : LineBundle M) (a : P ⟶ P) (f g : P ⟶ M)
    (h : ∀ u, rowAtOrigin B f (onSections p a _ u) = 0 ↔ rowAtOrigin B g u = 0) :
    ∃ c : kˣ, ∀ (μ : M ⟶ P) (z : firstCohomology p D M),
      firstMap p D f (firstMap p D a (firstMap p D μ z)) =
        c.val • firstMap p D g (firstMap p D μ z) := by
  obtain ⟨c,hc⟩ := ACSP.Arithmetic.HamiltonSplit.equal_vanishing
    (rowAtOrigin B (a ≫ f)) (rowAtOrigin B g) h
  refine ⟨c,fun μ z => ?_⟩
  rw [firstMap_comp p D a f,firstMap_value B line,firstMap_value B line,← mul_smul]
  exact congrArg (fun d : k => d • z) (hc (onSections p μ _ B.τ))

end
end ACSP.Inversion.ProjectivePair.Cech
