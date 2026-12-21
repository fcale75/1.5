import ACSP.PicardDualPower
import ACSP.GeometricReturn

/-! # Computing a family of dual bundles after passage to the elliptic power -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory MonObj Scheme.Modules OddCohomology
noncomputable section
variable {k G H : Type} [Field k] [AddCommGroup G] [AddCommGroup H]
    {A Y C : Over (Spec (CommRingCat.of k))} [GrpObj A] [IsCommMonObj A]
    (π₀ : Y ⟶ A) (g : A ⟶ Y) (r : Y ⟶ C)
    {E : H → A.left.Modules} (label : G →+ H) (P : G → C.left.Modules)
    (faithful : ∀ b c, Nonempty (E b ≅ E c) → b = c)
    (negative : ∀ x, Nonempty ((pullback (inverseMap A)).obj (E (label x)) ≅ E (-label x)))
    (classes : ∀ x, ∃ V : PicardValues (X := A) (E (label x)) H,
      ∀ f : A ⟶ A, Nonempty ((pullback f.left).obj (E (label x)) ≅ E (V.value f)))
set_option maxHeartbeats 1400000

/- Divide the parameter before applying the map back. This does not require
injectivity of pullback under the isogeny on the original torsion subgroup. -/
include faithful negative classes in
theorem coordinate_descent {d : ℕ} (comp : g ≫ π₀ = (𝟙 A)^d)
    (div : Function.Surjective (fun x : G => d • x))
    (up : ∀ x, Nonempty ((pullback π₀.left).obj (E (label x)) ≅
      (pullback r.left).obj (P (d • x)))) (y : G) :
    Nonempty ((pullback (g ≫ r).left).obj (P y) ≅ E (label y)) := by
  obtain ⟨x,hx⟩ := div y
  change d • x = y at hx
  obtain ⟨V,hV⟩ := classes x
  obtain ⟨t⟩ := V.dual_pull faithful hV (negative x) d
  rw [← map_nsmul,hx] at t
  obtain ⟨i⟩ := up x
  rw [hx] at i
  have eq : g.left ≫ π₀.left = ((𝟙 A)^d).left := congrArg Over.Hom.left comp
  exact ⟨(pullbackComp g.left r.left).symm.app (P y) ≪≫
    (pullback g.left).mapIso i.symm ≪≫ (pullbackComp g.left π₀.left).app _ ≪≫
    (pullbackCongr eq).app _ ≪≫ t⟩

end
end ACSP.Inversion.ProjectivePair.Cech
