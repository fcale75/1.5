import ACSP.PicardCubePowers
import ACSP.OddCubeTranslations
import ACSP.GroupSchemeOrigin

/-! # Pulling the full symmetric bundle back by multiplication -/
namespace ACSP.Inversion.ProjectivePair.Cech.OddCohomology
open AlgebraicGeometry CategoryTheory MonObj
noncomputable section
variable {k H : Type} [Field k] [AddCommGroup H]
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X] [IsCommMonObj X]
    {E : H → X.left.Modules} {a : H} (V : PicardValues (X := X) (E a) H)
    (faithful : ∀ b c, Nonempty (E b ≅ E c) → b = c)
    (values : ∀ f : X ⟶ X, Nonempty ((Scheme.Modules.pullback f.left).obj (E a) ≅ E (V.value f)))
    (symm : Nonempty ((Scheme.Modules.pullback (inverseMap X)).obj (E a) ≅ E a))
set_option maxHeartbeats 1400000

include faithful values symm in
theorem PicardValues.symmetric_class (n : ℕ) :
    V.value ((𝟙 X)^n) = n^2 • a := by
  have idv : V.value (𝟙 X) = a :=
    faithful _ _ ⟨(values (𝟙 X)).some.symm ≪≫ (Scheme.Modules.pullbackId X.left).app (E a)⟩
  have neg : V.value (𝟙 X)⁻¹ = a :=
    faithful _ _ ⟨(values (𝟙 X)⁻¹).some.symm ≪≫ symm.some⟩
  rw [V.law.symmetric_power (𝟙 X) (neg.trans idv.symm),idv]

include faithful values symm in
theorem PicardValues.symmetric_pull (n : ℕ) :
    Nonempty ((Scheme.Modules.pullback ((𝟙 X)^n).left).obj (E a) ≅ E (n^2 • a)) := by
  have t := values ((𝟙 X)^n)
  rw [V.symmetric_class faithful values symm n] at t
  exact t


end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology
