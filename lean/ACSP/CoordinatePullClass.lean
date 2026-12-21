import ACSP.CoordinateTranslate
import ACSP.OddSymmetricPull

/-! # Pulling a coordinate class back along the quotient map -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory MonObj Scheme.Modules OddCohomology
noncomputable section
variable {k H K P : Type} [Field k] [AddCommGroup H] [AddCommGroup K] [AddCommGroup P]
    {A Y C : Over (Spec (CommRingCat.of k))} [GrpObj Y] [GrpObj C]
    {E : H → A.left.Modules} {R : K → C.left.Modules} {L : P → Y.left.Modules}
    (π₀ : Y ⟶ A) (r : A ⟶ C) (pr : Y ⟶ C) [IsMonHom pr]
    (pull : H →+ P) (incl : K →+ P)
    (classes : ∀ b, (pullback π₀.left).obj (E b) ≅ L (pull b))
    (projClass : ∀ a, Nonempty ((pullback pr.left).obj (R a) ≅ L (incl a)))
    (faithful : ∀ x y, Nonempty (L x ≅ L y) → x = y)
set_option maxHeartbeats 1200000

include classes projClass faithful in
theorem coordinate_pull_class {a : K} {b : H} {d : ℕ}
    (eq : π₀ ≫ r = ((𝟙 Y)^d) ≫ pr)
    (i : (pullback r.left).obj (R a) ≅ E b)
    (power : Nonempty ((pullback ((𝟙 C)^d).left).obj (R a) ≅ R (d^2 • a))) :
    pull b = d^2 • incl a := by
  have sq : π₀.left ≫ r.left = pr.left ≫ ((𝟙 C)^d).left := by
    have e : π₀ ≫ r = pr ≫ (𝟙 C)^d := by
      rw [eq,pow_comp,comp_pow,Category.id_comp,Category.comp_id]
    exact congrArg Over.Hom.left e
  rw [← map_nsmul]
  apply faithful
  exact ⟨(classes b).symm ≪≫ (pullback π₀.left).mapIso i.symm ≪≫
    (pullbackComp π₀.left r.left).app _ ≪≫ (pullbackCongr sq).app _ ≪≫
    (pullbackComp pr.left ((𝟙 C)^d).left).symm.app _ ≪≫
    (pullback pr.left).mapIso power.some ≪≫ (projClass _).some⟩

end
end ACSP.Inversion.ProjectivePair.Cech
