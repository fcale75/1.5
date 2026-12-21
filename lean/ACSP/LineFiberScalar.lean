import ACSP.NormalizeSymmetry
import ACSP.CechFactorClass

/-! # Determining an endomorphism of a line bundle at one rational point -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
variable {X : Scheme.{0}} {o : X} {s : X ⟶ X} {k : Type} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {M P Q : X.Modules} {D : Atlas X s o}
    (B : BasisAtZero p M D)

theorem frame_value : fiber B B.τ = 1 := by
  have eq := fiber_scale B 1
  rwa [show scale p M D 1 B.τ = B.τ by rw [scale,map_one,one_smul],map_one] at eq

theorem line_fiber_scalar [AlgebraicGeometry.IsIntegral X] [UniversallyClosed p]
    (line : LineBundle M) (f : M ⟶ M) :
    f = scalarMap p M (fiber B (onSections p f (region D {o}) B.τ)) := by
  obtain ⟨a,ha⟩ := line.scalar f
  obtain ⟨c,hc⟩ := global_constant B.rat a
  have eq : f = scalarMap p M c := by
    ext U x
    rw [ha,hc]
    rfl
  rw [eq,scalarMap_apply,map_smul,frame_value,smul_eq_mul,mul_one]

variable [CharP k 2]

theorem firstMap_comp (p : X ⟶ Spec (CommRingCat.of k)) (D : Atlas X s o)
    (f : M ⟶ P) (g : P ⟶ Q) (x : firstCohomology p D M) :
    firstMap p D g (firstMap p D f x) = firstMap p D (f ≫ g) x := by
  obtain ⟨z,rfl⟩ := (delta p D M).range.mkQ_surjective x
  rfl

theorem firstMap_scalar (a : k) (x : firstCohomology p D M) :
    firstMap p D (scalarMap p M a) x = a • x := by
  obtain ⟨z,rfl⟩ := (delta p D M).range.mkQ_surjective x
  rw [← map_smul]
  change (delta p D M).range.mkQ (onCycles p D (scalarMap p M a) z) = _
  rfl

theorem firstMap_value [AlgebraicGeometry.IsIntegral X] [UniversallyClosed p]
    (line : LineBundle M) (f : M ⟶ P) (g : P ⟶ M) (x : firstCohomology p D M) :
    firstMap p D g (firstMap p D f x) =
    fiber B (onSections p g (region D {o}) (onSections p f _ B.τ)) • x := by
  rw [firstMap_comp,line_fiber_scalar B line (f ≫ g),firstMap_scalar]
  rfl

end
end ACSP.Inversion.ProjectivePair.Cech
