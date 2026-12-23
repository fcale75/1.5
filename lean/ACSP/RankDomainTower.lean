import ACSP.FiniteFlatDegree
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.LinearAlgebra.Dimension.Localization

/-! # Multiplicativity of the local ranks in a tower of domains -/
namespace ACSP.FiniteDegree
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
open scoped Classical
set_option maxHeartbeats 2300000
variable {X Y Z T : Scheme.{0}}

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B]

theorem rank_domain [IsDomain R] (M : Type) [AddCommGroup M] [Module R M]
    (p : PrimeSpectrum R) : Module.rankAtStalk M p = Module.finrank R M := by
  have h := p.asIdeal.primeCompl_le_nonZeroDivisors
  unfold Module.rankAtStalk
  rw [IsLocalization.finrank_eq (Localization.AtPrime p.asIdeal) _ h]
  exact IsLocalizedModule.finrank_eq _ (LocalizedModule.mkLinearMap p.asIdeal.primeCompl M) h

theorem rank_tower [IsDomain R] [IsDomain A] [IsDomain B]
    (u : R →+* A) (v : A →+* B) (inj : Function.Injective v)
    (p : PrimeSpectrum R) (q : PrimeSpectrum A) :
    (v.comp u).finrank p = v.finrank q * u.finrank p := by
  let := u.toAlgebra
  let := v.toAlgebra
  let := (v.comp u).toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' rfl
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr inj
  change Module.rankAtStalk B p = Module.rankAtStalk B q * Module.rankAtStalk A p
  rw [rank_domain,rank_domain,rank_domain,mul_comm,Module.finrank_mul_finrank']

end
end ACSP.FiniteDegree
