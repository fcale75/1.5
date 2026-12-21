import ACSP.IntegralAdeleApproximation
import ACSP.AdelicDenominator

/-! # Coordinates in a global integral basis -/
namespace ACSP.Picard.Sim.Away.Quadratic
open NumberField IsDedekindDomain Geometric Local Topology Filter
open scoped NumberField.AdeleRing TensorProduct Classical
noncomputable section
variable {F : Type} [Field F] [NumberField F]
local notation "S" => 𝔸ᶠ[ℚ]
local notation "A" => 𝔸ᶠ[F]
local notation "P" => HeightOneSpectrum (𝓞 ℚ)
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "T" => 𝔸ᶠ[ℚ] ⊗[ℚ] F
attribute [local instance] hausdorff
set_option maxHeartbeats 1100000

open HeightOneSpectrum Arithmetic.Principal FiniteIdeles
attribute [local instance] Hermitian.PrimeTopology.field Hermitian.PrimeTopology.charZero
local notation "O" => 𝓞 F
local notation "ι" => algebraMap (𝓞 F) F
local notation "j" => algebraMap F 𝔸ᶠ[F]
open Module
local notation "B" => integralAdeles F
local notation "J" => Module.Free.ChooseBasisIndex ℤ (𝓞 F)
local notation "R" => RingOfIntegers.basis F
local notation "b" => integralBasis F
local notation "C" => (Module.Free.ChooseBasisIndex ℤ (𝓞 F)) → 𝔸ᶠ[ℚ]
local notation "φ" => adelicScalar F

def basisSum (F : Type) [Field F] [NumberField F] :
    (Free.ChooseBasisIndex ℤ (𝓞 F) → (S)) →+ 𝔸ᶠ[F] where
  toFun x := ∑ l, adelicScalar F (x l) * algebraMap F 𝔸ᶠ[F] (integralBasis F l)
  map_zero' := by simp
  map_add' x y := by simp [add_mul,Finset.sum_add_distrib]

theorem basisSum_continuous : Continuous (basisSum F) :=
  continuous_finsetSum _ fun l _ =>
    ((adelicScalar_continuous F).comp (continuous_apply l)).mul continuous_const

theorem basisSum_mul (r : S) (x : C) :
    basisSum F (fun l => r * x l) = φ r * basisSum F x := by
  simp [basisSum,Finset.mul_sum,mul_assoc]

theorem basisSum_integer (z : O) :
    basisSum F (fun l => (((R).repr z l : ℤ) : S)) = (j) ((ι) z) := by
  change (∑ l, φ ((((R).repr z l : ℤ) : S)) * (j) ((b) l)) = _
  conv_rhs => rw [← (R).sum_repr z,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [map_intCast,integralBasis_apply,zsmul_eq_mul,map_mul,map_intCast,map_mul,map_intCast]

theorem basisSum_integral (x : C) (hx : ∀ l, x l ∈ integralAdeles ℚ) :
    basisSum F x ∈ B := by
  change (∑ l, φ (x l) * (j) ((b) l)) ∈ B
  apply Subring.sum_mem
  intro l _
  apply mul_mem
  · exact fun w => liftScalar_integral w (hx l (w.under (𝓞 ℚ)))
  rw [integralBasis_apply]
  exact fun w => coe_algebraMap_mem (𝓞 F) F w _

theorem adelicScalar_recip (n : ℕ+) : φ (recipNat ℚ n) = recipNat F n := by
  calc
    _ = φ (recipNat ℚ n) * ((n.val:A) * recipNat F n) := by
      rw [mul_comm (n.val:A),recipNat_cancel,mul_one]
    _ = _ := by rw [← mul_assoc,← map_natCast (φ),← map_mul,recipNat_cancel,map_one,one_mul]

theorem basisSum_mod (n : ℕ+) (x : C) (hx : ∀ l, x l ∈ integralAdeles ℚ) :
    ∃ z : O, (∀ l, recipNat ℚ n * ((((R).repr z l : ℤ) : S) - x l) ∈ integralAdeles ℚ) ∧
      recipNat F n * ((j) ((ι) z) - basisSum F x) ∈ B := by
  choose y hy using fun l => integral_approx_mod (x l) (hx l) n
  let z := (R).equivFun.symm (fun l => Rat.ringOfIntegersEquiv (y l))
  have he (l : J) : (R).repr z l = Rat.ringOfIntegersEquiv (y l) :=
    congrFun ((R).equivFun.apply_symm_apply _) l
  have h (l : J) : recipNat ℚ n * ((((R).repr z l : ℤ) : S) - x l) ∈ integralAdeles ℚ := by
    rw [he,← map_intCast (algebraMap ℚ (S)),Rat.ringOfIntegersEquiv_apply_coe]
    exact hy l
  refine ⟨z,h,?_⟩
  rw [← basisSum_integer,← map_sub,← adelicScalar_recip,← basisSum_mul]
  exact basisSum_integral _ h

end
end ACSP.Picard.Sim.Away.Quadratic

