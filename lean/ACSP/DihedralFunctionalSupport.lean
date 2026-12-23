import ACSP.DihedralFunctional

/-! # An adelic linear functional at a rational prime uses only places above it -/
namespace ACSP.Arithmetic.Dihedral
open NumberField IsDedekindDomain Topology Hermitian Hermitian.QuaternionModel
open scoped NumberField.AdeleRing TensorProduct
noncomputable section

open Picard.Sim.Away.Quadratic Picard.Sim.Away.Local
open scoped Classical
variable {F I J : Type} [Field F] [NumberField F]
local notation "S" => 𝔸ᶠ[ℚ]
local notation "P" => HeightOneSpectrum (𝓞 ℚ)
local notation "O" => fun u : P => HeightOneSpectrum.adicCompletionIntegers ℚ u
set_option maxHeartbeats 1100000

theorem extendScalar_linear (l : F →ₗ[ℚ] ℚ) (s : S) (x : 𝔸ᶠ[F]) :
    extendScalar l (adelicScalar F s * x) = s * extendScalar l x := by
  have h : adelicScalar F s = naturalAdelicBase.equiv (s ⊗ₜ[ℚ] (1:F)) :=
    FiniteAdeleRing.ext F fun v => (naturalAdelicBase.left s v).symm
  change adelicFunctional l (naturalAdelicBase.equiv.symm _) =
    s * adelicFunctional l (naturalAdelicBase.equiv.symm x)
  rw [h,map_mul,RingEquiv.symm_apply_apply]
  have h' := (adelicFunctional l).map_smul s (naturalAdelicBase.equiv.symm x)
  rw [Algebra.smul_def,smul_eq_mul] at h'
  exact h'

theorem extendScalar_local (l : F →ₗ[ℚ] ℚ) (u : P) (x y : 𝔸ᶠ[F])
    (eq : ∀ v : HeightOneSpectrum (𝓞 F), v.under (𝓞 ℚ) = u → x v = y v) :
    extendScalar l x u = extendScalar l y u := by
  let s : S := RestrictedProduct.single (O) u 1
  have e : adelicScalar F s * x = adelicScalar F s * y := by
    apply FiniteAdeleRing.ext
    intro v
    change liftScalar v (s (v.under (𝓞 ℚ))) * x v = liftScalar v (s (v.under (𝓞 ℚ))) * y v
    by_cases hu : v.under (𝓞 ℚ) = u
    · rw [eq v hu]
    have hz : s (v.under (𝓞 ℚ)) = 0 := RestrictedProduct.single_eq_of_ne (O) _ hu
    rw [hz,map_zero,zero_mul,zero_mul]
  have h := congrArg (extendScalar l) e
  rw [extendScalar_linear,extendScalar_linear] at h
  have t := congrArg (evalAt u) h
  change s u * extendScalar l x u = s u * extendScalar l y u at t
  have one : s u = 1 := RestrictedProduct.single_eq_same (O) u _
  rwa [one,one_mul,one_mul] at t

variable [Fintype I] [DecidableEq I]

theorem extendEntries_local (L : (I → F) →+ (J → ℚ)) (u : P) (x y : I → 𝔸ᶠ[F])
    (eq : ∀ v : HeightOneSpectrum (𝓞 F), v.under (𝓞 ℚ) = u → ∀ i, x i v = y i v) (j : J) :
    extendEntries L x j u = extendEntries L y j u := by
  change evalAt u (extendEntries L x j) = evalAt u (extendEntries L y j)
  rw [extendEntries,extendEntries,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => extendScalar_local _ u _ _ (fun v h => eq v h i)

end
end ACSP.Arithmetic.Dihedral
