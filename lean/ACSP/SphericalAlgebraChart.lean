import ACSP.SphericalAlgebra
import ACSP.NormalizedSatakePolynomial

/-! # Spherical polynomials from algebra splittings and the positive square root -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel Picard Depth ClassSet
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
open Module SplitUnitary Sp.Line HamiltonSplit
open scoped Quaternion NumberField.AdeleRing
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {P : LocalGroups.LocalNorms (F := F) L} {J : LocalAlgebras B P}
    {r v : HeightOneSpectrum (𝓞 F)}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
local notation "Dᵥ" => B.completed v
local notation "Kᵣ" => r.adicCompletion F
local notation "Dᵣ" => B.completed r
open LocalGroups Hecke HeightOneSpectrum
namespace FiniteIsometries
open SplitReduction
set_option maxHeartbeats 2400000

open Weil
variable (J : LocalAlgebras B P)

theorem norm_chart_det (δ : B.completed v ≃ₐ[v.adicCompletion F] Two (v.adicCompletion F))
    (adj : ∀ x, δ (star x) = adjugate (δ x)) (g : L.G v) :
    P.norms.n v g = GeneralLinearGroup.det (chart J δ g) := by
  have eq := congrArg δ (J.norm v g)
  rw [AlgEquiv.commutes,map_mul,adj,mul_adjugate,Algebra.algebraMap_eq_smul_one] at eq
  apply Units.ext
  rw [GeneralLinearGroup.val_det_apply]
  change _ = (δ (J.model v g).val).det
  simpa only [Matrix.smul_apply,Matrix.one_apply,ite_true,smul_eq_mul,mul_one]
    using congrArg (fun m : Two Kᵥ => m 0 0) eq

def algebraChart (δ : B.completed v ≃ₐ[v.adicCompletion F] Two (v.adicCompletion F))
    (adj : ∀ x, δ (star x) = adjugate (δ x))
    (lev : ∀ g, g ∈ L.K v ↔ integralGL (v.adicCompletionIntegers F).toSubring (chart J δ g)) :
    Standard L v (P.norms.n v) where
  chart := (chart J δ).symm
  integral g := by rw [lev,ContinuousMulEquiv.apply_symm_apply]
  det g := by rw [norm_chart_det J δ adj,ContinuousMulEquiv.apply_symm_apply]

theorem positive_half (v : Pl) :
    ∃ s : ℂˣ, s.val = (Real.sqrt (v.asIdeal.absNorm : ℝ) : ℂ) ∧
      s.val ^ 2 = (v.asIdeal.absNorm : ℂ) := by
  have ne := mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot
  have sq : (Real.sqrt (v.asIdeal.absNorm : ℝ) : ℂ)^2 = (v.asIdeal.absNorm : ℂ) := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by positivity),Complex.ofReal_natCast]
  have nz : (Real.sqrt (v.asIdeal.absNorm : ℝ) : ℂ) ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : 2 ≠ 0)] at sq
    exact ne (Nat.cast_eq_zero.mp sq.symm)
  exact ⟨Units.mk0 _ nz,rfl,sq⟩

end FiniteIsometries
end
end ACSP.Arithmetic
