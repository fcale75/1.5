import ACSP.DihedralAdeleTrace

/-! # On a single factor of degree one, trace is the identity -/
namespace ACSP.Arithmetic.Dihedral
open NumberField IsDedekindDomain Topology Hermitian
open scoped NumberField.AdeleRing TensorProduct Classical
noncomputable section
open Picard.Sim.Away.Quadratic Picard.Sim.Away.Local
variable {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F))
local notation "S" => 𝔸ᶠ[ℚ]
local notation "A" => 𝔸ᶠ[F]
local notation "b" => integralBasis F
local notation "j" => algebraMap F 𝔸ᶠ[F]
local notation "w" => v.under (𝓞 ℚ)
set_option maxHeartbeats 1200000

theorem trace_single (onto : Function.Surjective (liftScalar v)) (x : A)
    (supp : ∀ q, q ≠ v → x q = 0) :
    liftScalar v (extendScalar (Algebra.trace ℚ F) x (w)) = x v := by
  have key (y : F) (l : F →ₗ[ℚ] ℚ) :
      liftScalar v (evalAt (w) (extendScalar l (x * (j) y))) =
        evalAt v (adelicScalar F (extendScalar l x) * (j) y) := by
    obtain ⟨t,ht⟩ := onto ((j) y v)
    let s : S := RestrictedProduct.single (fun p : HeightOneSpectrum (𝓞 ℚ) =>
      p.adicCompletionIntegers ℚ) (w) t
    have e : liftScalar v (s (w)) = (j) y v := by
      rw [show s (w) = t from RestrictedProduct.single_eq_same _ _ _]
      exact ht
    have h : x * (j) y = adelicScalar F s * x := by
      apply FiniteAdeleRing.ext
      intro q
      change x q * (j) y q = liftScalar q (s (q.under (𝓞 ℚ))) * x q
      by_cases eq : q = v
      · subst q; rw [e,mul_comm]
      rw [supp _ eq,zero_mul,mul_zero]
    rw [h,extendScalar_linear]
    change liftScalar v (s (w) * extendScalar l x (w)) = liftScalar v (extendScalar l x (w)) * (j) y v
    rw [map_mul,e,mul_comm]
  change liftScalar v (evalAt (w) (extendScalar (Algebra.trace ℚ F) x)) = evalAt v x
  rw [trace_adele,map_sum,map_sum]
  simp_rw [key]
  rw [← map_sum,expand_adele]

end
end ACSP.Arithmetic.Dihedral
