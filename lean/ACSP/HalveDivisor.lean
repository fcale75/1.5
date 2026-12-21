import Mathlib.RingTheory.DedekindDomain.SelmerGroup
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Halving the divisor of an element

Mathlib's multiplicative valuation is the negative of the exponent
in the principal ideal. If every valuation is even, halve all the
exponents and form the corresponding fractional ideal.
-/
namespace ACSP.SquareClasses
open FractionalIdeal IsDedekindDomain IsLocalization Filter
open scoped nonZeroDivisors
noncomputable section

variable {R K : Type} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K]

theorem principal_count (x : Kˣ) (v : HeightOneSpectrum R) :
    count K v (toPrincipalIdeal R K x).val = -(v.valuationOfNeZero x).toAdd := by
  let a := (sec R⁰ x.val).1
  let b := (sec R⁰ x.val).2
  have h : (toPrincipalIdeal R K x).val =
      spanSingleton R⁰ (algebraMap R K (b:R))⁻¹ * ↑(Ideal.span {a} : Ideal R) := by
    rw [coe_toPrincipalIdeal,coeIdeal_span_singleton,spanSingleton_mul_spanSingleton]
    have e : mk' K a b = x.val := mk'_sec K x.val
    rw [IsFractionRing.mk'_eq_div,div_eq_mul_inv,mul_comm] at e
    rw [e]
  rw [count_well_defined K v (toPrincipalIdeal R K x).ne_zero h]
  unfold a b
  change _ = -(-_ - -_ : ℤ)
  abel

theorem ideal_root (I : (FractionalIdeal R⁰ K)ˣ)
    (even : ∀ v, Even (count K v I.val)) : ∃ J : (FractionalIdeal R⁰ K)ˣ, J^2 = I := by
  let e := fun v => count K v I.val / 2
  let f := fun v : HeightOneSpectrum R => (v.asIdeal : FractionalIdeal R⁰ K) ^ e v
  have finite : Function.HasFiniteMulSupport f := by
    have h := finite_factors I.val
    rw [eventually_cofinite] at h
    apply h.subset
    intro v hv eq
    exact hv (by simp [f,e,eq])
  let J := ∏ᶠ v, f v
  have eq : J^2 = I.val := by
    rw [show J = ∏ᶠ v, f v from rfl,finprod_pow finite]
    refine Eq.trans ?_ (finprod_heightOneSpectrum_factorization' K I.ne_zero)
    apply finprod_congr
    intro v
    have h : e v + e v = count K v I.val := by
      obtain ⟨n,hn⟩ := even v
      unfold e
      omega
    unfold f
    rw [sq,← zpow_add₀ (coeIdeal_ne_zero.mpr v.ne_bot),h]
  have ne : J ≠ 0 := fun z => I.ne_zero (by rw [← eq,z]; simp)
  exact ⟨Units.mk0 J ne,Units.ext (by rw [Units.val_pow_eq_pow_val]; exact eq)⟩

theorem principal_root (x : Kˣ) (even : ∀ v : HeightOneSpectrum R,
    Even (v.valuationOfNeZero x).toAdd) :
    ∃ J : (FractionalIdeal R⁰ K)ˣ, J^2 = toPrincipalIdeal R K x :=
  ideal_root _ (fun v => by rw [principal_count]; exact (even v).neg)

end
end ACSP.SquareClasses
