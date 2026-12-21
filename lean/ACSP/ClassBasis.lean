import ACSP.ClassReduction
import Mathlib.LinearAlgebra.Basis.SMul

/-!
# Passing from eigenvectors to integral class functions

A simultaneous eigenbasis over the fraction field can be rescaled so
that each vector is integral. The dual coordinate maps may still have
denominators. Commutation isolates the entire simultaneous eigenspace
when an eigenvalue system occurs with multiplicity.
-/
namespace ACSP.ClassSet
open Module
noncomputable section
variable {K R C I Q : Type*} [Field K] [CommRing R] [IsDomain R] [Algebra R K]
    [IsFractionRing R K] (B : Basis I K (C → K))

theorem integral_basis (R : Type*) [CommRing R] [IsDomain R] [Algebra R K]
    [IsFractionRing R K] [Finite C] :
    ∃ (B' : Basis I K (C → K)) (b : I → C → R),
      (∀ i, coefficients (algebraMap R K) (b i) = B' i) ∧
      ∀ i (T : (C → K) →ₗ[K] C → K) (a : K), T (B i) = a • B i → T (B' i) = a • B' i := by
  classical
  have clear (i : I) : ∃ (u : Kˣ) (v : C → R), coefficients (algebraMap R K) v = u • B i := by
    obtain ⟨d,h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) (B i)
    have nd : algebraMap R K d.val ≠ 0 :=
      (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr
        (nonZeroDivisors.ne_zero d.property)
    choose v hv using h
    refine ⟨Units.mk0 _ nd,v,?_⟩
    funext c
    change algebraMap R K (v c) = algebraMap R K d.val * B i c
    simpa only [Algebra.smul_def] using hv c
  choose u b e using clear
  refine ⟨B.unitsSMul u,b,fun i => (e i).trans (Basis.unitsSMul_apply i).symm,?_⟩
  intro i T a h
  rw [Basis.unitsSMul_apply]
  change T ((u i).val • B i) = a • (u i).val • B i
  rw [map_smul,h,smul_comm]

def integral_coord (R : Type*) [CommRing R] [Algebra R K] (i : I) :
    (C → R) →ₛₗ[algebraMap R K] K :=
  (B.coord i).comp (coefficients (algebraMap R K))

omit [IsDomain R] in
theorem separates (z : C → R) (h : ∀ i, integral_coord B R i z = 0) : z = 0 := by
  have hz : coefficients (algebraMap R K) z = 0 := by
    apply B.ext_elem
    intro i
    rw [map_zero,Finsupp.zero_apply]
    exact h i
  funext c
  apply IsFractionRing.injective R K
  rw [Pi.zero_apply,map_zero]
  exact congrFun hz c

omit [IsDomain R] [IsFractionRing R K] in
theorem dual [DecidableEq I] (b : I → C → R)
    (eq : ∀ j, coefficients (algebraMap R K) (b j) = B j) (i j : I) :
    integral_coord B R i (b j) = if i = j then 1 else 0 := by
  rw [integral_coord,LinearMap.comp_apply,eq,Basis.coord_apply,Basis.repr_self_apply]
  simp [eq_comm]

theorem eigen_coord (T : (C → K) →ₗ[K] C → K) (ev : I → K)
    (eigen : ∀ j, T (B j) = ev j • B j) (i : I) (z : C → K) :
    B.coord i (T z) = ev i * B.coord i z := by
  classical
  have h : (B.coord i).comp T = ev i • B.coord i := by
    apply B.ext
    intro j
    rw [LinearMap.comp_apply,eigen,map_smul,LinearMap.smul_apply,
        Basis.coord_apply,Basis.repr_self_apply]
    by_cases e : j = i
    · rw [e]
    · simp [e]
  exact DFunLike.congr_fun h z

theorem fixed_coord (T : Q → (C → K) →ₗ[K] C → K) (ev : I → Q → K)
    (eigen : ∀ j q, T q (B j) = ev j q • B j) (U : (C → K) →ₗ[K] C → K)
    (comm : ∀ q z, T q (U z) = U (T q z)) (i : I)
    (fixed : ∀ j, ev i = ev j → U (B j) = B j) (z : C → K) :
    B.coord i (U z) = B.coord i z := by
  classical
  have h : (B.coord i).comp U = B.coord i := by
    apply B.ext
    intro j
    rw [LinearMap.comp_apply]
    by_cases eq : ev i = ev j
    · rw [fixed j eq]
    obtain ⟨q,ne⟩ := Function.ne_iff.mp eq
    have e := eigen_coord B (T q) (fun l => ev l q) (fun l => eigen l q) i (U (B j))
    rw [comm,eigen,map_smul,map_smul,smul_eq_mul] at e
    have hz : B.coord i (U (B j)) = 0 := by
      by_contra nz
      exact ne (mul_right_cancel₀ nz e.symm)
    have ji : j ≠ i := fun a => eq (by rw [a])
    rw [hz,Basis.coord_apply,Basis.repr_self_apply,ite_eq_right ji]
  exact DFunLike.congr_fun h z

end
end ACSP.ClassSet
