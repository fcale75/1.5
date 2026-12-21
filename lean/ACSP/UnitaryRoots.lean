import ACSP.DefiniteNorm
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-!
# Finite order of the determinant on a unitary component

In the chosen quadratic subfield every complex embedding carries
quaternion conjugation to complex conjugation. An integral element
of relative norm one is therefore a root of unity by Kronecker.
-/
namespace ACSP.Picard
open NumberField ComplexEmbedding QuadraticAlgebra
open scoped ComplexConjugate
noncomputable section
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {a : F}
    [Fact (∀ r : F, r ^ 2 ≠ a + 0*r)]
local notation "K" => QuadraticAlgebra F a 0

theorem conjugate_quadratic (ha : ∀ σ : F →+* ℝ, σ a < 0)
    (φ : K →+* ℂ) (x : K) : φ (star x) = conj (φ x) := by
  let σ := φ.comp (algebraMap F K)
  have real := IsTotallyReal.complexEmbedding_isReal σ
  have fixed (b : F) : conj (φ (algebraMap F K b)) = φ (algebraMap F K b) :=
    RingHom.congr_fun (isReal_iff.mp real) b
  let w : K := omega
  have sq : φ w * φ w = φ (algebraMap F K a) := by
    rw [← map_mul,omega_mul_omega_eq_algebraMap,map_zero,zero_mul,add_zero]
  have neg : conj (φ w) = -φ w := by
    have pair : (conj (φ w))^2 = (φ w)^2 := by
      rw [pow_two,pow_two,← map_mul,sq,fixed]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp pair with h | h
    · obtain ⟨r,hr⟩ := Complex.conj_eq_iff_real.mp h
      have e : r*r = real.embedding a := by
        apply Complex.ofReal_injective
        rw [Complex.ofReal_mul,← hr,sq,real.coe_embedding_apply]
        rfl
      exact False.elim ((not_lt_of_ge (mul_self_nonneg r)) (e.symm ▸ ha real.embedding))
    exact h
  obtain ⟨u,v⟩ := x
  rw [star_mk,zero_mul,add_zero,mk_eq_add_smul_omega,mk_eq_add_smul_omega,
    Algebra.smul_def,Algebra.smul_def,map_add,map_add,map_mul,map_mul,map_neg,map_neg,
    map_add,map_mul,fixed,fixed,neg,neg_mul,mul_neg]

theorem root_of_unit (ha : ∀ σ : F →+* ℝ, σ a < 0)
    {z : K} (int : IsIntegral ℤ z) (norm : z * star z = 1) :
    ∃ n : ℕ, 0 < n ∧ z^n = 1 := by
  let _ : NumberField K := NumberField.of_module_finite F K
  obtain ⟨n,hn,h⟩ := Embeddings.pow_eq_one_of_norm_eq_one K ℂ int (by
    intro φ
    have eq := congrArg φ norm
    rw [map_mul,map_one,conjugate_quadratic ha,Complex.mul_conj,
      ← Complex.ofReal_one,Complex.ofReal_inj,← Complex.sq_norm] at eq
    nlinarith [norm_nonneg (φ z)])
  exact ⟨n,hn,h⟩

end
end ACSP.Picard
