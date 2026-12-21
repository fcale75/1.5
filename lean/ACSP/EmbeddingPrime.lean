import ACSP.SplitApproximation
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.Padics.PadicIntegers
/-!
# The prime defined by an embedding in a p-adic field

The contraction of the maximal ideal of the p-adic integers determines the
place. A fraction with denominator outside this ideal has norm at most one.
-/
namespace ACSP.Auxiliary
open NumberField IsDedekindDomain
noncomputable section
variable {F : Type} [Field F] [NumberField F] {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

namespace EmbeddingPrime
variable (σ : F →+* ℚ_[p])

omit [NumberField F] in
theorem integral (a : 𝓞 F) : ‖σ (algebraMap (𝓞 F) F a)‖ ≤ 1 := by
  have h : IsIntegral ℤ_[p] (σ (algebraMap (𝓞 F) F a)) :=
    ((RingOfIntegers.isIntegral_coe a).map (σ.toIntAlgHom)).tower_top
  obtain ⟨x,hx⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  rw [← hx,PadicInt.algebraMap_apply]
  exact x.property

def integers : 𝓞 F →+* ℤ_[p] where
  toFun a := ⟨_,integral σ a⟩
  map_one' := Subtype.ext (by change σ (algebraMap (𝓞 F) F 1) = 1; simp)
  map_mul' a b := Subtype.ext (by
    change σ (algebraMap (𝓞 F) F (a*b)) = σ _ * σ _
    rw [map_mul,map_mul])
  map_zero' := Subtype.ext (by change σ (algebraMap (𝓞 F) F 0) = 0; simp)
  map_add' a b := Subtype.ext (by
    change σ (algebraMap (𝓞 F) F (a+b)) = σ _ + σ _
    rw [map_add,map_add])

def ideal := (IsLocalRing.maximalIdeal ℤ_[p]).comap (integers σ)

theorem mem (a : 𝓞 F) : a ∈ ideal σ ↔ ‖σ (algebraMap (𝓞 F) F a)‖ < 1 :=
  PadicInt.mem_nonunits (z := integers σ a)

theorem nat_mem (n : ℕ) : (n : 𝓞 F) ∈ ideal σ ↔ p ∣ n := by
  rw [mem,map_natCast,map_natCast,Padic.norm_natCast_lt_one_iff]

def place : HeightOneSpectrum (𝓞 F) where
  asIdeal := ideal σ
  isPrime := Ideal.comap_isPrime _ _
  ne_bot := by
    intro e
    have h := (nat_mem σ p).mpr (dvd_refl p)
    rw [e,Ideal.mem_bot] at h
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) h

theorem over : (p : 𝓞 F) ∈ (place σ).asIdeal := (nat_mem σ p).mpr (dvd_refl p)

theorem away {v : HeightOneSpectrum (𝓞 F)} (h : (q : 𝓞 F) ∈ v.asIdeal)
    (ne : p ≠ q) : place σ ≠ v := by
  rintro rfl
  exact ne ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp ((nat_mem σ q).mp h))

theorem disjoint (τ : F →+* ℚ_[q]) (ne : p ≠ q) : place σ ≠ place τ :=
  away σ (over τ) ne

theorem unit (d : 𝓞 F) (h : d ∉ (place σ).asIdeal) :
    ‖σ (algebraMap (𝓞 F) F d)‖ = 1 :=
  le_antisymm (integral σ d) (le_of_not_gt fun e => h ((mem σ d).mpr e))

/-- Equal contracted primes preclude opposite inequalities on a single fraction. -/
theorem separate {τ : F →+* ℚ_[q]} {x : F} (h : 1 < ‖σ x‖) (k : ‖τ x‖ < 1) :
    place σ ≠ place τ := by
  intro e
  obtain ⟨a,d,hd|hd⟩ := (place σ).exists_primeCompl_mul_eq_or_mul_eq x
  · have eq := congrArg (fun y => ‖σ y‖) hd
    simp only [map_mul,norm_mul,unit σ d.val d.property,mul_one] at eq
    exact h.not_ge (eq.trans_le (integral σ a))
  · have out : d.val ∉ (place τ).asIdeal := e ▸ (show d.val ∉ (place σ).asIdeal from d.property)
    have eq := congrArg (fun y => ‖τ y‖) hd
    simp only [map_mul,norm_mul,unit τ d.val out] at eq
    exact k.not_ge (eq.symm.trans_le (mul_le_of_le_one_right (norm_nonneg _) (integral τ a)))

theorem injective (s : SplitAt F p) :
    Function.Injective (fun σ : F →ₐ[ℚ] ℚ_[p] => place σ.toRingHom) := by
  classical
  intro i j e
  by_contra ne
  let V := {y : (F →ₐ[ℚ] ℚ_[p]) → ℚ_[p] | 1 < ‖y i‖ ∧ ‖y j‖ < 1}
  have op : IsOpen V :=
    (isOpen_lt continuous_const (continuous_apply i).norm).inter
      (isOpen_lt (continuous_apply j).norm continuous_const)
  have nz : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have ex : V.Nonempty := by
    refine ⟨fun a => if a = i then (p : ℚ_[p])⁻¹ else 0, ?_⟩
    simp only [V,Set.mem_ofPred_eq,ite_true,Ne.symm ne,ite_false,norm_inv,norm_zero]
    exact ⟨(one_lt_inv₀ (norm_pos_iff.mpr nz)).mpr Padic.norm_p_lt_one,zero_lt_one⟩
  obtain ⟨x,h,k⟩ := s.dense.exists_mem_open op ex
  exact separate i.toRingHom (τ := j.toRingHom) (x := x) h k e

end EmbeddingPrime
end
end ACSP.Auxiliary
