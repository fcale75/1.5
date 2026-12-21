import ACSP.IntegralRowReal

/-! # Bounded values of a quaternion-valued integral pairing

Clear the denominators on pairs of basis vectors once. Each quaternion
coordinate then lies in a fixed fractional ideal.
-/
namespace ACSP.Arithmetic.IntegralRows
open Hermitian Hermitian.QuaternionModel Module NumberField Inversion.Index
noncomputable section
variable {F D K : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D) [Fintype K] (p : (K → ℤ) →ₗ[ℤ] (K → ℤ) →ₗ[ℤ] D)

theorem clear_denominators :
    ∃ c : F, c ≠ 0 ∧ ∀ v w k, IsIntegral ℤ (c * B.vector.symm (p v w) k) := by
  classical
  let b := Pi.basisFun ℤ K
  let a := fun j : K × K × Fin 4 => B.vector.symm (p (b j.1) (b j.2.1)) j.2.2
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 F)) a
  let c := algebraMap (𝓞 F) F d.val
  refine ⟨c,(map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).mpr
    (nonZeroDivisors.ne_zero d.property),fun v w k => ?_⟩
  have h (i j : K) : IsIntegral ℤ (c * B.vector.symm (p (b i) (b j)) k) := by
    obtain ⟨y,hy⟩ := hd (i,j,k)
    rw [Algebra.smul_def] at hy
    rw [show c * B.vector.symm (p (b i) (b j)) k = _ from hy.symm]
    exact y.property
  have lin (f : (K → ℤ) →ₗ[ℤ] D) (x : K → ℤ)
      (m : ∀ i, IsIntegral ℤ (c * B.vector.symm (f (b i)) k)) :
      IsIntegral ℤ (c * B.vector.symm (f x) k) := by
    rw [← b.sum_repr x]
    simp only [map_sum,Finset.sum_apply,map_zsmul,Pi.smul_apply,Finset.mul_sum]
    refine IsIntegral.sum _ (fun i _ => ?_)
    rw [mul_smul_comm]
    exact (m i).zsmul _
  exact lin (p v) w fun j => lin (p.flip (b j)) v fun i => h i j

variable [IsTotallyReal F]
local notation "J" => Free.ChooseBasisIndex ℤ (𝓞 F)
local notation "σ" => real (integralBasis F)

theorem finite_values (m : J → Fin 4 → ℝ) :
    ∃ S : Set D, S.Finite ∧ ∀ v w, (∀ s k, |σ s (B.vector.symm (p v w) k)| ≤ m s k) →
      p v w ∈ S := by
  classical
  obtain ⟨c,nc,hc⟩ := clear_denominators B p
  obtain ⟨M,hM⟩ := (Set.finite_range fun j : J × Fin 4 =>
    |σ j.1 c| * m j.1 j.2).bddAbove
  let U := {x : F | IsIntegral ℤ x ∧ ∀ φ : F →+* ℂ, ‖φ x‖ ≤ M}
  have fin : U.Finite := Embeddings.finite_of_norm_le F ℂ M
  let S := (fun x : F => c * x) ⁻¹' U
  have fs : S.Finite := fin.preimage (mul_right_injective₀ nc).injOn
  have : Finite S := fs
  refine ⟨_,Set.finite_range (fun f : Fin 4 → S => B.vector fun k => (f k).val),?_⟩
  intro v w h
  have mem (k) : B.vector.symm (p v w) k ∈ S := by
    refine ⟨hc _ _ _,fun φ => ?_⟩
    obtain ⟨s,hs⟩ := (places (integralBasis F)).surjective φ.toRatAlgHom
    have eq (x : F) : φ x = (σ s x : ℂ) := by rw [real_coe,hs]; rfl
    rw [eq,Complex.norm_real,Real.norm_eq_abs,map_mul,abs_mul]
    exact (mul_le_mul_of_nonneg_left (h s k) (abs_nonneg _)).trans (hM ⟨(s,k),rfl⟩)
  exact ⟨fun k => ⟨_,mem k⟩,B.vector.apply_symm_apply _⟩

end
end ACSP.Arithmetic.IntegralRows
