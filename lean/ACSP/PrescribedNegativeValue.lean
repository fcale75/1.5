import ACSP.RealSignature
import ACSP.FrameSignature
import ACSP.RealNarrowMap

/-! # Prescribing the first diagonal entry before choosing the basis

The ratio of two coefficients with the required signs is totally
positive. Multiplying the negative vector by a quaternion with that
reduced norm leaves its perpendicular unchanged. -/
namespace ACSP.Arithmetic.RealIsometries
open Hermitian Hermitian.QuaternionModel Module QuadraticForms
noncomputable section

variable {F D W I : Type} [Field F] [CharZero F] [DivisionRing D] [StarRing D] [Algebra F D]
    [AddCommGroup W] [Module D W] {B : QuaternionModel F D} {H : Form D W}
    {σ : F →+* ℝ} {e : W} {c : F} {a : Fˣ}

omit [CharZero F] in
theorem prescribe_value (law : B.NormTheorem) (s : Signature H σ e c)
    (sign : singleNegative σ a) : ∃ v : W, Signature H σ v a.val := by
  have ne := div_ne_zero a.ne_zero s.nonzero
  have pos (τ : F →+* ℝ) : 0 < τ (a.val / c) := by
    rw [map_div₀]
    by_cases h : τ = σ
    · subst τ
      exact div_pos_of_neg_of_neg sign.1 s.2.1
    exact div_pos (sign.2 τ h) (s.other τ h)
  obtain ⟨u,hu⟩ := law _ ne pos
  have nu : u ≠ 0 := by
    intro eq
    apply ne
    rw [← hu,eq]
    simp [nrd]
  refine ⟨u • e,?_,sign.1,?_,s.2.2.2⟩
  · rw [H.mul,H.mul_right,s.1,← mul_assoc,← Algebra.commutes,mul_assoc,
      ← B.nrd_scalar,hu,← map_mul,mul_div_cancel₀ _ s.nonzero]
  intro x nx orth
  rw [H.mul_right] at orth
  exact s.2.2.1 x nx ((mul_eq_zero.mp orth).resolve_right (by simpa using nu))

variable [Fintype I] {b : W ≃ₗ[D] (I → D)}

theorem RealSignature.prescribed (hd : B.definite) (law : B.NormTheorem)
    (s : RealSignature B b H σ) (sign : singleNegative σ a) :
    ∃ v : W, Signature H σ v a.val := by
  obtain ⟨e,c,h⟩ := s.rational hd
  exact prescribe_value law h sign

theorem RealSignature.normal [FiniteDimensional D W] (hd : B.definite) (law : B.NormTheorem)
    (s : RealSignature B b H σ) (sign : singleNegative σ a) {m : ℕ}
    (dim : 3 + m = finrank D W) :
    ∃ f : ((Fin 3 ⊕ Fin m) → D) ≃ₗ[D] W,
      ∀ x y, H.h (f x) (f y) = (B.hermitian (oneNegative a m)).h x y := by
  obtain ⟨v,h⟩ := s.prescribed hd law sign
  obtain ⟨f,_,eq⟩ := h.normal_form B law dim
  rw [show Units.mk0 a.val h.nonzero = a from Units.ext rfl] at eq
  exact ⟨f,eq⟩

end
end ACSP.Arithmetic.RealIsometries
