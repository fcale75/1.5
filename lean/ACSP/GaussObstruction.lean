import ACSP.ExchangeSum

/-!
# The obstruction to a genuine action in odd characteristic

Apply wUw = U⁻¹wU⁻¹ to the ball and evaluate at zero. A translate
of the ball has the same value there after w, since translation
becomes modulation. If λ is the common value for w(πu), the
identity gives λ² G(a) = λ for all a ≠ 0. Fourier inversion then
forces characteristic two.
-/
namespace ACSP.Sp.Gauss
open Matrix Parameter Weil
open scoped Matrix
noncomputable section
variable {P k : Type} [NontriviallyNormedField P] [Field k]
    {O : Subring P} {ψ : P → kˣ} {A : Base O ψ}
    {ω : G P →* Test k (Fin 2) P ≃ₗ[k] Test k (Fin 2) P} {φ : Test k (Fin 2) P}
variable {F : Type} [Field F] {π : O} {r : O →+* F} {ψ₀ : F → kˣ}
    (C : ResidueDatum π r ψ ψ₀)

variable (H : Standard A ω) (ball : Ball O φ)
include H ball

omit ball in
theorem origin_piece (s q : Pˣ) (i : F) :
    (ω (w s) (piece C A φ q i)).val 0 = coeff ω φ s := by
  rw [piece,op,← LinearEquiv.mul_apply,H.cov,exchange,mulVec_zero,LinearEquiv.mul_apply]
  simp [apply_pair,coeff]

include C
theorem by_relation (u : Oˣ) :
    (ω (w (param C u)) (ω (up (param C u)) (ω (w (param C u)) φ))).val 0 =
      coeff ω φ (uniform C) := by
  have mem : (param C u).val ∈ O := O.mul_mem π.property u.val.property
  rw [← LinearEquiv.mul_apply,← LinearEquiv.mul_apply,← map_mul,← map_mul,
    bruhat,map_mul,map_mul,LinearEquiv.mul_apply,LinearEquiv.mul_apply,
    fix_down H ball _ mem,down_zero H,same C H ball]

variable [CharZero P] [Fintype F]

theorem by_sum (u : Oˣ) :
    (ω (w (param C u)) (ω (up (param C u)) (ω (w (param C u)) φ))).val 0 =
      coeff ω φ (uniform C) * (Residue.quadratic ψ₀ (r (u.val * half A)) * coeff ω φ (uniform C)) := by
  classical
  have e : coeff ω φ (param C u) = coeff ω φ (uniform C) :=
    congrArg (fun f : Test k (Fin 2) P => f.val 0) (same C H ball u)
  rw [expansion C H ball,map_smul,map_sum,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,
    Submodule.coe_sum,Finset.sum_apply,Residue.quadratic,Finset.sum_mul]
  simp only [map_smul,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,origin_piece C H,e]

theorem obstruction : (2:k) = 0 := by
  have nz := coeff_ne H ball (uniform C)
  have value (a : F) (ha : a ≠ 0) : Residue.quadratic ψ₀ a * coeff ω φ (uniform C) = 1 := by
    obtain ⟨u,hu⟩ := lift_param A C ha
    have e := (by_sum C H ball u).symm.trans (by_relation C H ball u)
    rw [hu] at e
    exact mul_left_cancel₀ nz (e.trans (mul_one _).symm)
  apply Residue.constant_quadratic ψ₀ C.plus C.nt
    (Reduction.odd r A) C.card
  exact fun a b ha hb => mul_right_cancel₀ nz ((value a ha).trans (value b hb).symm)

end
end ACSP.Sp.Gauss
