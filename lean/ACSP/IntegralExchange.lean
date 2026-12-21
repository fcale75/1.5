import ACSP.ExchangeBall

/-!
# Changing the parameter by a unit

The integral upper shears fix the integral ball. Since w(1)
preserves its line, the same holds for lower shears. Thus w(u)
fixes the ball for every unit u. The relation between w(su) and
w(s) now gives equality on the ball.
-/
namespace ACSP.Sp.Gauss
open Matrix Parameter Weil
open scoped Matrix
noncomputable section
variable {P k : Type} [NontriviallyNormedField P] [Field k]
    {O : Subring P} {ψ : P → kˣ} {A : Base O ψ}
    {ω : G P →* Test k (Fin 2) P ≃ₗ[k] Test k (Fin 2) P} {φ : Test k (Fin 2) P}

theorem integral_iff (O : Subring P) (s : Pˣ) (x : Plane P) :
    integral O s x ↔ s.val * x 0 ∈ O ∧ x 1 ∈ O := by
  simp [integral,D,Fin.forall_fin_two,mulVec_diagonal]

theorem quad (s : Pˣ) (x : Plane P) : x ⬝ᵥ D s *ᵥ x = s.val * x 0 ^ 2 + x 1 ^ 2 := by
  simp [D,dotProduct,Fin.sum_univ_two,mulVec_diagonal]
  ring

variable (H : Standard A ω) (ball : Ball O φ)
include H ball

theorem integral_shear (B : Matrix (Fin 2) (Fin 2) P) (h : B.IsSymm)
    (mem : ∀ x : Plane P, (∀ i, x i ∈ O) → x ⬝ᵥ B *ᵥ x ∈ O) : ω (upper B h) φ = φ := by
  apply Subtype.ext
  funext x
  rw [H.shear]
  by_cases hx : ∀ i, x i ∈ O
  · rw [div_eq_mul_inv,A.trivial _ (O.mul_mem (mem x hx) A.half),Units.val_one,one_mul]
  rw [ball.2 x hx,mul_zero]

theorem fix_up (s : Pˣ) (hs : s.val ∈ O) : ω (up s) φ = φ := by
  apply integral_shear H ball
  intro x hx
  rw [quad]
  exact O.add_mem (O.mul_mem hs (O.pow_mem (hx 0) _)) (O.pow_mem (hx 1) _)

theorem fix_down (s : Pˣ) (hs : s.val ∈ O) : ω (down s) φ = φ := by
  apply integral_shear H ball
  intro x hx
  rw [neg_mulVec,dotProduct_neg,quad]
  exact O.neg_mem (O.add_mem (O.mul_mem hs (O.pow_mem (hx 0) _)) (O.pow_mem (hx 1) _))

theorem fix_lower (s : Pˣ) (hs : s.val ∈ O) : ω (lower (D s) (sym s)) φ = φ := by
  have e := congrArg (fun g => ω g φ) (flip s)
  rw [map_mul,map_mul,LinearEquiv.mul_apply,LinearEquiv.mul_apply,fix_down H ball s hs,
    scalar_one H ball,map_smul] at e
  exact (smul_right_injective _ (coeff_ne H ball 1)) e.symm

theorem unit_exchange (u : Pˣ) (hu : u.val ∈ O) (inv : (u⁻¹).val ∈ O) : ω (w u) φ = φ := by
  rw [w,map_mul,map_mul,LinearEquiv.mul_apply,LinearEquiv.mul_apply,fix_down H ball u hu,
    fix_lower H ball u⁻¹ inv,fix_down H ball u hu]

theorem same_exchange (s u : Pˣ) (hu : u.val ∈ O) (inv : (u⁻¹).val ∈ O) :
    ω (w (s*u)) φ = ω (w s) φ := by
  have e := congrArg (fun g => ω g φ) (relation s u)
  rw [map_mul,map_mul,LinearEquiv.mul_apply,LinearEquiv.mul_apply,unit_exchange H ball u hu inv,
    unit_exchange H ball 1 O.one_mem (by simp)] at e
  exact e

omit ball in
theorem down_zero (s : Pˣ) (f : Test k (Fin 2) P) : (ω (down s) f).val 0 = f.val 0 := by
  rw [down,H.shear,zero_dotProduct,zero_div,A.trivial _ O.zero_mem,Units.val_one,one_mul]

end
end ACSP.Sp.Gauss
