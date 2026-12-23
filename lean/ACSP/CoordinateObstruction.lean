import ACSP.CoordinateSum
import ACSP.WeilShearOrigin

/-! A genuine symplectic action would make all nonzero quadratic
sums on the residue field equal. The diagonal matrix used in the
exchange differs from the identity in only one coordinate. -/
namespace ACSP.Sp.Gauss.Coordinate
open Matrix Parameter Weil
open scoped Matrix
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] (j : I)
variable {P k : Type} [NontriviallyNormedField P] [Field k]
    {O : Subring P} {ψ : P → kˣ} {A : Base O ψ}
    {ω : GroupSp I P →* Test k I P ≃ₗ[k] Test k I P} {φ : Test k I P}
variable {F : Type} [Field F] {π : O} {r : O →+* F} {ψ₀ : F → kˣ}
    (C : ResidueDatum π r ψ ψ₀)

variable (H : Model A ω) (ball : Ball O φ)
include H ball

omit ball in
theorem origin_piece (s q : Pˣ) (i : F) :
    (ω (w j s) (piece j C A φ q i)).val 0 = coeff j ω φ s := by
  rw [piece,op,← LinearEquiv.mul_apply,H.cov,exchange j,mulVec_zero,LinearEquiv.mul_apply]
  simp [apply_pair,coeff]

include C
theorem by_relation (u : Oˣ) :
    (ω (w j (param C u)) (ω (up j (param C u)) (ω (w j (param C u)) φ))).val 0 =
      coeff j ω φ (uniform C) := by
  have mem : (param C u).val ∈ O := O.mul_mem π.property u.val.property
  rw [← LinearEquiv.mul_apply,← LinearEquiv.mul_apply,← map_mul,← map_mul,
    bruhat j,map_mul,map_mul,LinearEquiv.mul_apply,LinearEquiv.mul_apply,
    fix_down j H ball _ mem,down_zero j H,same j C H ball]

variable [CharZero P] [Fintype F]

theorem by_sum (u : Oˣ) :
    (ω (w j (param C u)) (ω (up j (param C u)) (ω (w j (param C u)) φ))).val 0 =
      coeff j ω φ (uniform C) * (Residue.quadratic ψ₀ (r (u.val * half A)) * coeff j ω φ (uniform C)) := by
  classical
  have e : coeff j ω φ (param C u) = coeff j ω φ (uniform C) :=
    congrArg (fun f : Test k I P => f.val 0) (same j C H ball u)
  rw [expansion j C H ball,map_smul,map_sum,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,
    Submodule.coe_sum,Finset.sum_apply,Residue.quadratic,Finset.sum_mul]
  simp only [map_smul,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,origin_piece j C H,e]

include j in
theorem obstruction : (2:k) = 0 := by
  have nz := coeff_ne j H ball (uniform C)
  have value (a : F) (ha : a ≠ 0) : Residue.quadratic ψ₀ a * coeff j ω φ (uniform C) = 1 := by
    obtain ⟨u,hu⟩ := lift_param A C ha
    have e := (by_sum j C H ball u).symm.trans (by_relation j C H ball u)
    rw [hu] at e
    exact mul_left_cancel₀ nz (e.trans (mul_one _).symm)
  apply Residue.constant_quadratic ψ₀ C.plus C.nt
    (Reduction.odd r A) C.card
  exact fun a b ha hb => mul_right_cancel₀ nz ((value a ha).trans (value b hb).symm)

omit H ball C in
theorem model_of_covariance [ProperSpace P] (cov : Covariant (A.lc 1) ω) : Model A ω := by
  refine ⟨cov,fun B h f x => ?_⟩
  have e := cov.shear_any_char (A.nt one_ne_zero) (A.indicator I).one B h f x
  simpa only [Base.char, MonoidHom.coe_mk,OneHom.coe_mk,toAdd_ofAdd,one_mul,
    dotProduct_comm (B *ᵥ x) x] using e

end
end ACSP.Sp.Gauss.Coordinate

