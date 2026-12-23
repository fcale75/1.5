import ACSP.CoordinateResidue
import ACSP.QuadraticSum

/-!
# The shear on the enlarged ball

For w(πu) the image of the integral ball is a common scalar
times the indicator of the lattice enlarged along j. The shear with coefficient
πu multiplies its i-th translate by ψ₀(ai²), where u reduces to 2a.
-/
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

variable [CharZero P] (A)
include C
theorem phase (u : Oˣ) (x : (I → P)) (z : O) (hz : z.val = π.val * x j) (hx : ∀ l, l ≠ j → x l ∈ O) :
    ψ ((x ⬝ᵥ D j (param C u) *ᵥ x) / 2) = ψ₀ (r (u.val * half A) * (r z)^2) := by
  have eq : (x ⬝ᵥ D j (param C u) *ᵥ x) / 2 =
      π.val⁻¹ * (u.val * half A * z^2).val + tailSum j x * (2:P)⁻¹ := by
    rw [quad j,Subring.coe_mul,Subring.coe_mul,Subring.coe_pow,hz]
    change (π.val * u.val.val * x j ^ 2 + tailSum j x) / 2 =
      π.val⁻¹ * (u.val.val * (2:P)⁻¹ * (π.val * x j)^2) + _
    have nz := C.nz
    field_simp
  rw [eq,A.add,A.trivial _ (O.mul_mem (tail_mem j x hx) A.half),mul_one,C.induce,map_mul,map_pow]

variable {A}
variable (H : Model A ω) (ball : Ball O φ)
include H ball

omit [CharZero P] in
theorem same (u : Oˣ) : ω (w j (param C u)) φ = ω (w j (uniform C)) φ :=
  same_exchange j H ball (uniform C) (extendUnit u) u.val.property (u⁻¹).val.property

theorem expansion [Fintype F] [DecidableEq F] (u : Oˣ) :
    ω (up j (param C u)) (ω (w j (param C u)) φ) =
      coeff j ω φ (uniform C) • ∑ i : F,
        (ψ₀ (r (u.val * half A) * i^2) : k) • piece j C A φ (uniform C) i := by
  apply Subtype.ext
  funext x
  rw [same j C H ball,up,H.shear,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,
    Submodule.coe_sum,Finset.sum_apply]
  simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul]
  by_cases h : integral j O (uniform C) x
  · obtain ⟨h0,h1⟩ := (integral_iff j _ _ _).mp h
    let z : O := ⟨π.val * x j,h0⟩
    rw [on_ball j H ball _ x h,phase j A C u x z rfl h1]
    simp only [piece_on j A C ball x z rfl h1,mul_ite,mul_one,mul_zero,Fintype.sum_ite_eq]
    rw [mul_comm]
  simp only [off_ball j H ball _ x h,piece_off j A C ball x h,mul_zero,Finset.sum_const_zero]

end
end ACSP.Sp.Gauss.Coordinate

