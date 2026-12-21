import ACSP.ResidueBall
import ACSP.QuadraticSum

/-!
# The shear on the enlarged ball

For w(πu) the image of the integral ball is a common scalar
times the indicator of π⁻¹O × O. The shear with coefficient
πu multiplies its i-th translate by ψ₀(ai²), where u reduces to 2a.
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

abbrev extendUnit (u : Oˣ) : Pˣ := Units.map O.subtype.toMonoidHom u
abbrev param (u : Oˣ) := uniform C * extendUnit u

variable [CharZero P] (A)
def half : O := ⟨(2:P)⁻¹,A.half⟩

theorem two_half : (2:O) * half A = 1 := by
  apply Subtype.ext
  change (2:P) * (2:P)⁻¹ = 1
  exact mul_inv_cancel₀ two_ne_zero

include C
theorem lift_param {a : F} (ha : a ≠ 0) : ∃ u : Oˣ, r (u.val * half A) = a := by
  have eq : r ((2 * rep C a) * half A) = a := by
    rw [mul_right_comm,two_half,one_mul,reduction]
  have ne : r (2 * rep C a) ≠ 0 := by
    intro z
    rw [map_mul r (2 * rep C a),z,zero_mul] at eq
    exact ha eq.symm
  exact ⟨(C.units _ ne).unit,eq⟩

theorem phase (u : Oˣ) (x : Plane P) (z : O) (hz : z.val = π.val * x 0) (hx : x 1 ∈ O) :
    ψ ((x ⬝ᵥ D (param C u) *ᵥ x) / 2) = ψ₀ (r (u.val * half A) * (r z)^2) := by
  have eq : (x ⬝ᵥ D (param C u) *ᵥ x) / 2 =
      π.val⁻¹ * (u.val * half A * z^2).val + (x 1)^2 * (2:P)⁻¹ := by
    rw [quad,Subring.coe_mul,Subring.coe_mul,Subring.coe_pow,hz]
    change (π.val * u.val.val * x 0 ^ 2 + x 1 ^ 2) / 2 =
      π.val⁻¹ * (u.val.val * (2:P)⁻¹ * (π.val * x 0)^2) + _
    have nz := C.nz
    field_simp
  rw [eq,A.add,A.trivial _ (O.mul_mem (O.pow_mem hx _) A.half),mul_one,C.induce,map_mul,map_pow]

variable {A}
variable (H : Standard A ω) (ball : Ball O φ)
include H ball

omit [CharZero P] in
theorem same (u : Oˣ) : ω (w (param C u)) φ = ω (w (uniform C)) φ :=
  same_exchange H ball (uniform C) (extendUnit u) u.val.property (u⁻¹).val.property

theorem expansion [Fintype F] [DecidableEq F] (u : Oˣ) :
    ω (up (param C u)) (ω (w (param C u)) φ) =
      coeff ω φ (uniform C) • ∑ i : F,
        (ψ₀ (r (u.val * half A) * i^2) : k) • piece C A φ (uniform C) i := by
  apply Subtype.ext
  funext x
  rw [same C H ball,up,H.shear,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,
    Submodule.coe_sum,Finset.sum_apply]
  simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul]
  by_cases h : integral O (uniform C) x
  · obtain ⟨h0,h1⟩ := (integral_iff _ _ _).mp h
    let z : O := ⟨π.val * x 0,h0⟩
    rw [on_ball H ball _ x h,phase A C u x z rfl h1]
    simp only [piece_on A C ball x z rfl h1,mul_ite,mul_one,mul_zero,Fintype.sum_ite_eq]
    rw [mul_comm]
  simp only [off_ball H ball _ x h,piece_off A C ball x h,mul_zero,Finset.sum_const_zero]

end
end ACSP.Sp.Gauss
