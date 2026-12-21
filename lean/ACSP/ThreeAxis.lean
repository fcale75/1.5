import ACSP.LocalPureThree
import ACSP.LocalInvariants
import ACSP.HamiltonParameter

/-! # Generators from a pure vector of norm three -/
namespace ACSP.LocalQuaternion
open ACSP.Hermitian Module
noncomputable section

open QuadraticForms QuaternionModel
open scoped Quaternion
variable {F D : Type} [Field F] [DivisionRing D] [StarRing D] [Algebra F D]
    [CharZero F] (B : QuaternionModel F D)
local notation "ι" => algebraMap F D

omit [CharZero F] in
theorem pure_square {u : D} (pure : star u = -u) :
    u*u = ι (-B.nrd u) := by
  rw [map_neg,B.nrd_scalar,pure,mul_neg,neg_neg]

theorem first_axis (t : Three (-B.a) (-B.b) (B.a*B.b) 3) :
    ∃ u : D, star u = -u ∧ u*u = ι (-3) ∧ u ≠ star u := by
  obtain ⟨x,y,z,eq⟩ := t
  let w : ℍ[F,B.a,B.b] := ⟨0,x,y,z⟩
  let u := B.equiv.symm w
  have e : B.equiv u = w := B.equiv.apply_symm_apply _
  have pure : star u = -u := by
    apply B.equiv.injective
    rw [B.conj,map_neg,e]
    ext <;> simp [w]
  have n : B.nrd u = 3 := by
    rw [B.nrd_formula,e,neg_mul_neg]
    change (0:F)^2 + -B.a*x^2 + -B.b*y^2 + B.a*B.b*z^2 = 3
    linear_combination eq
  refine ⟨u,pure,by rw [pure_square B pure,n],fun h => ?_⟩
  have eq0 : B.equiv u = B.equiv (star u) := congrArg B.equiv h
  rw [B.conj,e] at eq0
  have xx : x = -x := congrArg QuaternionAlgebra.imI eq0
  have yy : y = -y := congrArg QuaternionAlgebra.imJ eq0
  have zz : z = -z := congrArg QuaternionAlgebra.imK eq0
  have nx : x = 0 := by linear_combination xx/2
  have ny : y = 0 := by linear_combination yy/2
  have nz : z = 0 := by linear_combination zz/2
  norm_num [nx,ny,nz] at eq

omit [CharZero F] in
theorem toLocal_field {L : Type} [Field L] (σ : F →+* L) (a : F) :
    B.toLocal σ (ι a) = algebraMap L (B.Local σ) (σ a) := by
  change B.mapCoefficients σ (B.equiv (ι a)) = _
  rw [B.equiv.commutes]
  change B.mapCoefficients σ (⟨a,0,0,0⟩ : ℍ[F,B.a,B.b]) = ⟨σ a,0,0,0⟩
  simp [mapCoefficients]

theorem change_parameters {L : Type} [Field L] [CharZero L] (σ : F →+* L)
    {i j : D} {d : F} (nd : d ≠ 0) (hi : i*i = ι (-3)) (hj : j*j = ι (-d))
    (anti : j*i = -(i*j)) :
    NoZeroDivisors ℍ[L,-3,-(σ d)] ↔ NoZeroDivisors (B.Local σ) := by
  let f := B.toLocal σ
  have x : f i * f i = algebraMap L (B.Local σ) (-3) := by
    rw [← map_mul,hi,toLocal_field,map_neg,map_ofNat]
  have y : f j * f j = algebraMap L (B.Local σ) (-σ d) := by
    rw [← map_mul,hj,toLocal_field,map_neg]
  have z : f j * f i = -(f i * f j) := by rw [← map_mul,anti,map_neg,map_mul]
  exact same_division (presentation (by norm_num : (-3:L) ≠ 0)
    (neg_ne_zero.mpr ((map_ne_zero _).mpr nd)) (QuaternionAlgebra.finrank_eq_four _ _ _) x y z).some

end
end ACSP.LocalQuaternion

