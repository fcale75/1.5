import ACSP.HamiltonOrderAction
import ACSP.InitialTheta

/-! # The reflection and inversion in rational matrix coordinates -/
namespace ACSP.Arithmetic.HamiltonSplit
open Hermitian Hermitian.QuaternionModel Hermitian.QuaternionModel.Hamilton Module Topology
open NumberField IsDedekindDomain Filter Inversion.Integrality
open scoped Quaternion Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper

variable {F D I J : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {B : QuaternionModel F D} {d : I → Fˣ}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "L" => FiniteIsometries.groups B d
local notation "δ" => FiniteIsometries.diagonal B d
local notation "Mat" => Matrix (I × J) (I × J) Rational
local notation "G" => Form.group (hermitian d B)
variable (ha : B.a = -1) (hb : B.b = -1) (b : Basis J ℚ F)
local notation "α" => Hamilton.action b ha hb d

def factorProjection (J : Type) [DecidableEq J] (i : I) : Matrix (I × J) (I × J) Rational :=
  Matrix.diagonal (fun p => if p.1 = i then 1 else 0)

variable [CharZero D]
omit [CharZero D] in
theorem minus_one (d : I → Fˣ) : Hamilton.action b ha hb d (inversion B d) = -1 := by
  ext p q : 1
  change star (coord b B p (-axis b q)) = (-1 : Mat) p q
  rw [map_neg,star_neg,coord_axis,Matrix.neg_apply,Matrix.one_apply]
  split <;> simp

omit [Fintype J] [DecidableEq J] in
theorem point_axis (i : I) (q : I × J) :
    (B.pointAt d i).val (axis b q) = if q.1 = i then axis b q else -axis b q := by
  have e : (axis b q : I → D) = algebraMap F D (b q.2) • Pi.basisFun D I q.1 := by
    funext j
    simp [Hamilton.axis,Pi.basisFun_apply,Pi.single_apply]
  rw [e,map_smul,pointAt,Form.point_apply]
  by_cases eq : q.1 = i
  · rw [ite_eq_left eq,eq,Form.flip_self (B.norm_axis_ne d i)]
  rw [ite_eq_right eq,Form.flip_perp (by rw [pair_axis]; simp [Pi.basisFun_apply,Ne.symm eq]),smul_neg]

theorem point_matrix (i : I) :
    (α) (B.pointAt d i) = factorProjection J i + factorProjection J i - 1 := by
  ext p q : 1
  change star (coord b B p ((B.pointAt d i).val (axis b q))) = _
  rw [point_axis]
  by_cases eq : p = q
  · subst q
    by_cases e : p.1 = i <;> simp [factorProjection,e,coord_axis]
  by_cases e : q.1 = i <;> simp [factorProjection,e,eq,coord_axis]

theorem point_domain (O : Subring (Mat)) (i : I) (proj : factorProjection J i ∈ O) :
    B.pointAt d i ∈ domain O α := by
  have e : (α) (B.pointAt d i) ∈ O := by rw [point_matrix]; exact O.sub_mem (O.add_mem proj proj) O.one_mem
  exact ⟨subring_le O e,by rw [point_inv]; exact subring_le O e⟩

omit [CharZero D] in
theorem inversion_domain (O : Subring (Mat)) : inversion B d ∈ domain O α := by
  have e : (inversion B d)⁻¹ = inversion B d := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    rfl
  have k : (α) (inversion B d) ∈ aboveTwo O := by rw [minus_one]; simp
  exact ⟨k,by rw [e]; exact k⟩

end
end ACSP.Arithmetic.HamiltonSplit
