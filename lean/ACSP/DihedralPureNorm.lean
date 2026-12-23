import ACSP.DihedralRationalResidue

/-! # A pure local quaternion of norm n at the ramified prime -/
namespace ACSP.LocalQuaternion
open Hermitian Module IsLocalRing
noncomputable section

open NumberField IsDedekindDomain HeightOneSpectrum QuadraticForms
open scoped Quaternion
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
variable (v : HeightOneSpectrum (𝓞 ℚ))
local notation "K" => v.adicCompletion ℚ
local notation "O" => v.adicCompletionIntegers ℚ
variable {r n : ℕ} [Fact r.Prime] [Fact (2 < r)]

variable {D : Type} [DivisionRing D] [Algebra (v.adicCompletion ℚ) D] [StarRing D]
    (B : QuaternionModel (v.adicCompletion ℚ) D)
local notation "ι" => algebraMap (v.adicCompletion ℚ) D

set_option maxHeartbeats 600000 in
theorem pure_norm_at_prime (over : (r : 𝓞 ℚ) ∈ v.asIdeal)
    (ns : ¬ IsSquare (-(n : ZMod r))) :
    ∃ w : D, star w = -w ∧ B.nrd w = (n : K) := by
  obtain ⟨u,one,far⟩ := unit_away v B
  obtain ⟨T₀,N₀,tr,eqN,good⟩ := unit_polynomial v B one far
  let T := T₀.val
  obtain ⟨two,neg⟩ := residue_nonsquare v over ns
  have nz : ¬ IsSquare (-(residue O (n : O))) := by rwa [map_natCast]
  have := LocalHamilton.henselian v
  have := Finite.of_equiv _ (LocalHamilton.residueEquiv v).toEquiv
  obtain ⟨c,ec⟩ := odd_discriminant two good nz
  have e := congrArg (O).subtype ec
  rw [map_sub,map_mul,map_mul,map_pow,map_pow,map_ofNat,map_natCast] at e
  let w := (2:K) • u - ι T
  have norm : B.nrd w = (n : K)*c.val^2 := by
    unfold w
    rw [plane_norm B tr]
    change 4*N₀.val - T^2 = (n : K)*c.val^2 at e
    rw [eqN] at e
    linear_combination e
  have pure : w = u - star u := by
    unfold w
    rw [tr,two_smul]
    abel
  have nc : c.val ≠ 0 := by
    intro z
    rw [z,zero_pow (by decide : 2 ≠ 0),mul_zero,pure,B.nrd_eq_zero,sub_eq_zero] at norm
    obtain ⟨r,eq⟩ := B.fixed norm.symm
    have bad := far r
    rw [eq,sub_self,(B.nrd_eq_zero _).mpr rfl,norm_zero] at bad
    exact zero_lt_one.not_ge bad
  refine ⟨c.val⁻¹ • w,?_,?_⟩
  · have ew : star w = -w := by rw [pure,star_sub,star_star,neg_sub]
    rw [Algebra.smul_def,star_mul,B.star_scalar,ew,neg_mul,Algebra.commutes]
  rw [Algebra.smul_def,B.nrd_mul,B.nrd_field,norm]
  field_simp

end
end ACSP.LocalQuaternion
