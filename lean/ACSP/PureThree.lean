import ACSP.BinaryDiscriminant
import ACSP.FiniteQuaternionNorm

/-! # Finding a pure quaternion of norm three in the local division case -/
namespace ACSP.LocalQuaternion
open ACSP.Hermitian Module
noncomputable section

open NumberField IsDedekindDomain HeightOneSpectrum
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
local notation "K" => v.adicCompletion F
local notation "O" => v.adicCompletionIntegers F

variable {D : Type} [DivisionRing D] [Algebra (v.adicCompletion F) D] [StarRing D]
    (B : QuaternionModel (v.adicCompletion F) D)
local notation "ι" => algebraMap (v.adicCompletion F) D

open scoped Quaternion
open IsLocalRing

theorem cube_data (h : NoZeroDivisors ℍ[K,-1,-1]) :
    CharP (ResidueField O) 2 ∧ (∀ x : ResidueField O, x^2 - x + 1 ≠ 0) := by
  obtain ⟨hv,odd⟩ := (LocalHamilton.at_place v).mp h
  have two : (2 : ResidueField O) = 0 := by
    simpa only [map_ofNat] using (LocalHamilton.reduce_zero v 2).mpr hv
  have : CharP (ResidueField O) 2 :=
    (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by simpa using two)
  have := Finite.of_equiv _ (LocalHamilton.residueEquiv v).toEquiv
  refine ⟨inferInstance,fun x => ?_⟩
  simpa only [LocalHamilton.binary,mul_one,one_pow] using LocalHamilton.no_root
    (LocalHamilton.local_data v hv).1 (Nat.odd_mul.mp odd).1 x

set_option maxHeartbeats 600000 in
theorem pure_three (h : NoZeroDivisors ℍ[K,-1,-1]) :
    ∃ w : D, star w = -w ∧ B.nrd w = 3 := by
  obtain ⟨u,one,far⟩ := unit_away v B
  obtain ⟨T₀,N₀,tr,eqN,good⟩ := unit_polynomial v B one far
  let T := T₀.val
  obtain ⟨ch,cube⟩ := cube_data v h
  have := LocalHamilton.henselian v
  have := Finite.of_equiv _ (LocalHamilton.residueEquiv v).toEquiv
  obtain ⟨c,ec⟩ := discriminant good cube
  have e := congrArg (O).subtype ec
  rw [map_sub,map_mul,map_mul,map_pow,map_pow,map_ofNat,map_ofNat] at e
  let w := (2:K) • u - ι T
  have norm : B.nrd w = 3*c.val^2 := by
    unfold w
    rw [plane_norm B tr]
    change 4*N₀.val - T^2 = 3*c.val^2 at e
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

