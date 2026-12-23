import ACSP.DihedralOddDiscriminant

/-! # A nonsquare modulo r remains nonsquare in the residue field -/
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

theorem residue_nonsquare (over : (r : 𝓞 ℚ) ∈ v.asIdeal)
    (ns : ¬ IsSquare (-(n : ZMod r))) :
    (2 : ResidueField O) ≠ 0 ∧ ¬ IsSquare (-(n : ResidueField O)) := by
  have z : (r : ResidueField O) = 0 := by
    simpa only [map_natCast] using (LocalHamilton.reduce_zero v r).mpr over
  have : CharP (ResidueField O) r := (CharP.charP_iff_prime_eq_zero (Fact.out)).mpr z
  constructor
  · intro e
    have h : r ∣ 2 := (CharP.cast_eq_zero_iff (ResidueField O) r 2).mp (by simpa using e)
    exact (show 2 < r from Fact.out).not_ge (Nat.le_of_dvd (by decide) h)
  rintro ⟨x,hx⟩
  obtain ⟨a,rfl⟩ := LocalHamilton.reduce_onto v x
  let t := Rat.ringOfIntegersEquiv a
  have e : (t : 𝓞 ℚ) = a := by
    apply Rat.ringOfIntegersEquiv.injective
    rw [map_intCast,Int.cast_id]
  have h : LocalHamilton.reduce v a = (t : ResidueField O) :=
    (congrArg (LocalHamilton.reduce v) e.symm).trans (map_intCast _ t)
  rw [h] at hx
  apply ns
  refine ⟨t,?_⟩
  apply (ZMod.castHom (dvd_refl r) (ResidueField O)).injective
  rwa [map_neg,map_natCast,map_mul,map_intCast]

end
end ACSP.LocalQuaternion
