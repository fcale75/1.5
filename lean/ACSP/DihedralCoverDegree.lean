import ACSP.DihedralPowerEtale
import ACSP.DihedralCoverInjection

/-! # The degree of the translation cover is invertible in the field -/
namespace ACSP.Inversion.ProjectivePair.Cech.FirstPull
open AlgebraicGeometry CategoryTheory MonObj LocalFrameMap
noncomputable section
set_option maxHeartbeats 1800000
variable {k : Type} [Field k] {r : ℕ} [Fact r.Prime] [CharP k r]
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X] {n : ℕ}

include r in
theorem inverse_integer (unit : (n : k) ≠ 0) : ∃ m : ℕ, ((m*n : ℕ) : k) = 1 := by
  let j := ZMod.castHom (dvd_refl r) k
  have nz : (n : ZMod r) ≠ 0 := fun e => unit (by rw [← map_natCast j,e,map_zero])
  refine ⟨((n : ZMod r)⁻¹).val,?_⟩
  rw [← map_natCast j,Nat.cast_mul,ZMod.natCast_zmod_val,inv_mul_cancel₀ nz,map_one]

include r in
theorem cover_degree (unit : (n : k) ≠ 0) [IsMonHom ((𝟙 X)^n)]
    [Fintype (onPoints ((𝟙 X)^n)).ker] :
    (Fintype.card (onPoints ((𝟙 X)^n)).ker : k) ≠ 0 := by
  intro eq
  let K := (onPoints ((𝟙 X)^n)).ker
  have dvd := (CharP.cast_eq_zero_iff k r (Fintype.card K)).mp eq
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card (G := K) r dvd
  have kill : z ^ n = 1 := by
    apply Subtype.ext
    have e : z.val ≫ (𝟙 X)^n = 1 := z.property
    rw [comp_pow,Category.comp_id] at e
    exact e
  have h := orderOf_dvd_of_pow_eq_one kill
  rw [hz] at h
  exact unit ((CharP.cast_eq_zero_iff k r n).mpr h)

end
end ACSP.Inversion.ProjectivePair.Cech.FirstPull
