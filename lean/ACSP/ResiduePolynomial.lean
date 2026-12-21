import ACSP.LocalNormParity
import ACSP.SmallQuadratic

/-! # A binary norm with only even valuations -/
namespace ACSP.LocalQuaternion
open ACSP.Hermitian Module
noncomputable section

open IsLocalRing IsUltrametricDist

private theorem missing (k : Type) [Field k] [Finite k] :
    ∃ z : k, ∀ x : k, x^2 - x + z ≠ 0 := by
  by_contra! h
  have onto : Function.Surjective (fun x : k => x - x^2) := by
    intro z
    obtain ⟨x,e⟩ := h z
    exact ⟨x,by linear_combination -e⟩
  exact zero_ne_one (Finite.injective_iff_surjective.mpr onto (a₁ := 0) (a₂ := 1) (by simp))

open NumberField IsDedekindDomain HeightOneSpectrum
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
local notation "K" => v.adicCompletion F
local notation "O" => v.adicCompletionIntegers F

theorem residue_polynomial :
    ∃ z : K, ‖z‖ ≤ 1 ∧ ∀ t : K, t^2 - t + z ≠ 0 ∧ SquareSize (t^2 - t + z) := by
  have := Finite.of_equiv _ (LocalHamilton.residueEquiv v).toEquiv
  obtain ⟨w,hw⟩ := missing (ResidueField (O))
  obtain ⟨z,rfl⟩ := residue_surjective w
  have bound : ‖z.val‖ ≤ 1 := Valued.toNormedField.norm_le_one_iff.mpr z.property
  refine ⟨z.val,bound,fun t => ?_⟩
  rcases le_or_gt ‖t‖ 1 with h|h
  · let x : O := ⟨t,Valued.toNormedField.norm_le_one_iff.mp h⟩
    have u : IsUnit (x^2 - x + z) := by
      apply (residue_ne_zero_iff_isUnit _).mp
      rw [map_add,map_sub,map_pow]
      exact hw _
    have e := Valued.toNormedField.norm_eq_one_iff.mpr
      (adicCompletionIntegers.isUnit_iff_valued_eq_one.mp u)
    change ‖t^2 - t + z.val‖ = 1 at e
    exact ⟨norm_ne_zero_iff.mp (e.trans_ne one_ne_zero),1,by rw [e,norm_one,one_pow]⟩
  have lt : ‖-t + z.val‖ < ‖t^2‖ := by
    apply (norm_add_le_max _ _).trans_lt
    rw [norm_neg,max_eq_left (bound.trans h.le),norm_pow]
    exact lt_self_pow₀ h (by decide)
  have eq : ‖t^2 - t + z.val‖ = ‖t‖^2 := by
    rw [sub_eq_add_neg,add_assoc,norm_add_eq_max_of_norm_ne_norm lt.ne',
      max_eq_left lt.le,norm_pow]
  exact ⟨norm_ne_zero_iff.mp (eq.trans_ne (pow_ne_zero _ (zero_lt_one.trans h).ne')),t,eq⟩

open WithZero in
theorem odd_size : ∃ π : K, ¬ SquareSize π := by
  obtain ⟨π,h,_⟩ := LocalHamilton.uniformizer v
  refine ⟨π.val,?_⟩
  rintro ⟨k,e⟩
  rw [← norm_pow] at e
  have val := le_antisymm (Valued.toNormedField.norm_le_iff.mp e.le)
    (Valued.toNormedField.norm_le_iff.mp e.ge)
  rw [h,map_pow] at val
  have ne : Valued.v k ≠ 0 := by
    intro z
    rw [z,zero_pow (by decide : 2 ≠ 0)] at val
    exact exp_ne_zero val
  rw [← exp_log ne,← exp_nsmul,exp_inj] at val
  simp only [nsmul_eq_mul,Nat.cast_ofNat] at val
  omega

end
end ACSP.LocalQuaternion

