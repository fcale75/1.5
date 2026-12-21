import ACSP.SphericalFixed

/-! # Contraction and generation by a uniformizer -/
namespace ACSP.LocalGroups.Norms
open NumberField IsDedekindDomain HeightOneSpectrum Matrix FiniteIdeles ClassSet IsLocalRing
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F] {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {N : Norms (F := F) L} {U : OpenSubgroup L.H}
    {p r : HeightOneSpectrum (𝓞 F)}


open Weil Neighbor
variable {k X : Type} [Field k] [AddCommGroup X] [Module k X] {σ : L.H →* X ≃ₗ[k] X}
    {v : HeightOneSpectrum (𝓞 F)}


open WithZero Filter
attribute [local instance] Hermitian.PrimeTopology.field Hermitian.PrimeTopology.charZero

theorem contract_uniformizer (π : (v.adicCompletion F)ˣ)
    (hπ : Valued.v π.val = exp (-1 : ℤ)) (t : v.adicCompletion F) :
    ∀ᶠ n : ℕ in atTop, π.val^n * t ∈ v.adicCompletionIntegers F := by
  by_cases e : t = 0
  · simp [e]
  let a := log (Valued.v t)
  have eq : Valued.v t = exp a := (exp_log (Valued.v.ne_zero_iff.mpr e)).symm
  filter_upwards [eventually_ge_atTop a.toNat] with n hn
  change Valued.v (π.val^n*t) ≤ 1
  rw [map_mul,map_pow,hπ,eq,← exp_nsmul,nsmul_eq_mul,← exp_add,← exp_zero (M := ℤ),exp_le_exp]
  omega

theorem generator_uniformizer (π : (v.adicCompletion F)ˣ)
    (hπ : Valued.v π.val = exp (-1 : ℤ)) (a : (v.adicCompletion F)ˣ) :
    ∃ n : ℤ, ∃ u : (v.adicCompletion F)ˣ, u.val ∈ v.adicCompletionIntegers F ∧
      u.inv ∈ v.adicCompletionIntegers F ∧ a = π^n * u := by
  let n := log (Valued.v a.val)
  let u := π^n * a
  have eq : Valued.v a.val = exp n := (exp_log (Valued.v.ne_zero_iff.mpr a.ne_zero)).symm
  have e : Valued.v u.val = 1 := by
    unfold u
    rw [Units.val_mul,Units.val_zpow_eq_zpow_val,map_mul,map_zpow₀,hπ,eq,← exp_zsmul,
      ← exp_add,zsmul_eq_mul,Int.cast_id,mul_neg_one,neg_add_cancel,exp_zero]
  refine ⟨-n,u,e.le,?_,by rw [zpow_neg]; exact (inv_mul_cancel_left _ _).symm⟩
  change Valued.v (u⁻¹).val ≤ 1
  rw [Units.val_inv_eq_inv_val u,map_inv₀,e,inv_one]

end
end ACSP.LocalGroups.Norms
