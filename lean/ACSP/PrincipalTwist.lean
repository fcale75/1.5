import ACSP.NormKernelTwist
import ACSP.DivisionRadius
import ACSP.DivisionBall

/-! # Recognizing depth zero up to a norm twist on the norm-one group -/
namespace ACSP.ClassSet
open Weil
noncomputable section
variable {D Y K N : Type} [NormedDivisionRing D] [IsUltrametricDist D]
    [CommGroup N] [Field K] [IsAlgClosed K] [AddCommGroup Y] [Module K Y]
    {π : Dˣ →* Y ≃ₗ[K] Y} {W : Submodule K Y} [FiniteDimensional K W]

def principalSubgroup (D : Type) [NormedDivisionRing D] [IsUltrametricDist D] : Subgroup Dˣ where
  carrier := principalUnits D
  one_mem' := by simp [principalUnits]
  mul_mem' := by
    intro x y hx hy
    change ‖x.val * y.val - 1‖ < 1
    rw [show x.val * y.val - 1 = (x.val - 1) * y.val + (y.val - 1) by
      rw [sub_mul,one_mul,sub_add_sub_cancel]]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans_lt
    apply max_lt _ hy
    rw [norm_mul,small_unit (x := y.val) hy,mul_one]
    exact hx
  inv_mem' := by
    intro x hx
    change ‖(x⁻¹).val - 1‖ < 1
    rw [show (x⁻¹).val - 1 = -((x⁻¹).val * (x.val - 1)) by
      rw [mul_sub,mul_one,Units.inv_mul,neg_sub],norm_neg,norm_mul,
      Units.val_inv_eq_inv_val,norm_inv,small_unit (x := x.val) hx,
      inv_one,one_mul]
    exact hx

theorem norm_twist_iff (stable : Stable π W) (ne : W ≠ ⊥)
    (irr : ∀ Z ≤ W, Stable π Z → Z ≠ ⊥ → Z = W) (ν : Dˣ →* N) :
    (∃ χ : N →* Kˣ, DivisionDepthZero π W (χ.comp ν)) ↔
    ∃ v ∈ W, v ≠ 0 ∧ ∀ d ∈ principalUnits D, ν d = 1 → π d v = v := by
  constructor
  · rintro ⟨χ,h⟩
    obtain ⟨v,hv,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
    refine ⟨v,hv,nz,fun d hd nd => ?_⟩
    simpa only [MonoidHom.comp_apply,nd,map_one,Units.val_one,one_smul] using
      h.fixed stable irr hv hd
  rintro ⟨v,hv,nz,fix⟩
  obtain ⟨χ,eq⟩ := twist_of_fixed_norm_kernel (H := principalSubgroup D)
    (ν := ν) stable irr (fun g _ hd => principal_conjugate g hd) hv nz fix
  exact ⟨χ,fun _ _ lt => ⟨v,hv,nz,fun d hd => eq d (hd.trans lt) v hv⟩⟩

end
end ACSP.ClassSet
