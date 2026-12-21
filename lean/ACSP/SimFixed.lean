import ACSP.SimNext
import ACSP.EquivariantSection
import ACSP.LowSubmodule

/-!
# The special linear action on invariants at depth 2q+2

The group at depth 2q+1 acts through the image of its leading
coefficient in a product of additive matrix groups. No choice of
lifts of individual matrices is needed.
-/
namespace ACSP.Picard.Sim
open Matrix Frequency
noncomputable section

variable {k I V : Type} [Field k] [AddCommGroup V] [Module k V]
    {t : ℕ} [Fact t.Prime] (q : ℕ) (ρ : GroupAt ℚ_[t] I →* V ≃ₗ[k] V)

def fixed : Submodule k V where
  carrier := {v | ∀ g ∈ P t I (2*q+1), ρ g v = v}
  zero_mem' _ _ := map_zero _
  add_mem' := by intro x y hx hy g hg; rw [map_add,hx g hg,hy g hg]
  smul_mem' := by intro c v hv g hg; rw [map_smul,hv g hg]

theorem stable (h : J t I q) (v : V) (mem : v ∈ fixed q ρ) :
    (ρ.comp (inclusion t I q)) h v ∈ fixed q ρ := by
  intro g hg
  let z := inclusion t I q h
  have e : ρ (z⁻¹ * g * z) v = v := mem _ (normal_next h g hg)
  change ρ g (ρ z v) = ρ z v
  calc
    _ = ρ z (ρ (z⁻¹ * g * z) v) := by
      rw [← LinearEquiv.mul_apply,← map_mul,← LinearEquiv.mul_apply,← map_mul,
        ← mul_assoc z,mul_inv_cancel_left]
    _ = _ := by rw [e]

def act : J t I q →* (fixed q ρ) ≃ₗ[k] (fixed q ρ) :=
  Shear.restrict (ρ.comp (inclusion t I q)) _ (stable q ρ)

theorem red_kernel : (red t I q).ker ≤ (act q ρ).ker := by
  intro h hh
  apply MonoidHom.mem_ker.mpr
  apply LinearEquiv.ext
  intro v
  exact Subtype.ext (v.property _ (next_reduction hh))

theorem finite_action [Finite I] (tk : (t:k) ≠ 0) :
    ∃ (L : Type) (_ : Group L) (_ : Finite L) (π : J t I q →* L)
      (a : L →* (fixed q ρ) ≃ₗ[k] (fixed q ρ)), Function.Surjective π ∧
      (Nat.card L : k) ≠ 0 ∧ ∀ h, a (π h) = act q ρ h := by
  let f := red t I q
  let π := f.rangeRestrict
  have surj : Function.Surjective π := f.rangeRestrict_surjective
  have le : π.ker ≤ (act q ρ).ker :=
    fun _ h => red_kernel q ρ (MonoidHom.mem_ker.mpr (congrArg Subtype.val (MonoidHom.mem_ker.mp h)))
  let a := π.liftOfSurjective surj ⟨act q ρ,le⟩
  refine ⟨f.range,_,inferInstance,π,a,surj,order_unit (fun x => ⟨t,tk,?_⟩),
    fun h => MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨_,le⟩ h⟩
  apply Subtype.ext
  rw [Subgroup.coe_pow,Subgroup.coe_one]
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow,← Nat.cast_smul_eq_nsmul (ZMod t),ZMod.natCast_self,zero_smul]
  rfl

end
end ACSP.Picard.Sim
