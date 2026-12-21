import ACSP.WildTraceRegular
import ACSP.ToralReciprocityChoice

/-! # Geometric and arithmetic parameters satisfy the same genericity test

Inverting a toral parameter exchanges opposite roots. This checks the
cohomological criterion on all roots, and the full Weyl stabilizer. -/
namespace ACSP.Picard.Sim
open Matrix LocalInertia ClassSet Weil
open scoped Matrix
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime]
local notation "T" => Torus ℚ_[t] I
local notation "G" => GroupAt ℚ_[t] I
local notation "W" => weil t


theorem dual_torus_parameter (r : (W) →* Torus k I) :
    dualGroup.comp (diag.comp r) = diag.comp r⁻¹ :=
  MonoidHom.ext fun w => dual_diag (r w)

theorem WeilRegular.inverse {r : (W) →* Torus k I} (h : WeilRegular r) :
    WeilRegular r⁻¹ := by
  refine ⟨h.smooth.inv,?_,?_,?_,?_,?_⟩
  · intro i U _
    obtain ⟨V,compl,act⟩ := diagonal_complement U
    exact ⟨V,compl,fun w => act (fun j => ((r⁻¹ w).2 i j).val)⟩
  · obtain ⟨w,hw,ne⟩ := h.ramified
    exact ⟨w,hw,by rw [MonoidHom.inv_apply,map_inv]; exact inv_ne_one.mpr ne⟩
  · intro i σ fix
    apply h.weyl i σ
    intro j
    exact MonoidHom.ext fun w => inv_injective (DFunLike.congr_fun (fix j) w)
  · intro η eq
    have reg : RegularCharacter η⁻¹ := by
      apply h.regular
      intro i j w hw
      rw [MonoidHom.inv_apply,← eq i j w hw]
      exact (inv_inv _).symm
    intro g hg e
    exact reg g hg (fun a b rel => congrArg Inv.inv (e a b rel))
  intro α root
  have eq : α.comp r⁻¹ = (α⁻¹).comp r := MonoidHom.ext fun w => map_inv α (r w)
  rw [eq]
  exact h.generic _ root.inverse

end
end ACSP.Picard.Sim
