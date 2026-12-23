import ACSP.DihedralOppositeShears

/-! # Moving the two families to a given coordinate pair -/
namespace ACSP.Sp.RankOne
open Matrix Module
open scoped Matrix
noncomputable section
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]

variable {p : ℕ} [Fact p.Prime] {L : Type} [Fintype L] [DecidableEq L]
    {ρ : GroupSp I ℚ_[p] →* GroupSp L ℚ_[p]}
    (hr : PreservesRelations ρ) (ct : Continuous ρ) (i : I) (j : L)

include hr ct i in
theorem PreservesRelations.coordinate :
    ∃ g : GroupSp L ℚ_[p],
      let f := (MulAut.conj g).toMonoidHom.comp ρ
      (∀ t, x j t ∈ f.range) ∧ (∀ t, y j t ∈ f.range) := by
  obtain ⟨u,v,nz,hu,hv⟩ := hr.opposite ct i
  let b := (form v u)⁻¹
  have p₁ : form (b • v) u = form (dualAxis j ℚ_[p]) (axis j ℚ_[p]) := by
    rw [form_smul,axis_pair,inv_mul_cancel₀ nz]
  obtain ⟨g,gu,gv⟩ := move_pair p₁ (by rw [axis_pair]; exact one_ne_zero)
  refine ⟨g,?_⟩
  intro f
  constructor
  · intro t
    obtain ⟨z,hz⟩ := hu (-t)
    refine ⟨z,?_⟩
    change g * ρ z * g⁻¹ = x j t
    rw [hz,transv_conj,gu,axis_x]
  intro t
  obtain ⟨z,hz⟩ := hv (b^2*t)
  refine ⟨z,?_⟩
  change g * ρ z * g⁻¹ = y j t
  rw [hz,← transv_smul,transv_conj,gv,axis_y]

end
end ACSP.Sp.RankOne
