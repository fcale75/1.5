import ACSP.TensorEvaluation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Two criteria for recovering cohomology by restriction

The first needs only surjectivity of the external product. The second
uses the existence of elementary products and an upper bound on dimension.
Both use the usual restriction formula for an elementary product. -/
namespace ACSP.Arithmetic.HamiltonSplit.LocalFunctions.Slices
noncomputable section
open TensorProduct Module
variable {k X W Z : Type} [Field k] [AddCommGroup X] [AddCommGroup W] [Module k W]
    [AddCommGroup Z] [Module k Z] {R : LocalFunctions k X} {F : Frame k X}
    {U : Submodule k W} {res : Z →ₗ[k] (X → W)}

theorem restrict_tensor (e : R.sections F ⊗[k] U →ₗ[k] Z)
    (ev : ∀ s w x, res (e (s ⊗ₜ[k] w)) x = s.val x • w.val) :
    res.comp e = R.tensorRestrictions F U := by
  apply TensorProduct.ext'
  intro s w
  exact funext (ev s w)

def ofProducts (nz : ∃ w ∈ U, w ≠ 0) (e : R.sections F ⊗[k] U →ₗ[k] Z)
    (onto : Function.Surjective e)
    (ev : ∀ s w x, res (e (s ⊗ₜ[k] w)) x = s.val x • w.val) :
    R.Slices F Z W where
  second := U
  nz := nz
  res := res
  inj := by
    intro a b h
    obtain ⟨u,rfl⟩ := onto a
    obtain ⟨v,rfl⟩ := onto b
    apply congrArg e
    apply R.tensorRestrictions_injective F U
    rw [← restrict_tensor e ev]
    exact h
  image := by
    rw [← R.tensorRestrictions_image F U,← restrict_tensor e ev,LinearMap.range_comp,
      LinearMap.range_eq_top.mpr onto,Submodule.map_top]

def ofBound [FiniteDimensional k Z] (nz : ∃ w ∈ U, w ≠ 0)
    (pure : ∀ (s : R.sections F) (w : W), w ∈ U → ∃ z, res z = fun x => s.val x • w)
    (bound : finrank k Z ≤ finrank k (R.sections F) * finrank k U) :
    R.Slices F Z W := by
  have le : LinearMap.range (R.tensorRestrictions F U) ≤ LinearMap.range res := by
    rw [R.tensorRestrictions_image]
    apply Submodule.span_le.mpr
    rintro _ ⟨s,w,hw,rfl⟩
    exact pure s w hw
  have dim : finrank k Z ≤ finrank k (LinearMap.range (R.tensorRestrictions F U)) := by
    rw [LinearMap.finrank_range_of_inj (R.tensorRestrictions_injective F U),
      Module.finrank_tensorProduct]
    exact bound
  have eq := Submodule.eq_of_le_of_finrank_le le (res.finrank_range_le.trans dim)
  refine ⟨U,nz,res,?_,eq.symm.trans (R.tensorRestrictions_image F U)⟩
  rw [eq] at dim
  have h := res.finrank_range_add_finrank_ker
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))

end
end ACSP.Arithmetic.HamiltonSplit.LocalFunctions.Slices
