import ACSP.LocalPower
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# A uniform inverse on invariant linear subspaces

If the strict derivative at a fixed point is a nonzero scalar, the
inverse function theorem has the same radius on every closed linear
subspace through that point preserved by the map. The bound for the
inverse of the derivative is independent of the subspace.
-/
namespace ACSP.LocalPower
open Filter Topology Metric Set
open scoped NNReal
noncomputable section
variable {K E : Type*} [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E]
    [CompleteSpace E] {e : E} {c : K} {f : E → E}

theorem uniform_inverse (hc : c ≠ 0) (fix : f e = e)
    (d : HasStrictFDerivAt f (c • ContinuousLinearMap.id K E) e)
    {U : Set E} (hU : U ∈ 𝓝 e) :
    ∀ᶠ x in 𝓝 e, ∀ S : Submodule K E, IsClosed (S : Set E) → e ∈ S → x ∈ S →
      MapsTo f S S → ∃ y ∈ U, y ∈ S ∧ f y = x := by
  let δ : ℝ≥0 := ‖c‖₊ / 2
  have pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have dp : 0 < δ := by
    change (0 : ℝ) < (δ : ℝ)
    simpa [δ] using half_pos pos
  obtain ⟨A,hA,bound⟩ := d.approximates_deriv_on_nhds (Or.inr dp)
  obtain ⟨r,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem hA hU)
  have rad : 0 < (‖c⁻¹‖⁻¹ - (δ : ℝ)) * r := by
    rw [norm_inv,inv_inv]
    apply mul_pos _ hr
    simpa [δ] using sub_pos.mpr (half_lt_self pos)
  filter_upwards [closedBall_mem_nhds e rad] with x hx
  intro S hS he hs stable
  have : CompleteSpace S := @IsClosed.completeSpace_coe E _ _ S hS
  let b : S := ⟨e,he⟩
  let g : S → S := fun y => ⟨f y,stable y.property⟩
  let L := c • ContinuousLinearMap.id K S
  let R : L.NonlinearRightInverse :=
    { toFun := fun y => c⁻¹ • y
      nnnorm := ‖c⁻¹‖₊
      bound' y := (norm_smul _ y).le
      right_inv' y := smul_inv_smul₀ hc y }
  have h : ApproximatesLinearOn g L (closedBall b r) δ := by
    intro u hu v hv
    exact bound u (sub hu).1 v (sub hv).1
  have gb : g b = b := Subtype.ext fix
  have onto := h.surjOn_closedBall_of_nonlinearRightInverse R hr.le (Set.Subset.refl _)
  rw [gb] at onto
  obtain ⟨y,hy,eq⟩ := onto (show (⟨x,hs⟩ : S) ∈
    closedBall b (((R.nnnorm : ℝ)⁻¹ - (δ : ℝ)) * r) from hx)
  exact ⟨y,(sub hy).2,y.property,congrArg Subtype.val eq⟩

end
end ACSP.LocalPower
