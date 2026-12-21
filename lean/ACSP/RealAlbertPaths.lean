import ACSP.ProductLocalPaths
import ACSP.AlbertMatrixEntries
import ACSP.IsometryPencil

/-! # Local path connectedness of the real Albert groups -/
namespace ACSP.Cayley.Double.LocalAlbert
open Topology Module
open scoped Matrix.Norms.Elementwise
noncomputable section
attribute [local instance] group
variable {O : Type} [NormedEntries O] [NormedSpace ℝ O] [StarRing O]
    [IsScalarTower ℝ O O] [SMulCommClass ℝ O O] [FiniteDimensional ℝ O]
    {d : ℝˣ} {S : ScalarStar ℝ O}
local notation "J" => space (weights d) S
local notation "G" => automorphisms (weights d) S
local notation "A" => (J →L[ℝ] J)

def endomorphism (g : G) : A := LinearMap.toContinuousLinearMap g.val.toLinearMap

variable (d S)
theorem endomorphism_embedding :
    IsEmbedding (endomorphism (d := d) (S := S)) := by
  have h := albert_topology (d := d) (S := S) induced
  have c : Continuous (endomorphism (d := d) (S := S)) := by
    apply continuous_clm_apply.mpr
    intro x
    exact (continuous_apply x).comp h.continuous
  have ev : Continuous (fun a : A => fun x => a x) :=
    continuous_pi fun x => continuous_id.clm_apply continuous_const
  refine ⟨IsInducing.of_comp c ev h,?_⟩
  intro g k e
  exact Subtype.ext (LinearEquiv.ext fun x => DFunLike.congr_fun e x)

private theorem complete_space (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : CompleteSpace E := FiniteDimensional.complete ℝ E

theorem locally_path_connected :
    LocallyPathConnectedSpace G := by
  have : CompleteSpace J := complete_space (J)
  apply RealProduct.local_paths (jordanProduct d S).mul _ (endomorphism_embedding d S) rfl
  · intro g x y
    rw [jordanProduct_apply,jordanProduct_apply]
    exact preserve g x y
  intro a b ab ba h
  let u : J ≃ₗ[ℝ] J := LinearEquiv.ofLinearMap a.toLinearMap b.toLinearMap
    (by ext x : 1; exact DFunLike.congr_fun ab x)
    (by ext x : 1; exact DFunLike.congr_fun ba x)
  have e : u ∈ G := by
    intro x
    have f := h x x
    rw [jordanProduct_apply,jordanProduct_apply,jordan_self,jordan_self] at f
    exact f
  exact ⟨⟨u,e⟩,rfl⟩

end
end ACSP.Cayley.Double.LocalAlbert
