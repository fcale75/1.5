import ACSP.AlbertOperator
import Mathlib.Topology.Instances.Matrix

/-! # The topology on automorphisms of a local Albert algebra -/
namespace ACSP.Cayley.Double
open Matrix Module Topology
open scoped Matrix Matrix.Norms.Elementwise
noncomputable section
variable {K O I : Type} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
    [NormedEntries O] [NormedSpace K O] [StarRing O] [IsScalarTower K O O]
    [SMulCommClass K O O] [FiniteDimensional K O] {d : Kˣ} {S : ScalarStar K O}
    [Fintype I] [DecidableEq I] (b : Basis I K (space (weights d) S))
local notation "J" => space (weights d) S
local notation "G" => automorphisms (weights d) S

namespace LocalAlbert

scoped instance : TopologicalSpace G :=
  TopologicalSpace.induced (fun g : G => fun x : J => (g.val x).val) inferInstance

omit [CompleteSpace K] [CharZero K] [FiniteDimensional K O] in
theorem induced : IsInducing (fun g : G => fun x : J => (g.val x).val) :=
  IsInducing.induced _

def mat : G →* Matrix I I K where
  toFun g := LinearMap.toMatrix b b g.val.toLinearMap
  map_one' := LinearMap.toMatrix_id b
  map_mul' g h := LinearMap.toMatrix_comp b b b g.val.toLinearMap h.val.toLinearMap

omit [CompleteSpace K] [CharZero K] [FiniteDimensional K O] in
theorem entry (g : G) (i j : I) : mat b g i j = b.coord i (g.val (b j)) :=
  LinearMap.toMatrix_apply b b _ _ _

omit [CompleteSpace K] [CharZero K] [FiniteDimensional K O] in
theorem injective : Function.Injective (mat b) := by
  intro g h e
  have eq : g.val.toLinearMap = h.val.toLinearMap := (LinearMap.toMatrix b b).injective e
  exact Subtype.ext (LinearEquiv.ext fun x => LinearMap.congr_fun eq x)

def fromMatrix := (LinearMap.toMatrix b b).symm

omit [CharZero K] [IsScalarTower K O O] [SMulCommClass K O O] [FiniteDimensional K O] in
theorem read (x : J) : Continuous (fun a => fromMatrix b a x) :=
  ((fromMatrix b).toLinearMap.flip x).continuous_of_finiteDimensional

omit [CompleteSpace K] [CharZero K] [FiniteDimensional K O] in
theorem read_mat (g : G) : fromMatrix b (mat b g) = g.val.toLinearMap :=
  (LinearMap.toMatrix b b).symm_apply_apply _

omit [CharZero K] in
theorem embedding : IsEmbedding (mat b) := by
  have top := albert_topology (d := d) (S := S) induced
  have ct : Continuous (mat b) := by
    apply continuous_matrix
    intro i j
    simp only [entry]
    exact (b.coord i).continuous_of_finiteDimensional.comp
      ((continuous_apply _).comp top.continuous)
  have inv : Continuous (fun a => fun x => fromMatrix b a x) :=
    continuous_pi fun x => read b x
  refine ⟨IsInducing.of_comp ct inv ?_,injective b⟩
  simpa only [Function.comp_def,read_mat,LinearEquiv.coe_coe] using top

omit [CharZero K] in
theorem group : IsTopologicalGroup G := by
  let c := Module.finBasis K J
  have emb := embedding c
  refine { continuous_mul := ?_, continuous_inv := ?_ }
  · apply emb.continuous_iff.mpr
    simp only [Function.comp_def,map_mul]
    exact (emb.continuous.comp continuous_fst).mul (emb.continuous.comp continuous_snd)
  · apply emb.continuous_iff.mpr
    have eq (g : G) : mat c g⁻¹ = (mat c g)⁻¹ :=
      (Matrix.inv_eq_left_inv (by rw [← map_mul,inv_mul_cancel,map_one])).symm
    simp only [Function.comp_def,eq]
    apply continuous_iff_continuousAt.mpr
    intro g
    have h : ContinuousAt (fun a => a⁻¹) (mat c g) := by
      apply continuousAt_matrix_inv
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (g.val.isUnit_det c c).ne_zero
    exact h.comp emb.continuous.continuousAt

end LocalAlbert
end
end ACSP.Cayley.Double
