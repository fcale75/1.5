import ACSP.OddTowerSplitChart
import ACSP.OneSplitPlace

/-!
# Approximation at one split place

Use the topology of the matrix algebra over the completion. Density
of the ground field suffices for quaternionic norm approximation.
-/
namespace ACSP.Hermitian.QuaternionModel.SplitAtPlace
open Sp Module SplitUnitary Topology Matrix Filter
open scoped Matrix Matrix.Norms.Operator
noncomputable section

variable {F D P I : Type} [Field F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} [Fintype I] [DecidableEq I] (d : I → Fˣ)
    [NontriviallyNormedField P] (v : SplitAtPlace B P)

def singleMap : D →+* (Unit → B.Local v.σ) := RingHom.pi fun _ => B.toLocal v.σ

theorem single_star (x : D) : v.singleMap (star x) = star (v.singleMap x) :=
  funext fun _ => B.local_star v.σ x

theorem single_dense [CompleteSpace P] (h : DenseRange v.σ) :
    letI := matrixNorm v.δ
    DenseRange v.singleMap := by
  let := matrixNorm v.δ
  let := matrixAlgebra v.δ
  let a := (B.localModel v.σ).vector
  let f := fun x : Fin 4 → P => fun _ : Unit => a x
  have full : Function.Surjective f := by
    intro y
    exact ⟨a.symm (y ()),funext fun _ => a.apply_symm_apply _⟩
  have c : Continuous f := continuous_pi fun _ => a.toLinearMap.continuous_of_finiteDimensional
  apply DenseRange.of_comp (g := B.vector)
  have eq : v.singleMap ∘ B.vector = f ∘ Pi.map (fun _ : Fin 4 => v.σ) :=
    funext fun x => funext fun _ => B.local_vector v.σ x
  rw [eq]
  exact full.denseRange.comp (DenseRange.piMap fun _ => h) c

theorem single_topology [TopologicalSpace D] :
    letI := matrixNorm v.δ
    IsInducing v.singleMap →
    TopologicalSpace.induced (B.hermitian d).matrix inferInstance =
      TopologicalSpace.induced (v.splitMap d) inferInstance := by
  let := matrixNorm v.δ
  intro ind
  let U := fun g : GroupSp I P => fun _ : Unit =>
    (((v.rowsAt d).equiv g).val : (I → B.Local v.σ) → I → B.Local v.σ)
  have emb : IsEmbedding U := IsEmbedding.of_comp
    (continuous_pi fun _ => (v.action_embedding d).continuous)
    (continuous_apply ()) (v.action_embedding d)
  refine matrix_topology (v.splitMap d) U ind emb.isInducing ?_
  intro g _
  simp only [U,splitMap,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulEquiv.apply_symm_apply]
  rfl

variable [CharZero P] [CharZero F] [CompleteSpace P]

theorem single_approximation (h : DenseRange v.σ) :
    letI := matrixNorm v.δ
    letI : TopologicalSpace D := TopologicalSpace.induced v.singleMap inferInstance
    NormApproximation D := by
  let := matrixNorm v.δ
  let := matrixAlgebra v.δ
  have := matrixComplete v.δ
  have := matrixStar v.δ v.adj
  let _ : TopologicalSpace D := TopologicalSpace.induced v.singleMap inferInstance
  have : CharZero (B.Local v.σ) := by
    constructor
    intro a b eq
    apply Nat.cast_injective (R := P)
    apply (algebraMap P (B.Local v.σ)).injective
    rwa [map_natCast,map_natCast]
  exact approximate_norm (v.single_dense h) v.single_star B.comm B.nontriv
    (fun _ => (B.localModel v.σ).comm) (fun _ => (B.localModel v.σ).scalar)
    (fun _ => P) (IsInducing.induced _)

end
end ACSP.Hermitian.QuaternionModel.SplitAtPlace

