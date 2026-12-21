import ACSP.SplitSpecial
import ACSP.SplitLevel

/-!
# The topology on the split special unitary group

Continuity follows from the columns and the contragredient formula.
Reading those columns back in the given basis recovers the two
matrices and then the first projection.
-/
namespace ACSP.SplitUnitary
open Hermitian Hermitian.Form Topology Matrix Module
open scoped Matrix

variable {P : Type*} [Field P] [TopologicalSpace P] [IsTopologicalRing P]
    {I : Type*} [DecidableEq I] [Fintype I] (G : GL I P)

theorem continuous_pair :
    Continuous (fun X : SpecialLinearGroup I P => (graph G X).val) := by
  have a : Continuous (fun X : SpecialLinearGroup I P => X.val) := continuous_subtype_val
  have h : Continuous (fun X : SpecialLinearGroup I P => (dual G X).val) :=
    (continuous_const.matrix_mul (a.comp continuous_inv).matrix_transpose).matrix_mul continuous_const
  exact continuous_matrix fun i j => (a.matrix_elem i j).prodMk (h.matrix_elem i j)

theorem embedding_pair : IsEmbedding (fun X : SpecialLinearGroup I P => (graph G X).val) := by
  have c : Continuous (fun M : Matrix I I (P × P) => M.map Prod.fst) :=
    continuous_matrix fun i j => (continuous_apply_apply i j).fst
  apply IsEmbedding.of_comp (continuous_pair G) c
  exact IsEmbedding.subtypeVal

namespace Coordinates

variable {D V : Type*} [Ring D] [StarRing D] [AddCommGroup V] [Module D V]
    [TopologicalSpace D] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul D V]
    {H : Form D V} {ι : P × P →+* D} {b : Basis (Fin 3) D V} {G : GL (Fin 3) P}
    (C : Coordinates H ι b G)

theorem continuous_action (ci : Continuous ι) :
    Continuous (fun X => (C.inclusion X).val : SpecialLinearGroup (Fin 3) P → V → V) := by
  have ct (j : Fin 3) : Continuous (fun X => (C.inclusion X).val (b j)) := by
    simp_rw [C.apply_basis]
    exact continuous_finsetSum _ fun i _ =>
      (ci.comp ((continuous_pair G).matrix_elem i j)).smul continuous_const
  apply continuous_pi
  intro x
  change Continuous (fun X => (C.inclusion X).val x)
  rw [← b.sum_repr x]
  simp only [map_sum,map_smul]
  exact continuous_finsetSum _ fun i _ => continuous_const.smul (ct i)

theorem embedding_action (ei : IsEmbedding ι) (cb : Continuous b.equivFun) :
    IsEmbedding (fun X => (C.inclusion X).val : SpecialLinearGroup (Fin 3) P → V → V) := by
  let M := fun f : V → V => Matrix.of fun i j => b.equivFun (f (b j)) i
  have cm : Continuous M := continuous_matrix fun i j =>
    (continuous_apply i).comp (cb.comp (continuous_apply (b j)))
  apply IsEmbedding.of_comp (C.continuous_action ei.continuous) cm
  have e : (M ∘ fun X => ((C.inclusion X).val : V → V)) =
      (fun X => (graph G X).val.map ι) := by
    funext X
    ext i j
    exact coordinate ι b (graph G X) i j
  rw [e]
  exact ei.matrix_map.comp (embedding_pair G)

end Coordinates
end ACSP.SplitUnitary
