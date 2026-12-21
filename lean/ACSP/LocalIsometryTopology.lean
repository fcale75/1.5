import ACSP.LocalIsometry
import ACSP.AdelicGroups

/-! # Local isometries form a closed set of matrices -/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel Module Topology
noncomputable section
variable {K D I : Type} [Field K] [Ring D] [StarRing D] [Algebra K D]
    [Fintype I] [DecidableEq I] (B : QuaternionModel K D) (d : I → Kˣ)
local notation "V" => (I → D)
local notation "H" => B.hermitian d
local notation "G" => LocalIsometry B d
local notation "e" => Pi.basisFun D I

namespace LocalIsometry
variable [TopologicalSpace D]

instance : TopologicalSpace G := TopologicalSpace.induced (rows (B := B) (d := d)) inferInstance

theorem embedding : IsEmbedding (rows (B := B) (d := d)) :=
  ⟨IsInducing.induced _,rows_injective⟩

instance [T2Space D] : T2Space G := (embedding B d).t2Space

instance [TotallyDisconnectedSpace D] : TotallyDisconnectedSpace G where
  isTotallyDisconnected_univ := isTotallyDisconnected_of_image
    (embedding B d).continuous.continuousOn (embedding B d).injective
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)

variable [IsTopologicalRing D] {X : Type} [TopologicalSpace X]

omit [StarRing D] [DecidableEq I] in
theorem evaluate_ct {m : X → I → I → D} {x : X → V}
    (cm : Continuous m) (cx : Continuous x) :
    Continuous (fun t => evaluate (m t) (x t)) := by
  apply continuous_pi
  intro j
  simp only [evaluate_apply]
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp cx).mul ((continuous_apply_apply i j).comp cm)

theorem action : Continuous (fun z : G × V => act z.1 z.2) := by
  simp_rw [← evaluate_rows]
  exact evaluate_ct ((embedding B d).continuous.comp continuous_fst) continuous_snd

theorem inducing : IsInducing (act (B := B) (d := d)) := by
  have ct : Continuous (act (B := B) (d := d)) :=
    continuous_pi fun x => (action B d).comp (continuous_id.prodMk continuous_const)
  have read : Continuous (fun f : V → V => fun i => f (e i)) :=
    continuous_pi fun i => continuous_apply (e i)
  exact IsInducing.of_comp ct read (embedding B d).toIsInducing

variable [ContinuousStar D]

omit [DecidableEq I] in
theorem form_ct {x y : X → V} (a : Continuous x) (b : Continuous y) :
    Continuous (fun t => (H).h (x t) (y t)) :=
  continuous_finsetSum _ fun i _ =>
    (((continuous_apply i).comp a).mul continuous_const).mul ((continuous_apply i).comp b).star

omit [DecidableEq I] in
theorem adjoint_ct : Continuous (adjoint B d) :=
  continuous_pi fun _ => continuous_pi fun j =>
    (form_ct B d continuous_const (continuous_apply j)).mul continuous_const

instance : IsTopologicalGroup G where
  continuous_mul := by
    apply (embedding B d).continuous_iff.mpr
    apply continuous_pi
    intro i
    exact (action B d).comp (continuous_fst.prodMk
      (((continuous_apply i).comp (embedding B d).continuous).comp continuous_snd))
  continuous_inv := by
    apply (embedding B d).continuous_iff.mpr
    simp only [Function.comp_def,inverse]
    exact (adjoint_ct B d).comp (embedding B d).continuous

variable [T2Space D]

theorem closed : IsClosedEmbedding (rows (B := B) (d := d)) := by
  refine ⟨embedding B d,?_⟩
  change IsClosed {m | m ∈ Set.range (rows (B := B) (d := d))}
  simp only [range_rows,Set.ofPred_and,Set.ofPred_forall]
  refine IsClosed.inter (isClosed_iInter fun x => isClosed_eq ?_ continuous_const)
    (IsClosed.inter (isClosed_iInter fun x => isClosed_eq ?_ continuous_const)
      (isClosed_iInter fun x => isClosed_iInter fun y => isClosed_eq ?_ continuous_const))
  · exact evaluate_ct (adjoint_ct B d) (evaluate_ct continuous_id continuous_const)
  · exact evaluate_ct continuous_id (evaluate_ct (adjoint_ct B d) continuous_const)
  · exact form_ct B d (evaluate_ct continuous_id continuous_const) (evaluate_ct continuous_id continuous_const)

instance [SigmaCompactSpace D] : SigmaCompactSpace G :=
  (closed B d).sigmaCompactSpace

end LocalIsometry
end
end ACSP.Arithmetic
