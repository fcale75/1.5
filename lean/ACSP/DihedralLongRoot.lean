import ACSP.BlockPlace
import ACSP.DihedralPlaneClass
import ACSP.ShearFixed

/-! # The subgroup of a single symplectic pair in a quaternionic block -/
namespace ACSP.Sp
open Matrix Topology Kernel
open scoped Matrix
noncomputable section
variable {I P : Type} [Fintype I] [DecidableEq I] [Field P]
    [TopologicalSpace P] [IsTopologicalRing P]

theorem ActsOnPair.continuous {i : I} {f : SpecialLinearGroup (Fin 2) P →* GroupSp I P}
    (h : ActsOnPair i f) : Continuous f := by
  apply IsEmbedding.subtypeVal.isInducing.continuous_iff.mpr
  apply continuous_matrix
  intro j l
  let x := basis P l
  have c (a : I) : Continuous (fun g => pairAt a (act (f g) x)) := by
    have hf (g) := h g x a
    simp only [hf]
    by_cases e : a = i
    · simp only [ite_eq_left e]
      exact continuous_subtype_val.matrix_mulVec continuous_const
    simp only [ite_eq_right e]
    exact continuous_const
  have ct : Continuous (fun g => act (f g) x j) := by
    cases j with
    | inl a => exact (continuous_apply 0).comp (c a)
    | inr a => exact (continuous_apply 1).comp (c a)
  simp only [act,x,basis,mulVec_single_one] at ct
  exact ct

/-- The precise local restriction input, in coordinates, from Moore
(Theorem 10.5 and Corollary 1). -/
def LongRootRestriction (I P : Type) [Fintype I] [DecidableEq I] [Field P]
    [TopologicalSpace P] [IsTopologicalRing P] : Prop :=
  ∀ (i : I) (f : SpecialLinearGroup (Fin 2) P →* GroupSp I P) (h : ActsOnPair i f),
    Function.Injective (planeRestriction f h.continuous)

end
end ACSP.Sp

namespace ACSP.Hermitian.QuaternionModel.Place
open Sp Matrix SplitUnitary
open scoped Matrix
noncomputable section
variable {I J F D P : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Field F] [DivisionRing D] [StarRing D] [Algebra F D] [Field P] [NeZero (2 : P)]
    {B : QuaternionModel F D} (x : Place B P)

def longRoot (d : I → Fˣ) (i : I) :
    SpecialLinearGroup (Fin 2) P →* GroupSp I P :=
  (B.localModel x.σ).splitAxis (localDiagonal d x.σ) x.δ x.adj i

theorem longRoot_pair (d : I → Fˣ) (i : I) : ActsOnPair i (x.longRoot d i) :=
  (B.localModel x.σ).splitAxis_pair _ _ _ _

theorem block_longRoot (d : I ⊕ J → Fˣ) (i : I) (g : SpecialLinearGroup (Fin 2) P) :
    x.splitBlock d (x.longRoot (d ∘ Sum.inl) i g) = x.longRoot d (.inl i) g := by
  apply (x.rowsAt d).equiv.injective
  rw [splitBlock_apply]
  simp only [rowsAt,longRoot,splitAxis_eq]
  apply Subtype.ext
  apply LinearEquiv.ext
  intro z
  funext j
  cases j with
  | inr j => rw [axis_apply,ite_eq_right (by simp)]; rfl
  | inl j =>
    change ((B.localModel x.σ).axis (localDiagonal (d ∘ Sum.inl) x.σ) i _).val (z ∘ Sum.inl) j = _
    rw [axis_apply,axis_apply]
    simp only [Function.comp_apply,Sum.inl.injEq]
    rfl

end
end ACSP.Hermitian.QuaternionModel.Place
