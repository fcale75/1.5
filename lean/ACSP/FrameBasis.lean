import ACSP.FrameSubgroup

/-!
# Extending an orthogonal frame to a split completion

First use linear independence over the division algebra. Extending
the two inverse changes of basis then gives a basis over the matrix
algebra. The diagonal entries of the Gram matrix are in the ground
field by quaternionic conjugation.
-/
namespace ACSP.Hermitian.QuaternionModel
open Matrix Module SplitUnitary
open scoped Matrix
noncomputable section
variable {F D P : Type} [Field F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ}

theorem frame_gram [CharZero F] (z : B.PlaneFrame d) :
    ∃ a : Fin 3 → Fˣ, ∀ i j, (B.hermitian d).h (z.vectors i) (z.vectors j) =
      algebraMap F D ((gramMatrix a).val i j) := by
  let H := B.hermitian d
  have ne (i : Fin 3) : H.h (z.vectors i) (z.vectors i) ≠ 0 := by
    fin_cases i
    · exact B.first_norm d
    · exact z.ww
    · exact z.zz
  have diag (i : Fin 3) : ∃ r : Fˣ, algebraMap F D r.val = H.h (z.vectors i) (z.vectors i) := by
    obtain ⟨r,hr⟩ := B.fixed (H.symm (z.vectors i) (z.vectors i)).symm
    have nr : r ≠ 0 := fun e => ne i (by rw [← hr,e,map_zero])
    exact ⟨Units.mk0 r nr,hr⟩
  choose a ha using diag
  refine ⟨a,fun i j => ?_⟩
  by_cases h : i = j
  · subst j
    simp only [gramMatrix,diagonal_apply_eq]
    exact (ha i).symm
  simp only [gramMatrix,diagonal_apply_ne _ h,map_zero]
  have we : H.h z.w (basis D 0) = 0 := by rw [H.symm,z.ew,star_zero]
  have ez : H.h (basis D 0) z.z = 0 := by rw [H.symm,z.ze,star_zero]
  have wz : H.h z.w z.z = 0 := by rw [H.symm,z.zw,star_zero]
  fin_cases i <;> fin_cases j <;> first
    | exact z.ew
    | exact z.ze
    | exact z.zw
    | exact we
    | exact ez
    | exact wz
    | exact (h rfl).elim

namespace Place
variable [Field P] (v : Place B P) (z : B.PlaneFrame d)

def frameBasis : Basis (Fin 3) (B.Local v.σ) (Fin 3 → B.Local v.σ) :=
  v.localBasis.map (extendEquiv (B.toLocal v.σ)
    ((Pi.basisFun D (Fin 3)).equiv (z.basis (B.first_norm d) (by simp)) (Equiv.refl _)))

theorem frameBasis_apply (i : Fin 3) : v.frameBasis z i = v.vectorAt (z.vectors i) := by
  let b := z.basis (B.first_norm d) (by simp)
  let e := (Pi.basisFun D (Fin 3)).equiv b (Equiv.refl _)
  change (v.localBasis.map (extendEquiv (B.toLocal v.σ) e)) i = _
  rw [Basis.map_apply]
  change extendLinear (B.toLocal v.σ) e.toLinearMap (Pi.basisFun _ _ i) = _
  rw [extend_basis,LinearEquiv.coe_coe]
  have eq : e (Pi.basisFun D (Fin 3) i) = b i := Basis.equiv_apply _ _ _ _
  rw [eq]
  unfold b Form.Frame.basis
  rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  rfl

theorem local_frame_gram [CharZero F] :
    ∃ G : GL (Fin 3) P, ∀ i j,
      (B.planeAt d v.σ).h (v.frameBasis z i) (v.frameBasis z j) = algebraMap P _ (G.val i j) := by
  obtain ⟨a,ha⟩ := frame_gram z
  refine ⟨gramMatrix (localDiagonal a v.σ),fun i j => ?_⟩
  rw [frameBasis_apply,frameBasis_apply,vectorAt,vectorAt,planeAt,local_form,ha,local_scalar]
  simp only [gramMatrix,diagonal_apply,apply_ite v.σ,map_zero]
  rfl

end Place
end
end ACSP.Hermitian.QuaternionModel
