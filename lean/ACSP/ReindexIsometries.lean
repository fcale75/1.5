import ACSP.BlockIntegral

/-! # Relabeling the axes of a diagonal Hermitian form -/
namespace ACSP.Hermitian.QuaternionModel
open Module
noncomputable section
variable {I J K A : Type} [Fintype I] [Fintype J] [Field K] [Ring A] [StarRing A] [Algebra K A]
    (B : QuaternionModel K A) (d : I → Kˣ) (e : J ≃ I)

theorem reindex_pair (x y : I → A) :
    (B.hermitian (d ∘ e)).h (x ∘ e) (y ∘ e) = (B.hermitian d).h x y :=
  e.sum_comp (fun i => x i * algebraMap K A (d i).val * star (y i))

def reindex : (B.hermitian d).group ≃* (B.hermitian (d ∘ e)).group where
  toFun g := ⟨((LinearEquiv.funCongrLeft A A e).symm.trans g.val).trans
    (LinearEquiv.funCongrLeft A A e),by
      intro x y
      change (B.hermitian (d ∘ e)).h (g.val (x ∘ e.symm) ∘ e) (g.val (y ∘ e.symm) ∘ e) = _
      rw [reindex_pair,g.property,← B.reindex_pair d e]
      simp [Function.comp_def]⟩
  invFun g := ⟨((LinearEquiv.funCongrLeft A A e).trans g.val).trans
    (LinearEquiv.funCongrLeft A A e).symm,by
      intro x y
      change (B.hermitian d).h (g.val (x ∘ e) ∘ e.symm) (g.val (y ∘ e) ∘ e.symm) = _
      rw [← B.reindex_pair d e,← B.reindex_pair d e x y]
      simpa only [Function.comp_def,Equiv.symm_apply_apply] using g.property (x ∘ e) (y ∘ e)⟩
  left_inv g := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    change g.val ((x ∘ e) ∘ e.symm) ∘ e ∘ e.symm = _
    simp [Function.comp_def]
  right_inv g := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    change g.val ((x ∘ e.symm) ∘ e) ∘ e.symm ∘ e = _
    simp [Function.comp_def]
  map_mul' g h := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    change g.val (h.val (x ∘ e.symm)) ∘ e =
      g.val ((h.val (x ∘ e.symm) ∘ e) ∘ e.symm) ∘ e
    simp [Function.comp_def]

theorem reindex_apply (g : (B.hermitian d).group) (x : J → A) :
    (B.reindex d e g).val x = g.val (x ∘ e.symm) ∘ e := rfl

omit [StarRing A] in
theorem reindex_basis [DecidableEq I] [DecidableEq J] (j : J) :
    Pi.basisFun A J j ∘ e.symm = Pi.basisFun A I (e j) := by
  funext i
  simp [Pi.basisFun_apply,Pi.single_apply,Equiv.symm_apply_eq]

variable [DecidableEq I] [DecidableEq J] {P : Type} [Field P] (σ : K →+* P)

theorem local_reindex (g : (B.hermitian d).group) :
    (B.localModel σ).reindex (localDiagonal d σ) e (B.localGroup d σ g) =
      B.localGroup (d ∘ e) σ (B.reindex d e g) := by
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  apply (Pi.basisFun (B.Local σ) J).ext
  intro i
  simp only [LinearEquiv.coe_coe,reindex_apply,reindex_basis]
  rw [← basis_map (B.toLocal σ) (e i),← basis_map (B.toLocal σ) i]
  simp only [localGroup,extendGroup_point,reindex_apply,reindex_basis]
  rfl

end
end ACSP.Hermitian.QuaternionModel
