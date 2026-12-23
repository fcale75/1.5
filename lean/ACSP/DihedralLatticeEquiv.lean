import ACSP.DihedralPullAction
import ACSP.KernelComparison
import ACSP.CompletionFiniteIndex

/-! # The auxiliary lattice in integral coordinates

Identify the kernel for a concrete lattice Δ with the kernel in the
arithmetic completion. In particular the abelianization bound does
not depend on which coordinates are used for Δ.
-/
namespace ACSP.Arithmetic.Dihedral
open Levels Principal Kernel Topology
noncomputable section
variable {Δ Λ T A : Type} [Group Δ] [Group Λ] [Group T] [Group A]
    [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A] [TotallyDisconnectedSpace A]
    {σ : T →* A} {V : OpenSubgroup A}

theorem completed_inverse (e : Δ ≃* Λ) (x : Hat Δ) :
    completedInclusion e.symm.toMonoidHom (completedInclusion e.toMonoidHom x) = x := by
  refine (inclusion_dense Δ).induction_on x (isClosed_eq
    ((completed_cont e.symm.toMonoidHom).comp (completed_cont e.toMonoidHom)) continuous_id) ?_
  intro g
  simp only [completed_apply,MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_apply]

def completedEquiv (e : Δ ≃* Λ) : Hat Δ ≃ₜ* Hat Λ where
  toFun := completedInclusion e.toMonoidHom
  invFun := completedInclusion e.symm.toMonoidHom
  left_inv := completed_inverse e
  right_inv := completed_inverse e.symm
  map_mul' := map_mul _
  continuous_toFun := completed_cont _
  continuous_invFun := completed_cont _

variable (cv : IsCompact (V : Set A)) (e : Δ ≃* lattice σ V)

def latticeProjection : Hat Δ →* V.toSubgroup :=
  (congruence σ V cv).comp (completedInclusion e.toMonoidHom)

omit [T2Space A] in
theorem latticeProjection_apply (x : Δ) :
    (latticeProjection cv e (inclusion Δ x)).val = σ (e x).val := by
  rw [latticeProjection,MonoidHom.comp_apply,completed_apply,congruence_apply]
  rfl

def latticeKernel : (latticeProjection cv e).ker ≃ₜ* (congruence σ V cv).ker where
  toFun x := ⟨completedEquiv e x.val,x.property⟩
  invFun x := ⟨(completedEquiv e).symm x.val,by
    change congruence σ V cv (completedEquiv e ((completedEquiv e).symm x.val)) = 1
    rw [ContinuousMulEquiv.apply_symm_apply]
    exact x.property⟩
  left_inv x := Subtype.ext ((completedEquiv e).symm_apply_apply x.val)
  right_inv x := Subtype.ext ((completedEquiv e).apply_symm_apply x.val)
  map_mul' x y := Subtype.ext (map_mul (completedEquiv e) x.val y.val)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (completedEquiv e).continuous.comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (completedEquiv e).symm.continuous.comp continuous_subtype_val

def auxiliaryKernel : (latticeProjection cv e).ker ≃ₜ* (p σ V).ker :=
  (latticeKernel cv e).trans (kernelEquiv σ V cv)

omit [T2Space A] in
theorem auxiliary_bound (bound : Nat.card (Ab (congruence σ V cv).ker) ∣ 2) :
    Nat.card (Ab (latticeProjection cv e).ker) ∣ 2 := by
  rw [Nat.card_congr (abEquiv (latticeKernel cv e)).toEquiv]
  exact bound

theorem auxiliary_apply {B : Type} [Group B] (l : Δ →* B) (x : (p σ V).ker) :
    completedInclusion l ((auxiliaryKernel cv e).symm x).val =
      onKernel cv (l.comp e.symm.toMonoidHom) x := by
  let z := ((kernelEquiv σ V cv).symm x).val
  change completedInclusion l (completedInclusion e.symm.toMonoidHom z) =
    completedInclusion (l.comp e.symm.toMonoidHom) z
  refine (inclusion_dense (lattice σ V)).induction_on z (isClosed_eq
    ((completed_cont l).comp (completed_cont e.symm.toMonoidHom))
    (completed_cont (l.comp e.symm.toMonoidHom))) ?_
  intro g
  simp only [completed_apply,MonoidHom.comp_apply]

end
end ACSP.Arithmetic.Dihedral
