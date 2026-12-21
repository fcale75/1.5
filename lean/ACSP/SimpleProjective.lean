import ACSP.RootGeneration
import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective

/-! # Simplicity of the geometric projective factors -/
namespace ACSP.SplitSL
open Matrix Matrix.SpecialLinearGroup MulAction
open scoped MatrixGroups LinearAlgebra.Projectivization
noncomputable section
variable {K I : Type} [Field K] [Fintype I] [DecidableEq I] [Nontrivial I]

theorem lines_generate :
    (⨆ p : ℙ K (I → K), lineStab p.submodule) = (⊤ : Subgroup (SpecialLinearGroup I K)) := by
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  apply through_axis _ i
  intro j l ne _ a
  let p := Projectivization.mk K (Pi.single j (1:K) : I → K)
    (Pi.single_ne_zero_iff.mpr one_ne_zero)
  apply (le_iSup (fun x : ℙ K (I → K) => lineStab x.submodule) p)
  rw [show p.submodule = Submodule.span K {(Pi.single j (1:K) : I → K)} from
    Projectivization.submodule_mk _ _]
  exact SL2Gen.transvection_mem_lineStab ne a

def projective_lines : IwasawaStructure (ProjectiveSpecialLinearGroup I K) (ℙ K (I → K)) where
  T := PSL.iwasawaT
  is_comm p := by
    have : IsMulCommutative (lineStab p.submodule) := by
      rw [← Projectivization.mk_rep p,Projectivization.submodule_mk]
      exact lineStab_isMulCommutative_of_span p.rep p.rep_nonzero
    exact Subgroup.map_isMulCommutative _ _
  is_conj g p := by
    obtain ⟨u,rfl⟩ := QuotientGroup.mk_surjective g
    rw [ProjectiveSpecialLinearGroup.smul_proj_mk]
    change Subgroup.map _ _ = _
    rw [PSL.smul_submodule,lineStab_smul,PSL.iwasawaT_map_conj]
  is_generator := by
    unfold PSL.iwasawaT
    rw [← Subgroup.map_iSup,lines_generate]
    exact Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)

variable [CharZero K]

theorem simple_psl : IsSimpleGroup (ProjectiveSpecialLinearGroup I K) := by
  have : Group.IsPerfect (SpecialLinearGroup I K) := perfect
  have hp : Group.IsPerfect (ProjectiveSpecialLinearGroup I K) := inferInstance
  exact IwasawaStructure.isSimpleGroup hp.commutator_eq_top projective_lines inferInstance

theorem simple_pgl [IsAlgClosed K] : IsSimpleGroup (ProjGenLinGroup I K) :=
  ProjectiveSpecialLinearGroup.isoPSLOfAlgClosed.isSimpleGroup_congr.mpr simple_psl

theorem perfect_pgl [IsAlgClosed K] : Group.IsPerfect (ProjGenLinGroup I K) := by
  have : Group.IsPerfect (SpecialLinearGroup I K) := perfect
  exact Group.IsPerfect.ofSurjective (f := ProjectiveSpecialLinearGroup.isoPSLOfAlgClosed.symm.toMonoidHom)
    ProjectiveSpecialLinearGroup.isoPSLOfAlgClosed.symm.surjective

end
end ACSP.SplitSL
