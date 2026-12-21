import ACSP.WildTraceFour
import ACSP.NonzeroGoodTrace
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

/-! # The projective residual kernel on wild inertia

Its elements have zero residual trace. Conversely a wild element at an
odd place with zero residual trace acts by a scalar already in
characteristic zero. -/
namespace ACSP.Hecke.IntegralModel
open Matrix OddDivision NumberField IsDedekindDomain FiniteIdeles QuadraticForms
open Arithmetic.FiniteIsometries Topology Filter
noncomputable section
local notation "K" => PadicAlgCl 2
local notation "O" => order (PadicAlgCl 2)
variable {G k : Type} [Group G] [TopologicalSpace G] [Field k] [CharP k 2]
    {ρ : G →* GL (Fin 2) (PadicAlgCl 2)}
    (M : IntegralModel ρ) (π : O →+* k)

def projectiveKernel : Subgroup G := (Subgroup.center _).comap (M.modRep π)

omit [CharP k 2] in
theorem projective_normal : (M.projectiveKernel π).Normal := by
  unfold projectiveKernel
  infer_instance

theorem projective_open [IsTopologicalGroup G] :
    IsOpen (M.projectiveKernel π : Set G) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  filter_upwards [(M.modRep_lc π).eventually_eq x] with g hg
  change M.modRep π g ∈ Subgroup.center _
  rw [hg]
  exact hx

theorem projective_trace {g : G} (h : g ∈ M.projectiveKernel π) :
    π (M.τ g).val.trace = 0 := by
  obtain ⟨a,ha⟩ := GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mp
    (show M.modRep π g ∈ Subgroup.center _ from h)
  rw [AddMonoidHom.map_trace]
  change (M.modRep π g).val.trace = 0
  rw [← ha,trace_fin_two]
  simp [Matrix.scalar_apply,← two_mul,CharTwo.two_eq_zero]

omit [CharP k 2] in
theorem projective_of_scalar {g : G} {c : K}
    (h : (ρ g).val = c • (1 : Matrix (Fin 2) (Fin 2) K)) :
    g ∈ M.projectiveKernel π := by
  have e := M.conj g
  rw [Units.val_mul,Units.val_mul,h,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
    Units.inv_mul] at e
  have coord (i j : Fin 2) : ((M.τ g).val i j).val = c * (1 : Matrix (Fin 2) (Fin 2) K) i j :=
    congrArg (fun z => z i j) e
  have eq : (M.τ g).val = (M.τ g).val 0 0 • (1 : Matrix (Fin 2) (Fin 2) O) := by
    ext i j
    by_cases d : i = j <;> simp [d,coord]
  apply GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mpr
  refine ⟨π ((M.τ g).val 0 0),?_⟩
  ext i j
  change Matrix.scalar (Fin 2) _ i j = π ((M.τ g).val i j)
  rw [eq]
  by_cases d : i = j <;> simp [Matrix.scalar_apply,d]

end
end ACSP.Hecke.IntegralModel
