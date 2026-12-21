import ACSP.CyclicHecke
import ACSP.UpperUnits
import Mathlib.LinearAlgebra.Eigenspace.Semisimple

/-! # Diagonalizing an odd-period permutation in characteristic two -/
namespace ACSP.ClassSet
open DoubleCoset Module Hecke Matrix Picard
noncomputable section
variable {k I A T G : Type} [Field k] [CharP k 2] [Group A] [Group T] [Group G]
    {e : T →* A} {i : G →* T} {u : T} {Γ U : Subgroup A} {ε : A → Bool}
    {n : ℕ}
namespace OddShift

open Polynomial
variable {X : Type} [Finite X]

theorem diagonalize [IsAlgClosed k] (D : Module.End k (X → k))
    (odd : Odd n) (period : D^n = 1) :
    ∃ (J : Type) (_ : Finite J) (B : Basis J k (X → k)) (c : J → kˣ),
      c^n = 1 ∧ ∀ j, D (B j) = (c j).val • B j := by
  classical
  have ss : D.IsSemisimple := by
    apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
      (Polynomial.separable_X_pow_sub_C (1 : k)
        (show (n:k) ≠ 0 by rw [odd_cast_two k odd]; exact one_ne_zero) one_ne_zero).squarefree
    rw [map_sub,map_pow,aeval_X,map_one,map_one,period,sub_self]
  let S := {v : X → k | ∃ a : k, D v = a • v}
  have sp : Submodule.span k S = ⊤ := by
    apply top_unique
    rw [← ss.iSup_eigenspace_eq_top]
    exact iSup_le fun a v hv => Submodule.subset_span ⟨a,Module.End.mem_eigenspace_iff.mp hv⟩
  obtain ⟨J,f,_,gen,ind⟩ := exists_linearIndependent' k (Subtype.val : S → X → k)
  rw [Subtype.range_val,sp] at gen
  let B := Module.Basis.mk ind gen.ge
  have h (j : J) : B j ∈ S := by
    rw [show B j = (f j).val from Module.Basis.mk_apply _ _ _]
    exact (f j).property
  choose a eig using h
  have pow (j) : a j ^ n = 1 := by
    have ev : D.HasEigenvector (a j) (B j) :=
      ⟨Module.End.mem_eigenspace_iff.mpr (eig j),B.ne_zero j⟩
    have e := ev.pow_apply n
    rw [period,Module.End.one_apply] at e
    exact smul_left_injective k (B.ne_zero j) (e.symm.trans (one_smul k _).symm)
  have nz (j) : a j ≠ 0 := by
    intro eq
    have p := pow j
    rw [eq,zero_pow odd.pos.ne'] at p
    exact zero_ne_one p
  refine ⟨J,Module.Finite.finite_basis B,B,fun j => Units.mk0 (a j) (nz j),?_,eig⟩
  exact funext fun j => Units.ext (by rw [Pi.pow_apply,Units.val_pow_eq_pow_val]; exact pow j)

end OddShift
end
end ACSP.ClassSet
