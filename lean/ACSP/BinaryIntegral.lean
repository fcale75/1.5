import ACSP.BinarySplit
import ACSP.QuaternionTopology

/-! # Integrality and continuity of the splitting -/
namespace ACSP.Arithmetic.BinarySplit
open Matrix QuaternionAlgebra
open scoped Quaternion Matrix
noncomputable section
variable {P : Type} [Field P] {a b : P} (u v : P)
local notation "Q" => ℍ[P,a,b]
local notation "M" => Matrix (Fin 2) (Fin 2) P

variable (A : Subring P)

def integral (x : Q) : Prop := x.re ∈ A ∧ x.imI ∈ A ∧ x.imJ ∈ A ∧ x.imK ∈ A

theorem matrix_integral (α : a ∈ A) (hu : u ∈ A) (hv : v ∈ A)
    {x : Q} (hx : integral A x) : ∀ i j, matrix u v x i j ∈ A := by
  obtain ⟨r,s,t,w⟩ := hx
  intro i j
  fin_cases i <;> fin_cases j <;> simp [matrix]
  all_goals repeat' first | assumption | apply A.mul_mem | apply A.add_mem | apply A.sub_mem

theorem recover_integral (α : a ∈ A) (ia : a⁻¹ ∈ A) (ib : b⁻¹ ∈ A)
    (it : (2 : P)⁻¹ ∈ A) (hu : u ∈ A) (hv : v ∈ A) {m : M}
    (h : ∀ i j, m i j ∈ A) : integral A (recover u v m : Q) := by
  simp only [integral,recover,div_eq_mul_inv,_root_.mul_inv_rev]
  repeat' first | assumption | constructor | apply h | apply A.mul_mem | apply A.add_mem | apply A.sub_mem

theorem integral_iff [NeZero (2:P)] (eq : u^2 - a*v^2 = b) (na : a ≠ 0) (nb : b ≠ 0)
    (α : a ∈ A) (ia : a⁻¹ ∈ A) (ib : b⁻¹ ∈ A) (it : (2:P)⁻¹ ∈ A)
    (hu : u ∈ A) (hv : v ∈ A) (m : M) :
    integral A ((equiv u v eq na nb).symm m) ↔ ∀ i j, m i j ∈ A := by
  refine ⟨fun h => ?_,recover_integral u v A α ia ib it hu hv⟩
  have k := matrix_integral u v A α hu hv h
  change ∀ i j, (equiv u v eq na nb) ((equiv u v eq na nb).symm m) i j ∈ A at k
  rwa [AlgEquiv.apply_symm_apply] at k

section Topology
open Hermitian.QuaternionModel
attribute [local instance] Regular.normed Regular.algebra
variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] {c d : K}

def units (s : ℍ[K,c,d] ≃ₐ[K] Matrix (Fin 2) (Fin 2) K) :
    ℍ[K,c,d]ˣ ≃ₜ* GL (Fin 2) K where
  toMulEquiv := Units.mapEquiv s.toMulEquiv
  continuous_toFun := Units.continuous_map (f := s.toMonoidHom)
    s.toLinearEquiv.toContinuousLinearEquiv.continuous
  continuous_invFun := Units.continuous_map (f := s.symm.toMonoidHom)
    s.symm.toLinearEquiv.toContinuousLinearEquiv.continuous

end Topology

end
end ACSP.Arithmetic.BinarySplit
