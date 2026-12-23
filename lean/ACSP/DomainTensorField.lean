import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Localization.Away.AdjoinRoot
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Basic

/-! # A finitely generated domain over an algebraically closed field stays a domain

Choose a basis of the extension field and one nonzero coefficient in each
of the two tensors. Specialize at a rational point where neither vanishes.
-/
namespace ACSP.CurveDegree
open TensorProduct
noncomputable section
open scoped Classical TensorProduct
variable {k : Type} [Field k] [IsAlgClosed k]
set_option maxHeartbeats 2400000

variable {A K : Type} [CommRing A] [Algebra k A] [Field K] [Algebra k K]

theorem specialize (k : Type) [Field k] [IsAlgClosed k] {A : Type} [CommRing A]
    [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] {a : A} (ne : a ≠ 0) :
    ∃ u : A →ₐ[k] k, u a ≠ 0 := by
  let B := Localization.Away a
  have : IsDomain B := IsLocalization.Away.isDomain B ne
  have : Algebra.FiniteType k B := Algebra.FiniteType.trans (R := k) (S := A) (A := B) inferInstance inferInstance
  obtain ⟨m,hm⟩ := Ideal.exists_maximal B
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing k (B ⧸ m)
  let v : B →ₐ[k] k := (IsAlgClosed.lift : (B ⧸ m) →ₐ[k] k).comp (Ideal.Quotient.mkₐ k m)
  exact ⟨v.comp (IsScalarTower.toAlgHom k A B),
    ((IsLocalization.Away.algebraMap_isUnit a (S := B)).map v).ne_zero⟩

omit [IsAlgClosed k] in
theorem tensor_coefficient (x : A ⊗[k] K) (ne : x ≠ 0) :
    ∃ a : A, a ≠ 0 ∧ ∀ u : A →ₐ[k] k, u a ≠ 0 →
      Algebra.TensorProduct.map u (AlgHom.id k K) x ≠ 0 := by
  let b := Module.Free.chooseBasis k K
  let e := TensorProduct.equivFinsuppOfBasisRight (M := A) b
  obtain ⟨i,hi⟩ := Finsupp.ne_iff.mp (show e x ≠ 0 from (map_ne_zero_iff e e.injective).mpr ne)
  refine ⟨e x i,hi,?_⟩
  intro u hu h
  let d := TensorProduct.equivFinsuppOfBasisRight (M := k) b
  have eq : d (Algebra.TensorProduct.map u (AlgHom.id k K) x) i = u (e x i) := by
    let l := (Finsupp.lapply i).comp
      (d.toLinearMap.comp (Algebra.TensorProduct.map u (AlgHom.id k K)).toLinearMap)
    let r := u.toLinearMap.comp ((Finsupp.lapply i).comp e.toLinearMap)
    have E : l = r := by
      apply TensorProduct.ext'
      intro a c
      change d (Algebra.TensorProduct.map u (AlgHom.id k K) (a ⊗ₜ[k] c)) i =
        u (e (a ⊗ₜ[k] c) i)
      simp only [d,e,Algebra.TensorProduct.map_tmul,AlgHom.id_apply,
        TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply,map_smul]
    exact LinearMap.congr_fun E x
  apply hu
  rw [← eq,h,map_zero]
  rfl

theorem tensor_domain (k A K : Type) [Field k] [IsAlgClosed k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] [Field K] [Algebra k K] :
    IsDomain (A ⊗[k] K) := by
  have : IsDomain (k ⊗[k] K) := (Algebra.TensorProduct.lid k K).toMulEquiv.isDomain
  have : NoZeroDivisors (A ⊗[k] K) := by
    constructor
    intro x y h
    by_contra! ne
    obtain ⟨a,ha,hx⟩ := tensor_coefficient x ne.1
    obtain ⟨b,hb,hy⟩ := tensor_coefficient y ne.2
    obtain ⟨u,hu⟩ := specialize k (mul_ne_zero ha hb)
    rw [map_mul] at hu
    apply mul_ne_zero (hx u (left_ne_zero_of_mul hu)) (hy u (right_ne_zero_of_mul hu))
    rw [← map_mul,h,map_zero]
  obtain ⟨u,_⟩ := specialize k (one_ne_zero : (1 : A) ≠ 0)
  have := (Algebra.TensorProduct.map u (AlgHom.id k K)).domain_nontrivial
  exact NoZeroDivisors.to_isDomain _

end
end ACSP.CurveDegree
