import ACSP.WeakNorm
import Mathlib.Algebra.Quaternion
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.AbsoluteValue.Equivalence

/-!
# Weak approximation in quaternion coordinates

Apply the scalar weak approximation theorem in each of the four
coordinates. The completion at a split prime is allowed to have zero
divisors. In every completion the reduced norm is scalar, so is a
unit whenever nonzero.
-/
namespace ACSP.Hermitian
open Topology QuaternionAlgebra
open scoped Quaternion

structure QuaternionModel (F D : Type*) [Field F] [Ring D] [Algebra F D] [StarRing D] where
  a : F
  b : F
  equiv : D ≃ₐ[F] ℍ[F,a,b]
  conj : ∀ x, equiv (star x) = star (equiv x)

namespace QuaternionModel
variable {F D : Type*} [Field F] [Ring D] [Algebra F D] [StarRing D] (B : QuaternionModel F D)

def vector : (Fin 4 → F) ≃ₗ[F] D :=
  (linearEquivTuple B.a 0 B.b).symm.trans B.equiv.symm.toLinearEquiv

include B in
theorem comm (x : D) : Commute x (star x) := by
  apply B.equiv.injective
  rw [map_mul,map_mul,B.conj]
  exact star_comm_self.symm.eq

include B in
theorem scalar (x : D) (nz : x * star x ≠ 0) : IsUnit (x * star x) := by
  apply (MulEquiv.isUnit_map B.equiv).mp
  have ne : B.equiv (x * star x) ≠ 0 :=
    fun h => nz (B.equiv.injective (h.trans (map_zero B.equiv).symm))
  rw [map_mul,B.conj,mul_star_eq_coe] at ne ⊢
  let r := (B.equiv x * star (B.equiv x)).re
  have nr : r ≠ 0 := by
    intro h
    apply ne
    change (↑r : ℍ[F,B.a,B.b]) = 0
    rw [h,coe_zero]
  apply isUnit_iff_exists.mpr
  exact ⟨(↑r⁻¹ : ℍ[F,B.a,B.b]),
    by rw [← coe_mul,mul_inv_cancel₀ nr,coe_one],
    by rw [← coe_mul,inv_mul_cancel₀ nr,coe_one]⟩

include B in
theorem fixed [CharZero F] {x : D} (hx : star x = x) :
    ∃ a : F, algebraMap F D a = x := by
  have eq : star (B.equiv x) = B.equiv x := by rw [← B.conj,hx]
  refine ⟨(B.equiv x).re,B.equiv.injective ?_⟩
  rw [B.equiv.commutes]
  exact (QuaternionAlgebra.star_eq_self.mp eq).symm

include B in
theorem nontriv [CharZero F] : ∃ x : D, star x ≠ x := by
  let y : ℍ[F,B.a,B.b] := ⟨0,1,0,0⟩
  obtain ⟨x,hx⟩ := B.equiv.surjective y
  refine ⟨x,?_⟩
  intro h
  have eq := congrArg B.equiv h
  rw [B.conj,hx] at eq
  have bad : (-1:F) = 1 := congrArg QuaternionAlgebra.imI eq
  norm_num at bad

end QuaternionModel

variable {I : Type*} [Finite I] {F : Type*} [Field F] {P : I → Type*}
    [∀ i, NontriviallyNormedField (P i)] [∀ i, Algebra F (P i)]
    {v : I → AbsoluteValue F ℝ}
    (nt : ∀ i, (v i).IsNontrivial) (sep : Pairwise fun i j => ¬(v i).IsEquiv (v j))
    (norm : ∀ i x, ‖algebraMap F (P i) x‖ = v i x)
    (dense : ∀ i, DenseRange (algebraMap F (P i)))

include nt sep norm dense in
theorem dense_completions : DenseRange (fun x : F => fun i => algebraMap F (P i) x) := by
  let e := fun i => (algebraMap F (P i)).comp (WithAbs.equiv (v i)).toRingHom
  have full (i : I) : DenseRange (e i) := by
    apply DenseRange.of_comp (g := (WithAbs.equiv (v i)).symm)
    simpa [e,Function.comp_def] using dense i
  have ct (i : I) : Continuous (e i) :=
    (AddMonoidHomClass.isometry_of_norm (e i) (fun x => norm i x.ofAbs)).continuous
  exact (DenseRange.piMap full).comp (AbsoluteValue.denseRange_algebraMap_pi nt sep)
    (Continuous.piMap ct)

variable [∀ i, CompleteSpace (P i)] {A : I → Type*} [∀ i, NormedRing (A i)]
    [∀ i, NormedAlgebra (P i) (A i)] [∀ i, StarRing (A i)]
    {D : Type*} [DivisionRing D] [Algebra F D] [StarRing D]
    {f : D →+* ∀ i, A i}
    (B : QuaternionModel F D) (C : ∀ i, QuaternionModel (P i) (A i))
    (coord : ∀ x i, f (B.vector x) i = (C i).vector (fun j => algebraMap F (P i) (x j)))

include nt sep norm dense coord in
theorem dense_quaternions : DenseRange f := by
  let T := fun x : Fin 4 → ∀ i, P i => fun i => (C i).vector (fun j => x j i)
  have onto : Function.Surjective T := by
    intro a
    exact ⟨fun j i => (C i).vector.symm (a i) j,funext fun i => (C i).vector.apply_symm_apply _⟩
  have ct : Continuous T := continuous_pi fun i =>
    ((C i).vector.toLinearMap.continuous_of_finiteDimensional).comp
      (continuous_pi fun j => (continuous_apply i).comp (continuous_apply j))
  have all := dense_completions nt sep norm dense
  let g := fun _j : Fin 4 => fun x : F => fun i => algebraMap F (P i) x
  have eq : f ∘ B.vector = T ∘ Pi.map g := funext fun x => funext (coord x)
  apply DenseRange.of_comp (g := B.vector)
  rw [eq]
  exact onto.denseRange.comp (DenseRange.piMap fun _ => all) ct

include nt sep norm dense coord in
theorem quaternion_approximation [Nonempty I] [CharZero F] [∀ i, CharZero (A i)]
    [∀ i, CompleteSpace (A i)] [∀ i, ContinuousStar (A i)] [∀ i, CharZero (P i)]
    [TopologicalSpace D] (emb : IsInducing f) (st : ∀ x, f (star x) = star (f x)) :
    NormApproximation D :=
  approximate_norm (dense_quaternions nt sep norm dense B C coord) st B.comm B.nontriv
    (fun i => (C i).comm) (fun i => (C i).scalar) P emb

end ACSP.Hermitian
