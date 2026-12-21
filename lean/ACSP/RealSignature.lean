import ACSP.RealNegativeLine
import ACSP.RealIsometries
import ACSP.NormalizedForm
import ACSP.DefiniteNorm

/-! # Passing from the real signatures to a rational negative line

A real diagonalization at each place suffices. Only one embedding is
used in approximation, since every line is positive at the others. -/
namespace ACSP.Arithmetic.RealIsometries
noncomputable section
open Hermitian Hermitian.QuaternionModel Module Topology

attribute [local instance] Regular.normed Regular.algebra Regular.complete Regular.conjugation
variable {F D W I : Type} [Field F] [CharZero F] [DivisionRing D] [StarRing D] [Algebra F D]
    [AddCommGroup W] [Module D W] (B : QuaternionModel F D) (τ : F →+* ℝ)

open scoped Quaternion

theorem real_vector_continuous {K : Type} [NontriviallyNormedField K] [CompleteSpace K]
    {a b : K} (C : QuaternionModel K ℍ[K,a,b]) :
    Continuous C.vector := C.vector.toContinuousLinearEquiv.continuous

theorem real_basis_continuous [Fintype I] {K : Type} [NontriviallyNormedField K] [CompleteSpace K]
    {a b : K} (T : (I → ℍ[K,a,b]) ≃ₗ[ℍ[K,a,b]] (I → ℍ[K,a,b])) :
    Continuous T := (T.restrictScalars K).toContinuousLinearEquiv.continuous

omit [CharZero F] in
theorem quaternion_dense : DenseRange (B.toLocal τ) := by
  have h : DenseRange τ := by
    apply (Rat.denseRange_cast (𝕜 := ℝ)).mono
    rintro _ ⟨q,rfl⟩
    exact ⟨(q : F),map_ratCast τ q⟩
  let f : Fin 4 → F → ℝ := fun _ => τ
  apply DenseRange.of_comp (g := B.vector)
  rw [show B.toLocal τ ∘ B.vector = (B.localModel τ).vector ∘ Pi.map f from
    funext (B.local_vector τ)]
  exact (B.localModel τ).vector.surjective.denseRange.comp
    (DenseRange.piMap (f := f) (fun _ => h))
    (real_vector_continuous (B.localModel τ))

variable (b : W ≃ₗ[D] (I → D))
    (R : (I → B.Local τ) ≃ₗ[B.Local τ] (I → B.Local τ))

def realCoordinates (x : W) : I → B.Local τ := R (B.toLocal τ ∘ b x)

omit [CharZero F] in
theorem realCoordinates_ne (x : W) (ne : x ≠ 0) : realCoordinates B τ b R x ≠ 0 := by
  intro h
  have eq := R.injective (h.trans (map_zero R).symm)
  apply ne
  apply b.injective
  rw [map_zero]
  exact funext fun i => (B.toLocal τ).injective ((congrFun eq i).trans
    (map_zero (B.toLocal τ)).symm)

variable [Fintype I]

omit [CharZero F] in
theorem realCoordinates_dense : DenseRange (realCoordinates B τ b R) := by
  let f : I → D → B.Local τ := fun _ => B.toLocal τ
  have h : DenseRange (Pi.map f ∘ b) := by
    rw [DenseRange,Set.range_comp,Set.range_eq_univ.mpr b.surjective,Set.image_univ]
    exact DenseRange.piMap (f := f) (fun _ => quaternion_dense B τ)
  exact R.surjective.denseRange.comp h
    (real_basis_continuous R)

variable (H : Form D W)

def diagonalizes (d : I → ℝˣ) : Prop :=
  ∀ x y, ((B.localModel τ).hermitian d).h (realCoordinates B τ b R x)
    (realCoordinates B τ b R y) = B.toLocal τ (H.h x y)

omit [CharZero F] in
theorem value_at {d : I → ℝˣ} (h : diagonalizes B τ b R H d)
    (x : W) (c : F) (eq : H.h x x = algebraMap F D c) :
    value (B.localModel τ) d (realCoordinates B τ b R x) = τ c := by
  apply (algebraMap ℝ (B.Local τ)).injective
  rw [value_scalar,h,eq,local_scalar]

def RealSignature (σ : F →+* ℝ) : Prop :=
  ∀ ν : F →+* ℝ, ∃ (S : (I → B.Local ν) ≃ₗ[B.Local ν] (I → B.Local ν))
    (d : I → ℝˣ), diagonalizes B ν b S H d ∧
      (ν = σ → ∃ i, (d i).val < 0 ∧ ∀ j, j ≠ i → 0 < (d j).val) ∧
      (ν ≠ σ → ∀ j, 0 < (d j).val)

variable {B b H} {σ : F →+* ℝ}

set_option maxHeartbeats 700000 in
theorem RealSignature.rational (hd : B.definite) (s : RealSignature B b H σ) :
    ∃ (e : W) (a : F), Signature H σ e a := by
  classical
  obtain ⟨S,d,h,one,_⟩ := s σ
  obtain ⟨i,neg,pos⟩ := one rfl
  have op := isOpen_lt (value_continuous (B.localModel σ) d) (continuous_const (y := (0 : ℝ)))
  obtain ⟨e,he⟩ := (realCoordinates_dense B σ b S).exists_mem_open op
    ⟨Pi.basisFun (B.Local σ) I i,by change value _ _ _ < 0; rw [value_axis]; exact neg⟩
  obtain ⟨a,ha⟩ := B.fixed (H.symm e e).symm
  refine ⟨e,a,ha.symm,?_,?_,?_⟩
  · rw [← value_at B σ b S H h e a ha.symm]
    exact he
  · intro x nx orth c eq
    rw [← value_at B σ b S H h x c eq]
    refine perp_positive (B.localModel σ) d (hd σ).1 (hd σ).2 i pos _ _
      (realCoordinates_ne B σ b S x nx) he ?_
    rw [h,orth,map_zero]
  intro ν ne x nx c eq
  obtain ⟨T,f,ht,_,all⟩ := s ν
  rw [← value_at B ν b T H ht x c eq]
  exact value_pos (B.localModel ν) f (hd ν).1 (hd ν).2 _
    (realCoordinates_ne B ν b T x nx) (fun j _ => all ne j)

end
end ACSP.Arithmetic.RealIsometries
