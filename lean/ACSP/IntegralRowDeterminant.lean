import ACSP.IntegralRowAction
import ACSP.IntegralRowVolume

/-! # The product of the real isometry groups preserves covolume -/
namespace ACSP.Arithmetic.IntegralRows
open Hermitian Hermitian.QuaternionModel Module NumberField Inversion.Index SmallVector
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F D : Type} [Field F] [NumberField F] [IsTotallyReal F] [DivisionRing D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D) (I : Type)
local notation "R" => RingOfIntegers.basis F
local notation "J" => Free.ChooseBasisIndex ℤ (𝓞 F)
local notation "T" => (I × Fin 4 × J)
local notation "σ" => real (integralBasis F)
local notation "V" => space B I
local notation "u" => embed B I
variable [Fintype I] [DecidableEq I] (d : I → Fˣ)
local notation "X" => RealIsometries.full B d
local notation "C" => changeBasis B I
local notation "P" => pairing B d u
open scoped Classical

def component (s : J) : (T → ℝ) →ₗ[ℝ] (I → B.Local (σ s)) :=
  (LinearMap.proj s).comp (C).toLinearMap

def tracePair : LinearMap.BilinForm ℝ (T → ℝ) :=
  ∑ s, (realPair (B.localModel (σ s)) (localDiagonal d (σ s))).comp
    (component B I s) (component B I s)

omit [DecidableEq I] in
theorem trace_apply (x y : T → ℝ) :
    tracePair B I d x y =
      ∑ s, realPair (B.localModel (σ s)) (localDiagonal d (σ s)) (C x s) (C y s) := by
  simp only [tracePair,LinearMap.sum_apply]
  rfl

omit [DecidableEq I] in
theorem trace_separates (hd : B.definite) (x : T → ℝ)
    (h : ∀ y, tracePair B I d x y = 0) : x = 0 := by
  apply (C).injective
  rw [map_zero]
  funext s
  apply separates (B.localModel (σ s)) (localDiagonal d (σ s)) (hd _).1 (hd _).2
  intro y
  have a := h ((C).symm (Pi.single s y))
  rw [trace_apply,LinearEquiv.apply_symm_apply,Finset.sum_eq_single s] at a
  · rwa [Pi.single_eq_same] at a
  · intro r _ ne
    rw [Pi.single_eq_of_ne ne,map_zero]
  simp

omit [DecidableEq I] in
theorem volume (hd : B.definite) (g : X) : |(motion B I d g).det| = 1 := by
  apply determinant (tracePair B I d) (trace_separates B I d hd)
  intro x y
  rw [trace_apply,trace_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [motion_apply,motion_apply]
  exact congrArg (fun z => (B.localModel (σ s)).vector.symm z 0)
    ((LocalIsometry.model _ _ (g (σ s))).property (C x s) (C y s))

end
end ACSP.Arithmetic.IntegralRows
