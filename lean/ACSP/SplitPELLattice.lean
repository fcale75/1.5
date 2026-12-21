import ACSP.SplitPELCoordinates

/-! # Self-duality and stability under the product order

Testing against the basis vector in the opposite block recovers
each integral coordinate up to sign.
-/
namespace ACSP.Picard.Sim.Geometric
open Matrix NumberField Hermitian.QuaternionModel QuadraticAlgebra Auxiliary NegativeLines
open scoped Matrix MatrixGroups TensorProduct
noncomputable section
variable {F K : Type} [Field F] [NumberField F] [Field K] [CharZero K]
    {a : F} [Fact (∀ r : F, r^2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E
local notation "I" => F →ₐ[ℚ] K
local notation "T" => (QuadraticAlgebra F a 0) →ₐ[ℚ] K
local notation "C" => Fintype.card (T) = Module.finrank ℚ E
local notation "δ" => (QuadraticAlgebra.omega : QuadraticAlgebra F a 0)
local notation "J" => (QuadraticAlgebra F a 0 →ₐ[ℚ] K) × Fin 3
local notation "V" => ((QuadraticAlgebra F a 0 →ₐ[ℚ] K) × Fin 3) → K
variable (d : Fin 3 → Fˣ)
open scoped Classical
variable (s : (F →ₐ[ℚ] K) → (QuadraticAlgebra F a 0 →ₐ[ℚ] K))

variable (O : Subring K)

theorem standardPair_integral {x y : V} (hx : ∀ z, x z ∈ O) (hy : ∀ z, y z ∈ O) :
    standardPair s x y ∈ O := by
  apply O.sum_mem
  intro z _
  have h : orientation s z ∈ O := by
    unfold orientation
    split
    · exact O.one_mem
    exact O.neg_mem O.one_mem
  exact O.mul_mem (O.mul_mem h (hx _)) (hy _)

theorem standardPair_test (x : V) (z : J) :
    standardPair s x (Pi.single (otherIndex z) 1) = orientation s z * x z := by
  unfold standardPair
  rw [Finset.sum_eq_single z]
  · rw [Pi.single_eq_same,mul_one]
  · intro w _ ne
    have h : otherIndex w ≠ otherIndex z :=
      fun eq => ne ((show Function.Involutive (@otherIndex F K _ _ _ _ a _) from
        otherIndex_twice).injective eq)
    rw [Pi.single_eq_of_ne h,mul_zero]
  simp

def splitLattice : Set (V) := {x | ∀ z, integralCoordinates d s x z ∈ O}

theorem splitLattice_stable (u : (T) → K) (hu : ∀ τ, u τ ∈ O)
    {x : V} (hx : x ∈ splitLattice d s O) :
    (fun z => u z.1 * x z) ∈ splitLattice d s O := by
  intro z
  change factorAt d s z * (u z.1 * x z) ∈ O
  rw [mul_left_comm]
  exact O.mul_mem (hu _) (hx z)

theorem splitLattice_selfDual (hs : Section s) (x : V) :
    x ∈ splitLattice d s O ↔ ∀ y ∈ splitLattice d s O, localPair d x y ∈ O := by
  constructor
  · intro hx y hy
    rw [localPair_coordinates d s hs]
    exact standardPair_integral s O hx hy
  intro h z
  let b : V := Pi.single (otherIndex z) 1
  have mem : (integralCoordinates d s).symm b ∈ splitLattice d s O := by
    intro w
    rw [LinearEquiv.apply_symm_apply]
    by_cases e : w = otherIndex z
    · rw [e,show b (otherIndex z) = 1 from Pi.single_eq_same _ _]
      exact O.one_mem
    rw [show b w = 0 from Pi.single_eq_of_ne e _]
    exact O.zero_mem
  have v := h _ mem
  rw [localPair_coordinates d s hs,LinearEquiv.apply_symm_apply] at v
  unfold b at v
  rw [standardPair_test,orientation] at v
  split at v
  · rwa [one_mul] at v
  rw [neg_one_mul] at v
  exact O.neg_mem_iff.mp v

end
end ACSP.Picard.Sim.Geometric
