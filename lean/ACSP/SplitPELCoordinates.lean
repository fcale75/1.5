import ACSP.SplitPELTrace

/-! # Integral coordinates for the split polarization

Keep the chosen coordinates unchanged. In the conjugate coordinates
multiply by the trace weight of the chosen embedding. This puts the
alternating pairing into standard form.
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

def factorAt (z : J) : K :=
  if z.1 = s (below z.1) then 1 else -traceWeight d z

def orientation (z : J) : K :=
  if z.1 = s (below z.1) then 1 else -1

theorem factorAt_ne (z : J) : factorAt d s z ≠ 0 := by
  unfold factorAt
  split
  · exact one_ne_zero
  exact neg_ne_zero.mpr (traceWeight_ne d z)

theorem factorAt_pair (hs : Section s) (z : J) :
    orientation s z * factorAt d s z * factorAt d s (otherIndex z) = traceWeight d z := by
  have h : below (otherIndex z).1 = below z.1 := below_bar _
  rcases pair (hs (below z.1)).symm with e | e
  · have r : (otherIndex z).1 ≠ s (below z.1) := fun r => bar_ne z.1 (r.trans e.symm)
    simp only [orientation,factorAt,h,ite_eq_left e,ite_eq_right r,traceWeight_bar,neg_neg,one_mul]
  have r : (otherIndex z).1 = s (below z.1) :=
    (congrArg bar e).trans (bar_bar _)
  have ne : z.1 ≠ s (below z.1) := fun r => bar_ne _ (e.symm.trans r)
  simp only [orientation,factorAt,h,ite_eq_right ne,ite_eq_left r,neg_mul,one_mul,neg_neg,mul_one]

def integralCoordinates : (V) ≃ₗ[K] (V) where
  toFun x z := factorAt d s z * x z
  invFun x z := (factorAt d s z)⁻¹ * x z
  left_inv x := funext fun z => inv_mul_cancel_left₀ (factorAt_ne d s z) (x z)
  right_inv x := funext fun z => mul_inv_cancel_left₀ (factorAt_ne d s z) (x z)
  map_add' x y := funext fun z => mul_add _ (x z) (y z)
  map_smul' c x := funext fun z => mul_left_comm _ c (x z)

def standardPair (x y : V) : K :=
  ∑ z : J, orientation s z * x z * y (otherIndex z)

theorem localPair_coordinates (hs : Section s) (x y : V) :
    localPair d x y = standardPair s (integralCoordinates d s x) (integralCoordinates d s y) := by
  refine Finset.sum_congr rfl fun z _ => ?_
  change traceWeight d z * x z * y (otherIndex z) =
    orientation s z * (factorAt d s z * x z) *
      (factorAt d s (otherIndex z) * y (otherIndex z))
  rw [← factorAt_pair d s hs z]
  ring

end
end ACSP.Picard.Sim.Geometric
