import ACSP.HurwitzLocalNeighborhood
import ACSP.HurwitzIntegralLifts

/-! # The cubic character of the presentation is trivial near the identity at 2 -/
namespace ACSP.Hurwitz.Arithmetic.LocalOrder
open Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain HeightOneSpectrum
open ACSP.Arithmetic Topology Filter
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable (v : HeightOneSpectrum (𝓞 ℚ))
local notation "Kᵥ" => v.adicCompletion ℚ
local notation "Oᵥ" => v.adicCompletionIntegers ℚ
local notation "Dᵥ" => hamilton.completed v
local notation "ι" => scalarMap v
open FiniteIsometries
local notation "F₀" => factors hamilton signature
local notation "L₀" => groups hamilton signature
local notation "δ₀" => diagonal hamilton signature
local notation "G₀" => Form.group (hamilton.hermitian signature)
open Words FiniteModel
variable (e : ℚ_[2] ≃+* v.adicCompletion ℚ)

theorem close_rows (g : Linear) (h : localMap v g ∈ closeToOne v e) :
    ∃ T : M, Integral T ∧ rowMatrix (toPlane g) - 1 = T + T := by
  choose y mem eq using close_divides v e g h
  refine ⟨Matrix.of y,mem,?_⟩
  apply Matrix.ext
  intro i j
  simpa only [Nat.cast_ofNat,two_mul,Matrix.add_apply,Matrix.of_apply] using eq i j

theorem close_matrix (g : Linear) (h : localMap v g ∈ closeToOne v e) :
    ∃ A : Matrix (Fin 3) (Fin 3) order, integralPart g - 1 = A + A := by
  obtain ⟨T,t,eq⟩ := close_rows v e g h
  have a : Integral (asColumns T) :=
    (basisJ_integral.mul t.starMatrix).mul inverseJ_integral
  let A : Matrix (Fin 3) (Fin 3) order := Matrix.of (fun i j => ⟨_,a i j⟩)
  refine ⟨A,integral_unique ?_⟩
  rw [map_sub,forget_integralPart,map_one,map_add]
  change mat g - 1 = asColumns T + asColumns T
  rw [toPlane_rows] at eq
  have law : asColumns 1 = 1 := by rw [← asRows_one,asColumns_asRows,asRows_one]
  have key : asColumns (asRows (mat g)) - asColumns 1 = asColumns T + asColumns T := by
    have r := congrArg asColumns eq
    simpa only [asColumns,Matrix.conjTranspose_sub,Matrix.conjTranspose_add,
      mul_add,add_mul,mul_sub,sub_mul] using r
  rwa [asColumns_asRows,law] at key

theorem close_trivial (cover : HoroballCover) (g : Linear)
    (h : localMap v g ∈ closeToOne v e) : cubic (liftWords cover g) = 1 := by
  obtain ⟨A,eq⟩ := close_matrix v e g h
  let z := (omegaThree.ψ 1 : BinaryClosure)
  have root : z^2+z+1 = 0 := third_root omegaThree
  rw [← determinant_kernel z root,recover_linear,delta_linear]
  have a := congrArg (residueOrder z root).mapMatrix eq
  rw [map_sub,map_one,map_add] at a
  have b : matrixAtTwo z root g = 1 := by
    apply sub_eq_zero.mp
    refine a.trans ?_
    apply Matrix.ext
    intro i j
    exact CharTwo.add_self_eq_zero _
  rw [b,Matrix.det_one]

end
end ACSP.Hurwitz.Arithmetic.LocalOrder
