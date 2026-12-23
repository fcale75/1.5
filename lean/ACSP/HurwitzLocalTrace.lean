import ACSP.HurwitzSplitDiagonal
import ACSP.HurwitzReducedTrace
import ACSP.HurwitzOddChart

/-! # Trace of an integral isometry in any local splitting -/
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
open scoped Quaternion
open Matrix SplitUnitary Sp

theorem quaternion_trace {K : Type} [Field K] {a b : K} (δ : ℍ[K,a,b] ≃ₐ[K] Two K)
    (adj : ∀ x, δ (star x) = adjugate (δ x)) (x : ℍ[K,a,b]) :
    (δ x).trace = 2 * x.re := by
  have h : x + star x = algebraMap K ℍ[K,a,b] (2*x.re) := by
    rw [QuaternionAlgebra.self_add_star',zero_mul,add_zero]
    rfl
  have eq := congrArg δ h
  rw [map_add,adj,δ.commutes] at eq
  have t := congrArg (fun A : Two K => A 0 0) eq
  simpa [trace,Fin.sum_univ_two,adjugate_fin_two,Algebra.algebraMap_eq_smul_one] using t

variable (c : HamiltonSplit.Integral hamilton v)

theorem second_trace (y : GroupSp (Fin 3) Kᵥ) :
    y.val.trace = ∑ i, (c.δ (LocalIsometry.rows (secondChart c signature y) i i)).trace :=
  (hamilton.localModel (ι)).split_row_trace (localDiagonal signature (ι)) c.δ c.adj y

theorem at_rational (g : Linear) (y : GroupSp (Fin 3) Kᵥ)
    (eq : secondChart c signature y = (F₀).loc v (toPlane g)) :
    y.val.trace = (reducedTrace (mat g) : Kᵥ) := by
  rw [second_trace v c]
  have r := congrArg (ι) (trace_rows g)
  rw [map_intCast] at r
  rw [r,trace,re_three,Finset.mul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  erw [eq,rational_row,quaternion_trace c.δ c.adj,map_mul,map_ofNat]
  rfl

end
end ACSP.Hurwitz.Arithmetic.LocalOrder
