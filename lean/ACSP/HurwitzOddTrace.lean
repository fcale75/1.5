import ACSP.HurwitzLocalTrace
import ACSP.HurwitzTraceRealization

/-! # The two traces at an odd prime are the same reduction of an integer -/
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
open Sp ACSP.Hurwitz.Integral
variable {p : ℕ} [Fact p.Prime] (e : ℚ_[p] ≃+* v.adicCompletion ℚ)
    (ct : Continuous e) (ct' : Continuous e.symm)
    (c : HamiltonSplit.Integral hamilton v)
variable (odd : (2 : 𝓞 ℚ) ∉ v.asIdeal)
local notation "i₀" => oddPlace v e ct ct' c
local notation "h₀" => odd_standard v e ct ct' c odd

theorem trace_integral_point (g : Linear) (A : CompactSp p)
    (h : (i₀).chart (embed p A) = (F₀).loc v (toPlane g)) :
    A.val.trace = (reducedTrace (mat g) : ℤ_[p]) := by
  have t := at_rational v c g (fieldSp e ct ct' (embed p A)) h
  let f := e.toRingHom.comp (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p])
  have inj : Function.Injective f := e.injective.comp Subtype.val_injective
  apply inj
  rw [AddMonoidHom.map_trace,map_intCast]
  exact t

theorem odd_trace (g : Linear) :
    (oddReduction (i₀) (h₀) g).val.trace = (reducedTrace (mat g) : ZMod p) := by
  let A := (coordinates box (i₀) (h₀) (integralMap g)).1
  have t : A.val.trace = (reducedTrace (mat g) : ℤ_[p]) :=
    trace_integral_point v e ct ct' c g A (coordinates_first box (i₀) (h₀) (integralMap g))
  change (A.val.map PadicInt.toZMod).trace = _
  rw [← AddMonoidHom.map_trace,t,map_intCast]

theorem agree_trace (S : Splitting (ZMod p)) (g : Linear) :
    (S.six g).trace = (oddReduction (i₀) (h₀) g).val.trace := by
  rw [trace_six,odd_trace v e ct ct' c odd]

end
end ACSP.Hurwitz.Arithmetic.LocalOrder
