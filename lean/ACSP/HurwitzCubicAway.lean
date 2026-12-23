import ACSP.HurwitzCubicExtension
import ACSP.HurwitzAdelicLevel

/-! # Removing any odd prime leaves the cubic character unchanged -/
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
open Words Levels
local notation "D₀" => Levels.atLevel (diagonal hamilton signature) box.level.toSubgroup
open ACSP.Hurwitz.Integral Sp FiniteModel LevelSpace
variable {p : ℕ} [Fact p.Prime] (i : (L₀).Place (GroupSp (Fin 3) ℚ_[p]))
    (h : StandardAt box i)

theorem cubic_away (cover : HoroballCover) (dense : DenseRange (δ₀))
    (odd : (2 : 𝓞 ℚ) ∉ i.v.asIdeal) :
    ∃ χ : box.rest i.v →* C₃, Continuous χ ∧
      ∀ g, χ (coordinates box i h (integralMap g)).2 = cubic (liftWords cover g) := by
  have ne : primeAt 2 ≠ i.v := by
    intro eq
    have a := primeAt_over 2
    rw [eq,Nat.cast_ofNat] at a
    exact odd a
  obtain ⟨χ,ct,eq⟩ := cubic_local cover dense
  let f := (box.localFactor (primeAt 2)).proj.comp (box.rest i.v).subtype
  have cf : Continuous f := (box.local_pr _).comp continuous_subtype_val
  refine ⟨χ.comp f,ct.comp cf,fun g => ?_⟩
  refine (congrArg χ ?_).trans (eq g)
  apply Subtype.ext
  exact coordinates_other box i h (integralMap g) ne

end
end ACSP.Hurwitz.Arithmetic.LocalOrder
