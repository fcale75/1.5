import ACSP.HurwitzLocalCubic
import ACSP.HurwitzExtendResidue

/-! # The cubic character comes from the single factor over 2 -/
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

def integralMap : Linear →* box.level.toSubgroup :=
  (D₀).comp integralEquiv.toMonoidHom

theorem integral_dense (dense : DenseRange (δ₀)) : DenseRange integralMap := by
  intro x
  apply closure_mono _ (dense_atLevel dense box.level.isOpen x)
  rintro _ ⟨y,rfl⟩
  obtain ⟨g,rfl⟩ := integralEquiv.surjective y
  exact ⟨g,rfl⟩

theorem local_projection (g : Linear) :
    (box.localFactor v).proj (integralMap g) = localMap v g := rfl

theorem local_dense (dense : DenseRange (δ₀)) : DenseRange (localMap v) := by
  have onto : Function.Surjective (box.localFactor v).proj :=
    Function.RightInverse.surjective (box.localFactor v).left
  exact onto.denseRange.comp (integral_dense dense) (box.local_pr v)

theorem cubic_local (cover : HoroballCover) (dense : DenseRange (δ₀)) :
    ∃ χ : (atPlace (primeAt 2)).toSubgroup →* C₃, Continuous χ ∧
      ∀ g, χ (localMap (primeAt 2) g) = cubic (liftWords cover g) := by
  obtain ⟨e,_,ct⟩ := primeAt_field 2
  have : CompactSpace (atPlace (primeAt 2)).toSubgroup :=
    isCompact_iff_compactSpace.mp (compact_atPlace _)
  have : TotallyDisconnectedSpace (atPlace (primeAt 2)).toSubgroup :=
    inferInstanceAs (TotallyDisconnectedSpace (box.U (primeAt 2)).toSubgroup)
  exact extend_residue _ (local_dense (primeAt 2) dense) (cubic.comp (liftWords cover))
    _ (close_open _ e ct) (close_one _ e) (close_trivial _ e cover)

end
end ACSP.Hurwitz.Arithmetic.LocalOrder
