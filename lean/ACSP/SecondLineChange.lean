import ACSP.ParitySplitUnits
import ACSP.LineMatrices

/-! # The coordinates of the second line differ from the splitting by conjugation -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel Picard Depth ClassSet
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
open Module SplitUnitary Sp.Line HamiltonSplit
open scoped Quaternion NumberField.AdeleRing
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {P : LocalGroups.LocalNorms (F := F) L} {J : LocalAlgebras B P}
    {r v : HeightOneSpectrum (𝓞 F)}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
local notation "Dᵥ" => B.completed v
local notation "Kᵣ" => r.adicCompletion F
local notation "Dᵣ" => B.completed r
namespace FiniteIsometries
open AmbientPlane.LocalActions

open TwoLines FiniteIdeles


open LocalGroups
variable (J : LocalAlgebras B P) (c : Integral B v) (d : Fin 3 → Fˣ)

def untwistedPlace : L.Place (GL (Fin 2) Kᵥ) :=
  ⟨v,(SplitReduction.chart J c.δ).symm⟩

theorem secondGL_change :
    ∃ a : L.H, ∀ g : GL (Fin 2) Kᵥ,
      a * (secondGL c d J).factor.incl g = (untwistedPlace J c).factor.incl g * a := by
  let p := untwistedPlace J c
  let t := turn ((localDiagonal d (algebraMap F Kᵥ)) 2)
  refine ⟨p.factor.incl t,fun g => ?_⟩
  have eq : (secondGL c d J).factor.incl g = p.factor.incl (t⁻¹ * g * t) := by
    change (L.factor v).incl ((J.model v).symm ((turned c d).symm g)) =
      (L.factor v).incl ((J.model v).symm ((Units.mapEquiv c.δ.toRingEquiv.toMulEquiv).symm
        (t⁻¹ * g * t)))
    rfl
  change _ = p.factor.incl g * _
  rw [eq,← map_mul,← map_mul]
  simp [← mul_assoc]

end FiniteIsometries
end
end ACSP.Arithmetic
