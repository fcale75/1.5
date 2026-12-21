import ACSP.ParitySigns

/-! Conjugation fixes each sign, so the same reduction gives duality. -/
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

namespace ReductionAtTwo
variable (J : LocalAlgebras B P) (R : ReductionAtTwo B r)

def signedAction (β : Dˣ)
    (h : R.normalizes (Units.map (B.toLocal (algebraMap F Kᵣ)).toMonoidHom β)) :
    Balls.LocalAction (R.withSigns J) R.reduceFirst J.points.normOne.range (twistBy J β)
      (r.asIdeal.inertiaDeg ℤ) where
  ct := (R.action J β h).ct
  rat := (R.action J β h).rat
  u := (R.action J β h).u.prodCongr (MulEquiv.refl _)
  comm g := by
    change twistBy J β (R.incl J g.1 * signInclusion J g.2) = _
    rw [map_mul,(R.action J β h).comm,sign_fixed]
    rfl
  w := (R.action J β h).w
  red g := (R.action J β h).red g.1
  conj := (R.action J β h).conj

end ReductionAtTwo

end FiniteIsometries
end
end ACSP.Arithmetic

