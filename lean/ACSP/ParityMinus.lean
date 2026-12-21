import ACSP.ParitySignAction

/-! # The sign at each individual split place belongs to the compact image -/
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

variable (J : LocalAlgebras B P) (d : Fin 3 → Fˣ) (c : Integral B v)

theorem second_minus :
    (secondGL c d J).chart (SpecialLinearGroup.toGL (Balls.minusId Kᵥ)) = J.scalar v (-1) := by
  apply (secondGL c d J).chart.symm.injective
  rw [ContinuousMulEquiv.symm_apply_apply]
  change _ = turned c d (J.model v (J.scalar v (-1)))
  rw [J.scalar_apply]
  apply Units.ext
  let a := localDiagonal d (algebraMap F Kᵥ) 2
  change (-1 : SplitUnitary.Two Kᵥ) =
    (turn a).val * c.δ (algebraMap Kᵥ Dᵥ (-1)) * (turn a).inv
  rw [map_neg,map_one,map_neg,map_one,mul_neg,mul_one,neg_mul,Units.val_inv]

theorem ReductionAtTwo.minusId_mem (R : ReductionAtTwo B r) :
    secondLine c d J (Balls.minusId Kᵥ) ∈ (R.withSigns J).range := by
  obtain ⟨a,h,g⟩ := isolated_sign v
  refine ⟨(1,a),?_⟩
  change R.incl J 1 * signInclusion J a = _
  rw [map_one,one_mul]
  apply Subtype.ext
  rw [← second_SL]
  change J.points.scalar a.val = (L.factor v).incl
    ((secondGL c d J).chart (SpecialLinearGroup.toGL (Balls.minusId Kᵥ)))
  rw [second_minus]
  apply RestrictedProduct.ext
  intro w
  change J.scalar w (component w a.val) = (L.factor w).proj ((L.factor v).incl (J.scalar v (-1)))
  by_cases e : w = v
  · subst w
    rw [h,(L.factor v).left]
  rw [g w e,map_one,L.disjoint e]

end FiniteIsometries
end
end ACSP.Arithmetic

