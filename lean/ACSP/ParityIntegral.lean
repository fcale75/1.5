import ACSP.ParityOddPlace

/-! # The integral group in the coordinates used to prescribe characters -/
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

open IsLocalRing
local notation "κᵥ" => ResidueField (v.adicCompletionIntegers F)
namespace AtOdd
variable (J : LocalAlgebras B P) (d : Fin 3 → Fˣ) (c : Integral B v)
    (odd : (2 : 𝓞 F) ∉ v.asIdeal)


private theorem turn_preserves {K : Type} [Field K] (O : Subring K) (a : Kˣ)
    (ha : a.val ∈ O) (hb : a.inv ∈ O) (m : GL (Fin 2) K) :
    integralGL O (turn a * m * (turn a)⁻¹) ↔ integralGL O m := by
  have t : integralGL O (turn a) := by
    constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;>
      first | exact ha | exact hb | exact O.zero_mem | exact O.neg_mem O.one_mem
  let U := (integralRing O).toSubmonoid.units
  have h := integralGL.iff_units.mp t
  rw [integralGL.iff_units,integralGL.iff_units]
  refine ⟨fun g => ?_,fun g => U.mul_mem (U.mul_mem h g) (U.inv_mem h)⟩
  simpa only [mul_assoc,inv_mul_cancel,mul_one,inv_mul_cancel_left] using
    U.mul_mem (U.inv_mem h) (U.mul_mem g h)

def standardAt : Prop :=
  ∀ g, (secondGL c d J).chart g ∈ L.K v ↔ integralGL (Oᵥ).toSubring g

theorem standard_almost : ∀ᶠ w : Pl in cofinite, ∀ b : Integral B w, standardAt J d b := by
  filter_upwards [J.order,good_diagonal d] with w order diag
  intro b g
  let O := (w.adicCompletionIntegers F).toSubring
  let a := localDiagonal d (algebraMap F (w.adicCompletion F)) 2
  obtain ⟨x,e⟩ := (turned b d).surjective g
  subst g
  change (J.model w).symm ((turned b d).symm (turned b d x)) ∈ L.K w ↔ _
  rw [ContinuousMulEquiv.symm_apply_apply,order,ContinuousMulEquiv.apply_symm_apply]
  let m := Units.mapEquiv b.δ.toRingEquiv.toMulEquiv x
  exact (and_congr (b.order x.val) (b.order x.inv)).trans
    (turn_preserves O a (diag 2).1 (diag 2).2 m).symm

theorem SL_integral (g : SL Kᵥ) (h : g ∈ Line.integralMatrices (Oᵥ).toSubring) :
    integralGL (Oᵥ).toSubring (SpecialLinearGroup.toGL g) :=
  ⟨h,(Line.integralMatrices (Oᵥ).toSubring).inv_mem h⟩

end AtOdd

end FiniteIsometries
end
end ACSP.Arithmetic

