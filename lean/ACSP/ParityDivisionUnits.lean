import ACSP.ParityUnits
import ACSP.ReductionDivisionNear

/-! # The unit group of the maximal order at the division place above two -/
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

open FiniteIdeles

local notation "Oᵣ" => r.adicCompletionIntegers F
local notation "Ωᵣ" => AlgebraicClosure (r.adicCompletion F)


namespace DivisionReduction
variable (J : LocalAlgebras B P) (h : B.divisionAt r) (two : (2 : 𝓞 F) ∈ r.asIdeal)
local notation "A" => CompletedDivision.Carrier (completion h)
local notation "C" => CompletedDivision.model (completion h)


private theorem ct_both {K T : Type} [NontriviallyNormedField K] [CompleteSpace K]
    [NormedRing T] [NormedAlgebra K T] [FiniteDimensional K T] [StarRing T]
    (M : QuaternionModel K T) : Continuous M.equiv ∧ Continuous M.equiv.symm :=
  ⟨M.equiv.toLinearEquiv.toContinuousLinearEquiv.continuous,
    M.equiv.symm.toLinearEquiv.toContinuousLinearEquiv.continuous⟩

def chart : L.G r ≃ₜ* (A)ˣ where
  toMulEquiv := (J.model r).toMulEquiv.trans (units h).symm
  continuous_toFun := (Units.continuous_map (f := (coordinates h).symm.toRingEquiv.toMonoidHom)
    (ct_both C).2).comp (J.model r).continuous
  continuous_invFun := (J.model r).symm.continuous.comp
    (Units.continuous_map (f := (coordinates h).toRingEquiv.toMonoidHom) (ct_both C).1)

def maximal (T : Type) [NormedDivisionRing T] [IsUltrametricDist T] : OpenSubgroup Tˣ where
  toSubgroup := (OddDivision.order T).toSubmonoid.units
  isOpen' := by
    have op : IsOpen (OddDivision.order T : Set T) := by
      change IsOpen {x : T | ‖x‖ ≤ 1}
      simpa [Metric.closedBall] using IsUltrametricDist.isOpen_closedBall (0 : T) one_ne_zero
    exact (op.preimage Units.continuous_val).inter (op.preimage (Units.continuous_val.comp continuous_inv))

theorem compact_maximal (T : Type) [NormedDivisionRing T] [IsUltrametricDist T] [ProperSpace T] :
    IsCompact (maximal T : Set Tˣ) := by
  have cp : IsCompact (OddDivision.order T : Set T) := by
    change IsCompact {x : T | ‖x‖ ≤ 1}
    simpa [Metric.closedBall] using isCompact_closedBall (0 : T) 1
  exact Submonoid.units_isCompact cp

theorem scalar_integral (b : Kᵣˣ) (hb : b ∈ localUnits r) :
    chart J h (J.scalar r b) ∈ maximal A := by
  have bound (x : Kᵣˣ) (hx : x.val ∈ Oᵣ) : ‖(chart J h (J.scalar r x)).val‖ ≤ 1 := by
    change ‖(coordinates h).symm (J.model r (J.scalar r x)).val‖ ≤ 1
    rw [J.scalar_apply]
    change ‖(coordinates h).symm (algebraMap Kᵣ Dᵣ x.val)‖ ≤ 1
    rw [AlgEquiv.commutes]
    exact ((C).absolute_scalar x.val).trans_le (Valued.toNormedField.norm_le_one_iff.mpr hx)
  refine ⟨bound b hb.1,?_⟩
  have e := bound b⁻¹ hb.2
  rw [map_inv,map_inv] at e
  exact e

theorem full_image (g : (P.norms.n r).ker) :
    g.val ∈ ((atDivision h two).localInclusion J).range := by
  let b := chart J h g.val
  have e : coordinates h b.val = (J.model r g.val).val :=
    congrArg Units.val ((units h).apply_symm_apply _)
  have nr : b.val * star b.val = 1 := by
    apply (coordinates h).injective
    have st : coordinates h (star b.val) = star (coordinates h b.val) := (C).conj _
    rw [map_mul,st,e,← J.norm,MonoidHom.mem_ker.mp g.property,Units.val_one,map_one,map_one]
  let y : unitary A := ⟨b.val,Unitary.mem_iff.mpr ⟨mul_eq_one_comm.mp nr,nr⟩⟩
  have hit : J.model r g.val ∈ (atDivision h two).q.range := by
    rw [atDivision_range]
    exact ⟨y,Units.ext e⟩
  obtain ⟨u,hu⟩ := hit
  refine ⟨u,?_⟩
  exact (congrArg (J.model r).symm hu).trans ((J.model r).symm_apply_apply _)

def atReduction : AtOdd.AtReduction J (atDivision h two) where
  U := (maximal A).comap (chart J h).toMonoidHom (chart J h).continuous
  cp := by
    have := proper h
    exact (chart J h).toHomeomorph.isCompact_preimage.mpr (compact_maximal A)
  scalars _ b := scalar_integral J h _ b
  full g _ := full_image J h two g

end DivisionReduction

end FiniteIsometries
end
end ACSP.Arithmetic

