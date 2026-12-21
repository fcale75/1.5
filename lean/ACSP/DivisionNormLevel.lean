import ACSP.UnramifiedNormBasis
import ACSP.SplitCuspidalParity

/-! # Translation by the division algebra at maximal level above two -/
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

open FiniteIdeles TwoLines

local notation "Oᵣ" => r.adicCompletionIntegers F

namespace DivisionReduction
variable (J : LocalAlgebras B P) (h : B.divisionAt r) (two : (2 : 𝓞 F) ∈ r.asIdeal)

theorem absolute_norm (g : L.G r) :
    ‖(chart J h g).val‖ = Real.sqrt ‖(P.norms.n r g).val‖ := by
  have eq : (P.norms.n r g).val = (FiniteQuaternions.norm B r (J.model r g)).val := by
    apply (algebraMap Kᵣ Dᵣ).injective
    rw [J.norm,FiniteQuaternions.scalar]
  rw [eq]
  exact norm_eq h (J.model r g)

theorem unit_iff (g : L.G r) :
    g ∈ (atReduction J h two).U ↔ P.norms.n r g ∈ localUnits r := by
  refine ⟨LocalGroups.compact_units r (P.norms.ct r)
    (K := (atReduction J h two).U.toSubgroup) (atReduction J h two).cp g,?_⟩
  have bound (x : L.G r) (hx : (P.norms.n r x).val ∈ Oᵣ) :
      ‖(chart J h x).val‖ ≤ 1 := by
    rw [absolute_norm]
    exact (Real.sqrt_le_sqrt (Valued.toNormedField.norm_le_one_iff.mpr hx)).trans_eq Real.sqrt_one
  intro hg
  refine ⟨bound g hg.1,?_⟩
  have e := bound g⁻¹ (by rw [map_inv]; exact hg.2)
  rw [map_inv] at e
  exact e

theorem scalar_norm (J : LocalAlgebras B P) (u : Kᵣˣ) :
    P.norms.n r (J.scalar r u) = u^2 := by
  apply Units.ext
  apply (algebraMap Kᵣ Dᵣ).injective
  rw [J.norm,J.scalar_apply,Units.val_pow_eq_pow_val]
  let ι := algebraMap Kᵣ Dᵣ
  change ι u.val * star (ι u.val) = ι (u.val^2)
  rw [(B.localModel (algebraMap F Kᵣ)).star_scalar,map_pow,sq]

theorem translations (Y : L.Box) (level : Y.U r = (atReduction J h two).U) :
    NormTranslations (withScalars J.points.scalar Y.level.toSubgroup)
      (L.factor r).incl (P.norms.n r) (localUnits r) := by
  refine ⟨P.norms.surj r,?_,?_,?_⟩
  · intro g
    have norm : (L.factor r).incl g ∈ Subgroup.normalizer (Y.level.toSubgroup : Set L.H) := by
      apply Y.incl_normalizes
      rw [level,Subgroup.mem_normalizer_iff]
      intro y
      change y ∈ (atReduction J h two).U ↔ g*y*g⁻¹ ∈ (atReduction J h two).U
      rw [unit_iff,unit_iff,map_mul,map_mul,map_inv,mul_comm (P.norms.n r g),mul_inv_cancel_right]
    let _ := Subgroup.normal_of_le_center J.points.central
    have n : (L.factor r).incl g ∈ Subgroup.normalizer (J.points.scalar.range : Set L.H) := by
      rw [Subgroup.normalizer_eq_top]
      exact Subgroup.mem_top _
    rw [Subgroup.mem_normalizer_iff_map_conj_eq,withScalars,Subgroup.map_sup,
      Subgroup.mem_normalizer_iff_map_conj_eq.mp n,
      Subgroup.mem_normalizer_iff_map_conj_eq.mp norm]
  · intro g hg
    apply (show Y.level.toSubgroup ≤ withScalars J.points.scalar Y.level.toSubgroup from le_sup_right)
    exact (Y.incl_mem g).mpr (level.symm ▸ (unit_iff J h two g).mpr hg)
  intro u
  exact ⟨J.scalar r u,scalar_norm J u,
    (show J.points.scalar.range ≤ withScalars J.points.scalar Y.level.toSubgroup from le_sup_left)
      (AtOdd.scalar_single J u)⟩

end DivisionReduction
end FiniteIsometries
end
end ACSP.Arithmetic
