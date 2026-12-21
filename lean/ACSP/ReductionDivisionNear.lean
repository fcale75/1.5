import ACSP.DivisionReductionAction

/-! # Reduction works around every point of unit reduced norm -/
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

open IsLocalRing
local notation "Oᵣ" => r.adicCompletionIntegers F
namespace DivisionReduction
variable (h : B.divisionAt r) (two : (2 : 𝓞 F) ∈ r.asIdeal)
local notation "A" => CompletedDivision.Carrier (completion h)
local notation "C" => CompletedDivision.model (completion h)
private theorem norm_near {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    {x : K} (hx : ‖x‖ = 1) : ∀ᶠ y in 𝓝 x, ‖y‖ = 1 := by
  filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
  rw [Metric.mem_ball,dist_eq_norm,sub_eq_add_neg] at hy
  have e : ‖-x‖ = 1 := (norm_neg _).trans hx
  exact (IsUltrametricDist.norm_eq_of_add_norm_lt_max
    (hy.trans_le (e ▸ le_max_right ‖y‖ ‖-x‖))).trans e

include h two in
theorem exists_reduction :
    ∃ R : ReductionAtTwo B r, R.q.range = (lift h).range ∧
      ∀ x, ‖FiniteQuaternions.reduced B r x‖ = 1 → R.neighborhood x := by
  have := proper h
  obtain ⟨k,field,fin,π,ker⟩ := residue_field A
  refine ⟨reduction h two π ker,rfl,fun x hx => ?_⟩
  refine ((FiniteQuaternions.reduced_ct B r).continuousAt.eventually (norm_near hx)).mono ?_
  rintro _ hy z rfl
  exact normalizes h two π ker z hy

def atDivision : ReductionAtTwo B r := (exists_reduction h two).choose

theorem atDivision_range : (atDivision h two).q.range = (lift h).range :=
  (exists_reduction h two).choose_spec.1

theorem atDivision_near (x : Dᵣ) (hx : ‖FiniteQuaternions.reduced B r x‖ = 1) :
    (atDivision h two).neighborhood x := (exists_reduction h two).choose_spec.2 x hx

end DivisionReduction

end FiniteIsometries
end
end ACSP.Arithmetic

