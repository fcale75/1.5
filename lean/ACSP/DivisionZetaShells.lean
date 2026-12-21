import ACSP.DivisionMultiplicativeHaar

/-! # Compact shells indexed by the valuation of the reduced norm -/
namespace ACSP.OddDivision
open MeasureTheory NumberField IsDedekindDomain HeightOneSpectrum Hermitian Hermitian.QuaternionModel
open WithZero IsLocalRing
open scoped Pointwise NNReal ENNReal
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    {A : Type} [NormedDivisionRing A] [StarRing A] [Algebra (v.adicCompletion F) A]
    (C : QuaternionModel (v.adicCompletion F) A)
local notation "Kᵥ" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
local notation "kᵥ" => ResidueField (v.adicCompletionIntegers F)
local notation "qv" => v.asIdeal.absNorm

open ClassSet Picard Weil Filter Topology
variable [IsUltrametricDist A] [ProperSpace A]
    (norm : ∀ x, ‖x‖ = C.absolute x)


def zetaShell (n : ℤ) : Set Aˣ := {u | -(normIndex C u.val) = n}

include norm in
omit [ProperSpace A] [IsUltrametricDist A] in
theorem normIndex_eq (u w : Aˣ) :
    normIndex C u.val = normIndex C w.val ↔ ‖u.val‖ = ‖w.val‖ := by
  have ne (a : Aˣ) := Valued.v.ne_zero_iff.mpr (mt (C.nrd_eq_zero a.val).mp a.ne_zero)
  have eq : Valued.v (C.nrd u.val) = Valued.v (C.nrd w.val) ↔ ‖u.val‖ = ‖w.val‖ := by
    simp only [le_antisymm_iff,← not_lt,reduced_lt C norm]
  refine ⟨fun h => eq.mp ?_,fun h => congrArg log (eq.mpr h)⟩
  rw [← exp_log (ne u),← exp_log (ne w)]
  exact congrArg exp h

include norm in
omit [ProperSpace A] in
theorem index_lc : IsLocallyConstant (fun u : Aˣ => -(normIndex C u.val)) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro y
  filter_upwards [Units.continuous_val.continuousAt.preimage_mem_nhds
    (Metric.ball_mem_nhds y.val (norm_pos_iff.mpr y.ne_zero))] with z hz
  change z.val ∈ Metric.ball y.val ‖y.val‖ at hz
  rw [Metric.mem_ball,dist_eq_norm] at hz
  have eq := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hz.ne
  rw [sub_add_cancel,max_eq_right hz.le] at eq
  exact congrArg Neg.neg ((normIndex_eq C norm z y).mpr eq)

include norm in
omit [IsUltrametricDist A] in
theorem zetaShell_compact (n : ℤ) : IsCompact (zetaShell C n) := by
  rcases (zetaShell C n).eq_empty_or_nonempty with h|⟨u,hu⟩
  · rw [h]; exact isCompact_empty
  rw [Units.isEmbedding_val₀.isCompact_iff]
  have eq : Units.val '' zetaShell C n = Metric.sphere (0:A) ‖u.val‖ := by
    ext y
    rw [Metric.mem_sphere,dist_zero_right]
    change -normIndex C u.val = n at hu
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact (normIndex_eq C norm w u).mp (neg_injective ((show _ = n from hw).trans hu.symm))
    intro e
    let w := Units.mk0 y (norm_pos_iff.mp (e.symm ▸ norm_pos_iff.mpr u.ne_zero))
    refine ⟨w,?_,rfl⟩
    exact (congrArg Neg.neg ((normIndex_eq C norm w u).mpr e)).trans hu
  rw [eq]
  exact isCompact_sphere _ _

end
end ACSP.OddDivision
