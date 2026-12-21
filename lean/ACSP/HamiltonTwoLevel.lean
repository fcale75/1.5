import ACSP.HamiltonTwoEntries

/-! # Small compact open subgroups above two -/
namespace ACSP.Arithmetic.HamiltonSplit
open Hermitian Hermitian.QuaternionModel Hermitian.QuaternionModel.Hamilton Module Topology
open NumberField IsDedekindDomain Filter Inversion.Integrality
open scoped Quaternion Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper

variable {F D I J : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (B : QuaternionModel F D) (b : Basis J ℚ F) (d : I → Fˣ)
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "L" => FiniteIsometries.groups B d
local notation "δ" => FiniteIsometries.diagonal B d
local notation "Mat" => Matrix (I × J) (I × J) Rational
local notation "G" => Form.group (hermitian d B)

variable (v : HeightOneSpectrum (𝓞 F))
local notation "T" => FiniteIsometries.factors B d
local notation "σ" => algebraMap F (HeightOneSpectrum.adicCompletion F v)

omit [Fintype J] [DecidableEq J] in
theorem difference_continuous (i : Positions I J) :
    Continuous fun g : (L).G v => localDifference B b d v g i := by
  let x := (B.toLocal σ) ∘ (axis b i.1 : I → D)
  have ct := (continuous_apply i.2.1).comp ((continuous_apply x).comp ((T).topology v).continuous)
  exact (continuous_apply i.2.2).comp ((IntegralCoefficients.homeo B v).continuous.comp
    (ct.sub continuous_const))

omit [Fintype J] [DecidableEq J] in
theorem difference_one (i : Positions I J) : localDifference B b d v 1 i = 0 := by
  have h := local_difference B b d v 1 i
  rw [map_one] at h
  refine h.trans ?_
  change (σ) (B.vector.symm (axis b i.1 i.2.1 - axis b i.1 i.2.1) i.2.2) = 0
  rw [sub_self,map_zero,Pi.zero_apply,map_zero]

omit [DecidableEq J] in
theorem small_at (n : ℕ) :
    ∃ K : OpenSubgroup ((L).G v), IsCompact (K : Set ((L).G v)) ∧
      ∀ g : G, (δ) g v ∈ K → ∀ i, v.valuation F (difference B b d g i / (n:F)) ≤ 1 := by
  let O := v.adicCompletionIntegers F
  have op : IsOpen (O : Set (v.adicCompletion F)) := Valued.isOpen_integer _
  have near : ∀ᶠ y : (L).G v in 𝓝 1, ∀ i : Positions I J,
      localDifference B b d v y i / (n:v.adicCompletion F) ∈ O := by
    apply eventually_all.mpr
    intro i
    apply ((difference_continuous B b d v i).div_const (n:v.adicCompletion F)).continuousAt
      (op.mem_nhds ?_)
    simp only [SetLike.mem_coe,difference_one,zero_div]
    exact O.zero_mem
  have cp := isCompact_iff_compactSpace.mpr ((L).compact v)
  have := cp.locallyCompactSpace_of_mem_nhds_of_group (((L).K v).isOpen.mem_nhds ((L).K v).one_mem)
  obtain ⟨K,hk,h⟩ := ClassSet.compact_level near
  refine ⟨K,hk,?_⟩
  intro g hg i
  rw [← HeightOneSpectrum.adicCompletion.valued_coe F v]
  change Valued.v ((σ) (difference B b d g i / (n:F))) ≤ 1
  rw [map_div₀,map_natCast,← local_difference]
  exact h hg i

end
end ACSP.Arithmetic.HamiltonSplit
