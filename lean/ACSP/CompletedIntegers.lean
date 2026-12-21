import ACSP.ChoiceOfPlaces
import Mathlib.RingTheory.RamificationInertia.Ramification
import ACSP.HamiltonField
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.RingTheory.AdicCompletion.Topology
/-! Powers of the maximal ideal define the topology on the completed
ring of integers. Completeness therefore gives Hensel's lemma. -/
namespace ACSP.LocalHamilton
noncomputable section
open Topology Filter
open ACSP NumberField IsDedekindDomain HeightOneSpectrum IsLocalRing IsDiscreteValuationRing
open scoped WithZero
variable {F : Type} [Field F] [NumberField F] (v : Balls.Place F)
local notation "O" => (v.adicCompletionIntegers F)
local notation "L" => (v.adicCompletion F)

theorem small (x : O) : residue O x = 0 ↔ Valued.v x.val < 1 := by
  rw [← not_iff_not, ← ne_eq, residue_ne_zero_iff_isUnit,adicCompletionIntegers.isUnit_iff_valued_eq_one,
    not_lt]
  exact ⟨fun h => le_of_eq h.symm,fun h => le_antisymm x.property h⟩

theorem valued_integer (a : 𝓞 F) :
    Valued.v ((algebraMap (𝓞 F) O a).val) = v.intValuation a := by
  rw [algebraMap_adicCompletionIntegers_apply,adicCompletion.valued_coe,valuation_of_algebraMap]

theorem uniformizer :
    ∃ π : O, Valued.v π.val = WithZero.exp (-1 : ℤ) ∧ maximalIdeal O = Ideal.span {π} := by
  obtain ⟨a,ha⟩ := v.intValuation_exists_uniformizer
  let π := algebraMap (𝓞 F) O a
  have e : Valued.v π.val = WithZero.exp (-1 : ℤ) := (valued_integer v a).trans ha
  refine ⟨π,e,?_⟩
  ext x
  rw [← residue_eq_zero_iff,small,Ideal.mem_span_singleton,
    (adicCompletionIntegers.integers F v).dvd_iff_le]
  change Valued.v x.val < 1 ↔ Valued.v x.val ≤ Valued.v π.val
  rw [e]
  by_cases h : Valued.v x.val = 0
  · simp [h]
  rw [← WithZero.exp_log h,← WithZero.exp_zero (M := ℤ),WithZero.exp_lt_exp,WithZero.exp_le_exp]
  omega

theorem power (x : O) (n : ℕ) :
    x ∈ maximalIdeal O ^ n ↔ Valued.v x.val ≤ WithZero.exp (-(n:ℤ)) := by
  obtain ⟨π,hπ,eq⟩ := uniformizer v
  rw [eq,Ideal.span_singleton_pow,Ideal.mem_span_singleton,
    (adicCompletionIntegers.integers F v).dvd_iff_le,map_pow,map_pow]
  change Valued.v x.val ≤ Valued.v π.val ^ n ↔ _
  rw [hπ,← WithZero.exp_nsmul,nsmul_eq_mul,mul_neg_one]

theorem adic : IsAdic (maximalIdeal O) := by
  obtain ⟨π,hπ,eq⟩ := uniformizer v
  have nz : π.val ≠ 0 := fun h => by rw [h,map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  have lt : ‖π.val‖ < 1 := by
    apply Valued.toNormedField.norm_lt_one_iff.mpr
    rw [hπ,← WithZero.exp_zero (M := ℤ),WithZero.exp_lt_exp]
    decide
  have mem (x : O) (n : ℕ) : x ∈ maximalIdeal O ^ n ↔ ‖x.val‖ ≤ ‖π.val‖^n := by
    rw [← norm_pow,Valued.toNormedField.norm_le_iff,map_pow,hπ,
      ← WithZero.exp_nsmul,nsmul_eq_mul,mul_neg_one,power]
  rw [isAdic_iff]
  constructor
  · intro n
    apply (maximalIdeal O ^ n).toAddSubgroup.isOpen_of_mem_nhds (g := 0)
    apply Metric.mem_nhds_iff.mpr
    refine ⟨_,pow_pos (norm_pos_iff.mpr nz) n,fun x hx => (mem x n).mpr ?_⟩
    rw [Metric.mem_ball,dist_zero_right] at hx
    exact hx.le
  intro s hs
  obtain ⟨ε,hε,h⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hε lt
  refine ⟨n,fun x hx => h ?_⟩
  rw [Metric.mem_ball,dist_zero_right]
  exact lt_of_le_of_lt ((mem x n).mp hx) hn

theorem henselian : HenselianRing O (maximalIdeal O) := by
  have closed : IsClosed (O : Set L) := Valued.isClosed_integer L
  have complete : CompleteSpace O := IsClosed.completeSpace_coe (s := (O : Set L))
  have := (adic v).isAdicComplete_iff.mpr ⟨complete,inferInstance⟩
  infer_instance

end
end ACSP.LocalHamilton
