import ACSP.AdelicScalarInclusion
import ACSP.SingleDenominator
import ACSP.IntegralMatrixTest
import ACSP.IdeleTopology

/-! # Every integral finite adele agrees with a global integer modulo n -/
namespace ACSP.Picard.Sim.Away.Quadratic
open NumberField IsDedekindDomain Geometric Local Topology Filter
open scoped NumberField.AdeleRing TensorProduct Classical
noncomputable section
variable {F : Type} [Field F] [NumberField F]
local notation "S" => 𝔸ᶠ[ℚ]
local notation "A" => 𝔸ᶠ[F]
local notation "P" => HeightOneSpectrum (𝓞 ℚ)
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "T" => 𝔸ᶠ[ℚ] ⊗[ℚ] F
attribute [local instance] hausdorff
set_option maxHeartbeats 1100000

open HeightOneSpectrum Arithmetic.Principal FiniteIdeles
attribute [local instance] Hermitian.PrimeTopology.field Hermitian.PrimeTopology.charZero
local notation "O" => 𝓞 F
local notation "ι" => algebraMap (𝓞 F) F
local notation "j" => algebraMap F 𝔸ᶠ[F]
variable (v : HeightOneSpectrum (𝓞 F))
local notation "K" => v.adicCompletion F
local notation "V" => v.adicCompletionIntegers F
local notation "i" => algebraMap F (v.adicCompletion F)

theorem local_integer_approx (n : ℕ+) (x : K) (hx : x ∈ V) :
    ∃ z : O, (i) (n.val : F)⁻¹ * ((i) ((ι) z) - x) ∈ V := by
  let U := (V : Set (K)) ∩ {y : K | (i) (n.val : F)⁻¹ * (y - x) ∈ V}
  have op : IsOpen U := (Valued.isOpen_integer _).inter
    ((Valued.isOpen_integer _).preimage (continuous_const.mul (continuous_id.sub continuous_const)))
  have mem : x ∈ U := ⟨hx,by simp⟩
  obtain ⟨y,hy,away⟩ := Arithmetic.SplitApprox.scalar v U op ⟨x,mem⟩
  have int : y ∈ (ι).range := by
    rw [integer_iff]
    intro w
    rcases eq_or_ne w v with rfl | hw
    · exact hy.1
    exact away w hw
  obtain ⟨z,rfl⟩ := int
  exact ⟨z,hy.2⟩

theorem local_power_divisible (n : ℕ+) (x : O)
    (hx : x ∈ v.asIdeal ^ multiplicity v.asIdeal (Ideal.span {(n.val:O)})) :
    (i) (n.val : F)⁻¹ * (i) ((ι) x) ∈ V := by
  have nz : (n.val : O) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
  have hn : v.intValuation (n.val : O) ≠ 0 := v.intValuation_ne_zero _ nz
  have h : v.intValuation x ≤ v.intValuation (n.val : O) := by
    rw [v.intValuation_eq_exp_neg_multiplicity nz]
    exact (v.intValuation_le_pow_iff_mem _ _).mpr hx
  change Valued.v ((i) (n.val : F)⁻¹ * (i) ((ι) x)) ≤ 1
  have eq (z : F) : Valued.v ((i) z) = v.valuation F z :=
    adicCompletion.valued_coe F v z
  rw [← map_mul,eq,map_mul,map_inv₀,
    ← map_natCast (ι),valuation_of_algebraMap,valuation_of_algebraMap,
    inv_mul_le_iff₀ (pos_of_ne_zero hn),mul_one]
  exact h

theorem integral_approx_mod (x : A) (hx : x ∈ FiniteIdeles.integral F) (n : ℕ+) :
    ∃ z : O, (j) (n.val:F)⁻¹ * ((j) ((ι) z) - x) ∈ FiniteIdeles.integral F := by
  let W := {w : Pl | (j) (n.val:F)⁻¹ w ∉ w.adicCompletionIntegers F}
  have fin : W.Finite := eventually_cofinite.mp ((j) (n.val:F)⁻¹).eventually
  let _ := fin.fintype
  let J (w : W) := w.val.asIdeal ^ multiplicity w.val.asIdeal (Ideal.span {(n.val:O)})
  have cop : Pairwise (fun w u => IsCoprime (J w) (J u)) := by
    intro w u ne
    exact IsCoprime.pow (Ideal.isCoprime_of_isMaximal
      (fun eq => ne (Subtype.ext (asIdeal_injective eq))))
  choose y hy using fun w : W => local_integer_approx w.val n (x w.val) (hx w.val)
  obtain ⟨z,hz⟩ := Ideal.exists_forall_sub_mem_ideal (I := J) cop y
  refine ⟨z,?_⟩
  intro w
  let a := algebraMap F (w.adicCompletion F)
  change a (n.val:F)⁻¹ * (a ((ι) z) - x w) ∈ w.adicCompletionIntegers F
  by_cases hw : w ∈ W
  · let u : W := ⟨w,hw⟩
    have h := local_power_divisible w n _ (hz u)
    rw [map_sub,map_sub] at h
    have e : a ((ι) z) - x w =
        (a ((ι) z) - a ((ι) (y u))) + (a ((ι) (y u)) - x w) := by abel
    rw [e,mul_add]
    exact add_mem h (hy u)
  exact mul_mem (not_not.mp hw) (sub_mem (coe_algebraMap_mem (𝓞 F) F w _) (hx w))

end
end ACSP.Picard.Sim.Away.Quadratic

