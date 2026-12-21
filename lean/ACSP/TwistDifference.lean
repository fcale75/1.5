import ACSP.NormCharacterPrime

/-! # Cancellation by subtracting the sum over multiples of an ideal -/
namespace ACSP.PrimeSeries
open NumberField IsDedekindDomain Filter Topology Ideal Asymptotics
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [NumberField K]
local notation "Pl" => HeightOneSpectrum (𝓞 K)
local notation "Idl" => Ideal (𝓞 K)

variable {χ : Ideal (𝓞 K) →* ℂ} {s : ℝ}

def idealTerm (χ : Idl →* ℂ) (s : ℝ) (I : Idl) := χ I * (mass s I : ℂ)

/-- Subtract the sum over multiples of J with multiplicity NJ. -/
def differenceTerm (χ : Idl →* ℂ) (J : Idl) (s : ℝ) (I : Idl) :=
  idealTerm χ s I - (J.absNorm : ℂ) * {A | J ∣ A}.indicator (idealTerm χ s) I

def differenceSum (χ : Idl →* ℂ) (J : Idl) (s : ℝ) :=
  ∑' I, differenceTerm χ J s I

theorem idealTerm_sum (hz : ∀ I, ‖χ I‖ ≤ 1) (hs : 1 < s) :
    Summable (idealTerm χ s) := by
  apply (summable K hs).of_norm_bounded
  intro I
  simp only [idealTerm,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mass_nonneg s I)]
  exact mul_le_of_le_one_left (mass_nonneg _ _) (hz I)

theorem differenceTerm_sum (hz : ∀ I, ‖χ I‖ ≤ 1) (J : Idl) (hs : 1 < s) :
    Summable (differenceTerm χ J s) :=
  (idealTerm_sum hz hs).sub (((idealTerm_sum hz hs).indicator {A | J ∣ A}).mul_left _)

def differenceFactor (χ : Idl →* ℂ) (J : Idl) (s : ℝ) :=
  1 - (J.absNorm : ℂ) * idealTerm χ s J

theorem difference_eq (hz : ∀ I, ‖χ I‖ ≤ 1) {J : Ideal (𝓞 K)} (ne : J ≠ 0) (hs : 1 < s) :
    differenceSum χ J s = twist χ s * differenceFactor χ J s := by
  let g := {A | J ∣ A}.indicator (idealTerm χ s)
  have inj : Function.Injective (fun I : Idl => J*I) := mul_right_injective₀ ne
  have support : Function.support g ⊆ Set.range (fun I : Idl => J*I) := by
    rintro I h
    by_cases d : J ∣ I
    · obtain ⟨A,e⟩ := d
      exact ⟨A,e.symm⟩
    exact (h (Set.indicator_of_notMem (show I ∉ {A | J ∣ A} from d) _)).elim
  have factor (I : Idl) : g (J*I) = idealTerm χ s J * idealTerm χ s I := by
    rw [show g (J*I) = idealTerm χ s (J*I) from
      Set.indicator_of_mem (show J*I ∈ {A | J ∣ A} from dvd_mul_right _ _) _]
    simp only [idealTerm,map_mul,mass_mul,Complex.ofReal_mul]
    ring
  have sm := idealTerm_sum hz hs
  have sg : Summable g := sm.indicator _
  unfold differenceSum differenceTerm
  rw [sm.tsum_sub (sg.mul_left _),tsum_mul_left,← inj.tsum_eq support]
  simp_rw [factor]
  rw [tsum_mul_left]
  change twist χ s - (J.absNorm : ℂ) * (idealTerm χ s J * twist χ s) = _
  unfold differenceFactor
  ring

theorem factor_at_one (χ : Idl →* ℂ) {J : Ideal (𝓞 K)} (ne : J ≠ 0) :
    Tendsto (differenceFactor χ J) (𝓝[>] 1) (𝓝 (1-χ J)) := by
  have pos : 0 < (J.absNorm : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp ne))
  have c : Continuous (differenceFactor χ J) := by
    unfold differenceFactor idealTerm mass
    fun_prop (disch := positivity)
  have e : differenceFactor χ J 1 = 1-χ J := by
    have nz : (J.absNorm : ℂ) ≠ 0 := by exact_mod_cast pos.ne'
    rw [differenceFactor,idealTerm,mass,Real.rpow_neg_one,Complex.ofReal_inv,
      Complex.ofReal_natCast,mul_left_comm,mul_inv_cancel₀ nz,mul_one]
  rw [← e]
  exact c.continuousWithinAt

/-- When χ(J) is not one, the pole question reduces to a sum with
mean zero on the residue classes modulo J. -/
theorem limit_of_difference (hz : ∀ I, ‖χ I‖ ≤ 1) {J : Ideal (𝓞 K)} (ne : J ≠ 0)
    (value : χ J ≠ 1) {z : ℂ} (h : Tendsto (differenceSum χ J) (𝓝[>] 1) (𝓝 z)) :
    Tendsto (twist χ) (𝓝[>] 1) (𝓝 (z/(1-χ J))) := by
  have d := factor_at_one χ ne
  have nz : 1 - χ J ≠ 0 := sub_ne_zero.mpr value.symm
  apply (h.div d nz).congr'
  filter_upwards [self_mem_nhdsWithin,d.eventually_ne nz] with s hs ok
  exact (congrArg (· / differenceFactor χ J s) (difference_eq hz ne hs)).trans
    (mul_div_cancel_right₀ _ ok)

end
end ACSP.PrimeSeries
