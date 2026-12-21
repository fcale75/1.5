import ACSP.IdealIndexChange

/-! # From weights on unit orbits to prime progressions -/
namespace ACSP.PrimeSeries
open NumberField IsDedekindDomain Filter Topology Ideal Asymptotics
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [NumberField K]
local notation "Pl" => HeightOneSpectrum (𝓞 K)
local notation "Idl" => Ideal (𝓞 K)

open scoped nonZeroDivisors
local notation "A₀" => (Ideal (𝓞 K))⁰

local notation "d" => Module.finrank ℚ K
namespace UnitWeight
variable {W : UnitWeight K}

def Slow (W : UnitWeight K) : Prop :=
  ∀ y : 𝓞 K, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : 𝓞 K in cofinite,
    |W.val (x+y) - W.val x| * height x ≤ C

/-- A single system of weights works for every ideal and character.
Translations divisible by p times the norm of A preserve membership in
A and preserve the coefficient once the sign is fixed. -/
theorem control (A : A₀) {p : ℕ} [Fact p.Prime] (χ : DirichletCharacter ℂ p)
    {D : ℝ} (hd : 0 < D) (bal : W.Balanced D) (slow : W.Slow)
    (y : 𝓞 K) (div : ((A.val.absNorm*p : ℕ) : 𝓞 K) ∣ y) :
    W.Controlled A (normChar K χ) y := by
  obtain ⟨C,hc,step⟩ := slow y
  obtain ⟨E,he,ends⟩ := endpoints hd bal y
  let B := E * A.val.absNorm
  let M := (d:ℝ) * height y * 2^d
  have pos : 0 ≤ M := by unfold M; have := height_nonneg y; positivity
  have bp : 0 ≤ B := by unfold B; positivity
  have bound : 0 ≤ 2*M*B^2 + C*B := by positivity
  apply W.controlled_of_decay A (normChar_bound K χ) y (2*M*B^2+C*B)
  filter_upwards [height_large K (height y),step,ends] with x large cw good
  intro s hs ht
  by_cases hx : x ∈ A.val
  · have hxy := A.val.add_mem hx (period_mem A div)
    by_cases active : W.val (x+y) ≠ 0 ∨ W.val x ≠ 0
    · obtain ⟨ha,hb,sign⟩ := good active
      have hp := (height_nonneg y).trans_lt large
      have a : 0 < |fieldNorm (x+y)| := (abs_nonneg _).trans_lt sign
      have b := pos_of_mul_pos_right ((pow_pos hp d).trans_le hb) he.le
      have z : x+y ≠ 0 := by
        intro zero
        simp [zero,fieldNorm] at a
      have ch : |indexNorm A (x+y)-indexNorm A x| * height x ≤ M * height x ^ d :=
        (mul_le_mul_of_nonneg_right (index_change A hx hxy) hp.le).trans (norm_step x y large.le)
      have da : height x ^ d ≤ B * indexNorm A (x+y) := by
        unfold B
        rwa [mul_assoc,index_scaled A hxy]
      have db : height x ^ d ≤ B * indexNorm A x := by
        unfold B
        rwa [mul_assoc,index_scaled A hx]
      rw [pow_succ]
      refine (mul_le_mul_of_nonneg_right (W.lattice_change A (normChar_bound K χ) s
        (val_period A χ div sign)) (by positivity : 0 ≤ height x ^ d * height x)).trans ?_
      exact weighted_change (index_large A hxy a) (index_large A hx b) hs ht
        (W.pos _) (W.val_le_one z) hp.le (pow_pos hp d).le bp pos da db ch cw
    · push Not at active
      simpa only [lattice,term,active.1,active.2,Complex.ofReal_zero,zero_mul,sub_zero,
        norm_zero] using bound
  · have out : x+y ∉ A.val := fun h => hx (by simpa using A.val.sub_mem h (period_mem A div))
    rw [lattice_out W A _ hs out,lattice_out W A _ hs hx,sub_zero,norm_zero,zero_mul]
    exact bound

end UnitWeight

def ArchimedeanWeights : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ (W : UnitWeight K) (D : ℝ),
    0 < D ∧ W.Balanced D ∧ W.Slow

theorem ArchimedeanWeights.translation (h : ArchimedeanWeights) : TranslationBound := by
  intro F _ _ p hp χ _ A
  obtain ⟨W,D,pos,bal,slow⟩ := h F
  exact ⟨W,A.val.absNorm*p,Nat.mul_pos (Ideal.absNorm_pos_of_nonZeroDivisors A) hp.out.pos,
    UnitWeight.control A χ pos bal slow⟩

theorem ArchimedeanWeights.progressions (h : ArchimedeanWeights) : FiniteIdeles.PrimeProgressions :=
  h.translation.progressions

end
end ACSP.PrimeSeries
