import ACSP.SplitPrimeMass

/-! # Bounding the sum of prime terms over a prime of the base -/
namespace ACSP.PrimeSeries
open NumberField IsDedekindDomain Filter Topology Ideal Asymptotics
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [NumberField K]
local notation "Pl" => HeightOneSpectrum (𝓞 K)
local notation "Idl" => Ideal (𝓞 K)

variable {L : Type} [Field L] [NumberField L] [Algebra K L]
local notation "Pr" => HeightOneSpectrum (𝓞 L)


theorem mass_above_le {s : ℝ} (hs : 1 ≤ s) {w : Pr} {v : Pl}
    (over : w.under (𝓞 K) = v) {n : ℕ} (le : n ≤ w.asIdeal.inertiaDeg (𝓞 K)) :
    mass s w.asIdeal ≤ mass ((n:ℝ)*s) v.asIdeal := by
  have : w.asIdeal.LiesOver v.asIdeal := (Ideal.liesOver_iff _ _).mpr
    (congrArg HeightOneSpectrum.asIdeal over.symm)
  rw [mass,← Ideal.absNorm_pow_inertiaDeg v.asIdeal,Nat.cast_pow,
    ← Real.rpow_natCast_mul (norm_pos v).le,mul_neg]
  refine decreasing (s := (n:ℝ)*s) (t := (w.asIdeal.inertiaDeg (𝓞 K) : ℝ)*s) ?_ v
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) (by linarith)

theorem above_bound (v : Pl) (s B : ℝ) (pos : 0 ≤ B)
    (h : ∀ w : Pr, w.under (𝓞 K) = v → 4 * mass s w.asIdeal ≤ B)
    (deg : Module.finrank K L = 2) :
    2 * aboveMass K L s v ≤ B := by
  let T := {w : Pr // w.under (𝓞 K) = v}
  let _ : Fintype T := Fintype.ofEquiv _ (aboveEquiv v).symm
  have card : Fintype.card T ≤ 2 := by
    rw [← deg,IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L,
      ← Ideal.sum_ramification_inertia_eq_finrank v.asIdeal,
      Fintype.card_congr (aboveEquiv (L := L) v),← Finset.card_univ,Finset.card_eq_sum_ones]
    apply Finset.sum_le_sum
    intro q _
    have : q.val.IsPrime := q.property.1
    exact Nat.mul_pos (q.val.ramificationIdx_pos _) (q.val.inertiaDeg_pos _)
  rw [aboveMass,tsum_fintype]
  have b := Finset.sum_le_card_nsmul Finset.univ (fun w : T => 4 * mass s w.val.asIdeal)
    B (fun w _ => h w.val w.property)
  rw [← Finset.mul_sum,Finset.card_univ,nsmul_eq_mul] at b
  have c := mul_le_mul_of_nonneg_right (show (Fintype.card T:ℝ) ≤ 2 by exact_mod_cast card) pos
  linarith only [b,c]

end
end ACSP.PrimeSeries
