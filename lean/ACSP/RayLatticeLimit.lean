import ACSP.RayTranslation

/-! # A finite limit at one for nontrivial quadratic characters on the norm quotient

The norm cutoff keeps all real embeddings of active generators away
from zero. Hence a fixed translation eventually preserves all signs.
-/
namespace ACSP.PrimeSeries
open NumberField IsDedekindDomain Filter Topology Hecke QuadraticForms FiniteIdeles SquareClasses
open scoped Classical nonZeroDivisors NumberField.AdeleRing
noncomputable section
variable {K : Type} [Field K] [NumberField K]
local notation "Pl" => HeightOneSpectrum (𝓞 K)
local notation "Idl" => Ideal (𝓞 K)
local notation "Ad" => 𝔸ᶠ[K]ˣ
local notation "A₀" => (Ideal (𝓞 K))⁰
local notation "Kᵥ" v:max => HeightOneSpectrum.adicCompletion K v
local notation "ιᵥ" v:max => algebraMap K (HeightOneSpectrum.adicCompletion K v)
variable {S : Set (HeightOneSpectrum (𝓞 K))} {q : HeightOneSpectrum (𝓞 K)}
open Hermitian Arithmetic.FiniteIsometries
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
local notation "d" => Module.finrank ℚ K
variable {a : K} {χ : 𝔸ᶠ[K]ˣ →* C2}
namespace Ray
variable (R : Ray a S χ)

open UnitWeight

theorem controlled (A : A₀) {W : UnitWeight K}
    {D : ℝ} (hd : 0 < D) (bal : W.Balanced D) (slow : W.Slow)
    {p : ℕ} (per : ∀ x y : 𝓞 K, x ∈ A.val → x ≠ 0 → x+y ≠ 0 →
      ((A.val.absNorm*p : ℕ) : 𝓞 K) ∣ y →
      (∀ σ : K →+* ℝ, 0 < σ (↑(x+y) : K) / σ (x:K)) →
      R.coeff (idealOf A (x+y)) = R.coeff (idealOf A x))
    (y : 𝓞 K) (div : ((A.val.absNorm*p : ℕ) : 𝓞 K) ∣ y) :
    W.Controlled A R.coeff y := by
  obtain ⟨C,hc,step⟩ := slow y
  obtain ⟨E,he,ends⟩ := endpoints hd bal y
  let B := E * A.val.absNorm
  let M := (d:ℝ) * height y * 2^d
  have pos : 0 ≤ M := by unfold M; have := height_nonneg y; positivity
  have bp : 0 ≤ B := by unfold B; positivity
  have bound : 0 ≤ 2*M*B^2 + C*B := by positivity
  apply W.controlled_of_decay A R.coeff_bound y (2*M*B^2+C*B)
  filter_upwards [height_large K (height y),height_large K (E * height y),step,ends] with x large cone cw good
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
      have nx : x ≠ 0 := by
        intro zero
        simp [zero,fieldNorm] at b
      have ch : |indexNorm A (x+y)-indexNorm A x| * height x ≤ M * height x ^ d :=
        (mul_le_mul_of_nonneg_right (index_change A hx hxy) hp.le).trans (norm_step x y large.le)
      have da : height x ^ d ≤ B * indexNorm A (x+y) := by
        unfold B
        rwa [mul_assoc,index_scaled A hxy]
      have db : height x ^ d ≤ B * indexNorm A x := by
        unfold B
        rwa [mul_assoc,index_scaled A hx]
      rw [pow_succ]
      refine (mul_le_mul_of_nonneg_right (W.lattice_change A R.coeff_bound s
        (per x y hx nx z div (Ray.ratio_positive he nx hb cone))) (by positivity : 0 ≤ height x ^ d * height x)).trans ?_
      exact weighted_change (index_large A hxy a) (index_large A hx b) hs ht
        (W.pos _) (W.val_le_one z) hp.le (pow_pos hp d).le bp pos da db ch cw
    · push Not at active
      simpa only [lattice,term,active.1,active.2,Complex.ofReal_zero,zero_mul,sub_zero,
        norm_zero] using bound
  · have out : x+y ∉ A.val := fun h => hx (by simpa using A.val.sub_mem h (period_mem A div))
    rw [lattice_out W A _ hs out,lattice_out W A _ hs hx,sub_zero,norm_zero,zero_mul]
    exact bound

theorem class_limit (A : A₀) :
    ∃ b : ℕ, ∀ v : Pl, b < below v →
      ∃ z : ℂ, Tendsto (classDifference A R.coeff v.asIdeal) (𝓝[>] 1) (𝓝 z) := by
  obtain ⟨W,D,pos,bal,slow⟩ := archimedean_weights K
  obtain ⟨p,hp,per⟩ := R.period A
  have hm := Nat.mul_pos (Ideal.absNorm_pos_of_nonZeroDivisors A) hp
  exact ⟨_,W.class_limit A _ R.coeff_bound hm (R.controlled A pos bal slow per)⟩

theorem limit (ne : χ ≠ 1) :
    ∃ z : ℂ, Tendsto (twist R.coeff) (𝓝[>] 1) (𝓝 z) := by
  choose b lim using fun C : ClassGroup (𝓞 K) => R.class_limit (representative C)
  obtain ⟨m,hm⟩ := (Set.finite_range b).exists_le
  have bad := eventually_cofinite.mp (Counting.avoids_almost (F := K) (Set.finite_Iic m))
  obtain ⟨v,out,hit⟩ := normRay.detect R.pr R.ker ne Set.subset_union_left (R.fin.union bad)
  obtain ⟨π,hπ⟩ := exists_idele_uniformizer v
  have large : m < below v := lt_of_not_ge (by
    intro h
    exact out (Or.inr (fun nh => nh h)))
  have value : R.coeff v.asIdeal ≠ 1 := by
    rw [R.coeff_prime (fun h => out (Or.inl h)) hπ,TwoLines.weight_neg (hit π hπ)]
    norm_num
  obtain ⟨z,hz⟩ := difference_limit R.coeff_bound v.asIdeal
    (fun C => lim C v ((hm _ ⟨C,rfl⟩).trans_lt large))
  exact ⟨_,limit_of_difference R.coeff_bound v.ne_bot value hz⟩

end Ray

end
end ACSP.PrimeSeries
