import ACSP.CyclotomicPrimeSum

/-! # Nonvanishing from the pole over the cyclotomic extension -/
namespace ACSP.PrimeSeries
open NumberField IsDedekindDomain Filter Topology Ideal Asymptotics
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [NumberField K]
local notation "Pl" => HeightOneSpectrum (𝓞 K)
local notation "Idl" => Ideal (𝓞 K)

variable {p : ℕ} [hp : Fact p.Prime]
local notation "X" => DirichletCharacter ℂ p

open Real
variable {L : Type} [Field L] [NumberField L] [Algebra K L]

theorem pole_comparison (degree : Module.finrank K L = p-1)
    {ζ : L} (root : IsPrimitiveRoot ζ p) :
    ∃ C : ℝ, ∀ s : ℝ, 1 < s → Z L s ≤
      C * Z K s * ∏ χ ∈ (Finset.univ : Finset X).erase 1, ‖twist (normChar K χ) s‖ := by
  obtain ⟨B,bound⟩ := compare_primes degree root
  let A := exp (B + 2 * primes L 2)
  let D := (exp (primes K 2)) ^ (Fintype.card X)
  refine ⟨A*D,fun s hs => ?_⟩
  have step : Z L s ≤ A * ∏ χ : X, exp (primePart (normChar K χ) s) := by
    rw [← Real.exp_sum,show A = exp (B + 2 * primes L 2) from rfl,← Real.exp_add]
    exact (zeta_upper L hs).trans (Real.exp_le_exp.mpr (by linarith [bound s hs]))
  have factors : ∏ χ : X, exp (primePart (normChar K χ) s) ≤
      D * ∏ χ : X, ‖twist (normChar K χ) s‖ := by
    have h := Finset.prod_le_prod₀ (s := (Finset.univ : Finset X))
      (fun χ _ => (exp_pos (primePart (normChar K χ) s)).le)
      (fun χ _ => twist_lower (normChar_bound K χ) hs)
    simpa only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,D] using h
  have eq : ‖twist (normChar K (1 : X)) s‖ = Z K s := by
    rw [show normChar K (1 : X) = 1 from by simp [normChar],twist_trivial,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Z_pos K hs)]
  rw [← Finset.mul_prod_erase _ (fun χ : X => ‖twist (normChar K χ) s‖) (Finset.mem_univ 1),eq] at factors
  exact step.trans ((mul_le_mul_of_nonneg_left factors (exp_pos _).le).trans_eq (by ring))

/-- It suffices to prove that all the nontrivial norm twists have finite
limits. The pole in the extension rules out even one zero limit. -/
theorem nonvanishing (degree : Module.finrank K L = p-1)
    {ζ : L} (root : IsPrimitiveRoot ζ p)
    (limits : ∀ χ : X, χ ≠ 1 → ∃ z : ℂ, Tendsto (twist (normChar K χ)) (𝓝[>] 1) (𝓝 z)) :
    Regular K p := by
  have ex (χ : X) : ∃ z : ℂ, χ ≠ 1 → Tendsto (twist (normChar K χ)) (𝓝[>] 1) (𝓝 z) := by
    by_cases e : χ = 1
    · exact ⟨0,fun ne => (ne e).elim⟩
    obtain ⟨z,h⟩ := limits χ e
    exact ⟨z,fun _ => h⟩
  choose z hz using ex
  obtain ⟨C,hC⟩ := pole_comparison degree root
  let S := (Finset.univ : Finset X).erase 1
  have prod := tendsto_finsetProd (a := fun χ => ‖z χ‖) S
    (fun χ h => (hz χ (Finset.mem_erase.mp h).1).norm)
  have bound : dedekindZeta_residue L ≤
      C * dedekindZeta_residue K * ∏ χ ∈ S, ‖z χ‖ := by
    apply le_of_tendsto_of_tendsto (Z_pole L) (((Z_pole K).const_mul C).mul prod)
    filter_upwards [self_mem_nhdsWithin] with s hs
    have h := mul_le_mul_of_nonneg_left (hC s hs) (sub_nonneg.mpr (le_of_lt hs))
    change (s-1)*Z L s ≤ C*((s-1)*Z K s)*(∏ χ ∈ S, ‖twist (normChar K χ) s‖)
    exact h.trans_eq (by unfold S; ring)
  intro χ ne
  refine ⟨z χ,?_,hz χ ne⟩
  intro zero
  have m : χ ∈ S := Finset.mem_erase.mpr ⟨ne,Finset.mem_univ χ⟩
  rw [Finset.prod_eq_zero m (by rw [zero,norm_zero]),mul_zero] at bound
  exact (dedekindZeta_residue_pos L).not_ge bound

end
end ACSP.PrimeSeries
