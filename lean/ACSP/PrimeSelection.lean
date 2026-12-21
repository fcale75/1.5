import ACSP.PrimeCharacterLimit

/-! # Selecting primes by the residue of their norm -/
namespace ACSP.PrimeSeries
open NumberField IsDedekindDomain Filter Topology Ideal Asymptotics
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [NumberField K]
local notation "Pl" => HeightOneSpectrum (𝓞 K)
local notation "Idl" => Ideal (𝓞 K)

variable {p : ℕ} [hp : Fact p.Prime]
local notation "X" => DirichletCharacter ℂ p

def select (c : (ZMod p)ˣ) (v : Pl) : ℂ :=
  ∑ χ : X, χ (c⁻¹).val * normChar K χ v.asIdeal

def selected (K : Type) [Field K] [NumberField K] (c : (ZMod p)ˣ) (a s : ℝ) :=
  ∑' v : HeightOneSpectrum (𝓞 K), select c v * (delta s (shift a s) v : ℂ)

theorem select_zero (c : (ZMod p)ˣ) (v : Pl)
    (unit : IsUnit (v.asIdeal.absNorm : ZMod p)) (ne : c.val ≠ (v.asIdeal.absNorm : ZMod p)) :
    select c v = 0 := by
  have eq (χ : X) : normChar K χ v.asIdeal = χ (v.asIdeal.absNorm : ZMod p) := by
    by_cases e : χ = 1
    · rw [normChar,ite_eq_left e]
      subst χ
      exact (MulChar.one_apply unit).symm
    rw [normChar,ite_eq_right e]
    rfl
  unfold select
  simp_rw [eq]
  rw [Units.val_inv_eq_inv_val,DirichletCharacter.sum_char_inv_mul_char_eq ℂ c.isUnit,
    ite_eq_right ne]

theorem select_bound (c : (ZMod p)ˣ) (v : Pl) : ‖select c v‖ ≤ Fintype.card X := by
  refine (norm_sum_le _ _).trans ?_
  have h : ∑ _ : X, (1:ℝ) = Fintype.card X := by simp
  rw [← h]
  exact Finset.sum_le_sum fun χ _ => by
    rw [norm_mul,DirichletCharacter.unit_norm_eq_one,one_mul]
    exact normChar_bound _ _ _

variable {s a : ℝ}

theorem selected_eq (K : Type) [Field K] [NumberField K] (c : (ZMod p)ˣ)
    (ha : 1 < a) (hs : 1 < s) :
    selected K c a s = ∑ χ : X, χ (c⁻¹).val * primeSum (normChar K χ) s (shift a s) := by
  let f := fun (χ : X) (v : HeightOneSpectrum (𝓞 K)) =>
    χ (c⁻¹).val * (normChar K χ v.asIdeal * ↑(delta s (shift a s) v))
  have su (χ : X) : Summable (f χ) :=
    (prime_summable (normChar_bound K χ) hs (shift_gt ha hs).le).mul_left _
  have e := Summable.tsum_finsetSum (f := f) (s := Finset.univ) (fun χ _ => su χ)
  simp only [f,tsum_mul_left] at e
  rw [selected]
  unfold primeSum
  refine Eq.trans (tsum_congr (fun v => ?_)) e
  simp only [select,Finset.sum_mul,mul_assoc]

theorem Regular.bound (h : Regular K p) (ha : 1 < a) (c : (ZMod p)ˣ) :
    ∀ᶠ s in 𝓝[>] (1:ℝ), ‖average K c a s - selected K c a s‖ ≤
      Fintype.card X * ((Z K s / Z K (shift a s) - 1)^2 + residual K s (shift a s)) := by
  have nz : ∀ᶠ s in 𝓝[>] (1:ℝ), ∀ χ : X, twist (normChar K χ) s ≠ 0 :=
    eventually_all.mpr (fun χ => h.nonzero χ)
  filter_upwards [self_mem_nhdsWithin,nz,(shift_limit ha).eventually nz] with s hs u v
  rw [average,selected_eq K c ha hs,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => (Z K s / Z K (shift a s) - 1)^2 +
    residual K s (shift a s)) (fun χ _ => ?_)).trans (by simp [mul_add])
  rw [← mul_sub,norm_mul,DirichletCharacter.unit_norm_eq_one,one_mul]
  exact estimate (normChar_bound _ _) hs (shift_gt ha hs).le (u χ) (v χ)

end
end ACSP.PrimeSeries
