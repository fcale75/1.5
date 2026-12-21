import ACSP.PrimeSumLimit
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.DirichletCharacter.Bounds

/-! # Isolating the pole with Dirichlet characters -/
namespace ACSP.PrimeSeries
open NumberField IsDedekindDomain Filter Topology Ideal Asymptotics
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [NumberField K]
local notation "Pl" => HeightOneSpectrum (𝓞 K)
local notation "Idl" => Ideal (𝓞 K)

variable {p : ℕ} [hp : Fact p.Prime]
local notation "X" => DirichletCharacter ℂ p

/-- At the principal character use the full zeta function. This changes
the prime sum only at the primes above p. -/
def normChar (K : Type) [Field K] [NumberField K] (χ : X) : Ideal (𝓞 K) →* ℂ :=
  if χ = 1 then 1 else
  { toFun := fun I => χ (I.absNorm : ZMod p)
    map_one' := by simp
    map_mul' := fun x y => by simp }

theorem normChar_bound (K : Type) [Field K] [NumberField K] (χ : X) (I : Ideal (𝓞 K)) :
    ‖normChar K χ I‖ ≤ 1 := by
  unfold normChar
  split
  · simp
  exact χ.norm_le_one _

def Regular (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ χ : DirichletCharacter ℂ p, χ ≠ 1 →
    ∃ z : ℂ, z ≠ 0 ∧ Tendsto (twist (normChar K χ)) (𝓝[>] 1) (𝓝 z)

variable {a : ℝ}

theorem Regular.nonzero (h : Regular K p) (χ : X) :
    ∀ᶠ s in 𝓝[>] (1:ℝ), twist (normChar K χ) s ≠ 0 := by
  by_cases t : χ = 1
  · filter_upwards [self_mem_nhdsWithin] with s hs
    rw [normChar,ite_eq_left t,twist_trivial]
    exact_mod_cast (Z_pos K hs).ne'
  obtain ⟨z,nz,lim⟩ := h χ t
  exact lim.eventually (eventually_ne_nhds nz)

def changeRatio (K : Type) [Field K] [NumberField K] (a s : ℝ) (χ : X) :=
  twist (normChar K χ) s / twist (normChar K χ) (shift a s) - 1

theorem Regular.limit (h : Regular K p) (ha : 1 < a) (χ : X) :
    Tendsto (fun s => changeRatio K a s χ) (𝓝[>] 1)
      (𝓝 (if χ = 1 then (a:ℂ)-1 else 0)) := by
  by_cases t : χ = 1
  · simpa only [changeRatio,normChar,ite_eq_left t,twist_trivial,Complex.ofReal_div] using!
      (ratio_pole K ha).ofReal.sub_const 1
  obtain ⟨z,nz,lim⟩ := h χ t
  simpa only [changeRatio,ite_eq_right t,Function.comp_def,div_self nz,sub_self] using!
    (lim.div (lim.comp (shift_limit ha)) nz).sub_const 1

def average (K : Type) [Field K] [NumberField K] (c : (ZMod p)ˣ) (a s : ℝ) :=
  ∑ χ : X, χ (c⁻¹).val * changeRatio K a s χ

theorem Regular.average_limit (h : Regular K p) (ha : 1 < a) (c : (ZMod p)ˣ) :
    Tendsto (average K c a) (𝓝[>] 1) (𝓝 ((a:ℂ)-1)) := by
  have t := tendsto_finsetSum (Finset.univ : Finset X) fun χ _ =>
    (h.limit ha χ).const_mul (χ (c⁻¹).val)
  simpa only [average,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    MulChar.one_apply_coe,one_mul] using! t

end
end ACSP.PrimeSeries
