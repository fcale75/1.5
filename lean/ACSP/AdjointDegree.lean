import ACSP.TameEuler

/-! # The formal degree relative to Steinberg when the adjoint is tame -/
namespace ACSP.LocalInertia
open OddDivision IsUltrametricDist
open scoped commutatorElement
noncomputable section
variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
attribute [local instance] LocalInertia.closureNorm LocalInertia.ultra
local notation "Ω" => AlgebraicClosure K
local notation "G" => Gal(AlgebraicClosure K/K)
open Matrix
attribute [local instance] inertia_normal

theorem linear_degree {q : ℕ} (gt : 1 < q) {a : ℂ} (ha : a = -1 ∨ a = (q:ℂ)⁻¹) :
    let d := ((q:ℝ)+1) / (q:ℝ)^2 * q * ‖1 - a‖ / ‖1 - (q:ℂ)⁻¹*a‖
    d = 2 ∨ d = 1 := by
  have h : 1 < (q:ℝ) := by exact_mod_cast gt
  have pos : (0:ℝ) < q := by linarith
  have p : (0:ℝ) < q + 1 := by linarith
  have m : (0:ℝ) < q - 1 := by linarith
  dsimp only
  rcases ha with rfl | rfl
  · left
    rw [show (1:ℂ) - -1 = ((2:ℝ):ℂ) by push_cast; ring,
      show (1:ℂ) - (q:ℂ)⁻¹ * -1 = ((((q:ℝ)+1)/q : ℝ):ℂ) by
        push_cast
        have nz : (q:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
        field_simp
        ring,
      Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0:ℝ) < 2),abs_of_pos (div_pos p pos)]
    field_simp
  right
  have nz : (q:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  rw [show (1:ℂ) - (q:ℂ)⁻¹ = ((((q:ℝ)-1)/q : ℝ):ℂ) by
        push_cast
        field_simp,
      show (1:ℂ) - (q:ℂ)⁻¹ * (q:ℂ)⁻¹ = ((((q:ℝ)-1)*(q+1)/q^2 : ℝ):ℂ) by
        push_cast
        field_simp
        ring,
      Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos (div_pos m pos),abs_of_pos (div_pos (mul_pos m p) (sq_pos_of_pos pos))]
  field_simp

/-- The numerical comparison with the local representation, only required
when wild inertia acts trivially by conjugation. -/
def TameDegree (τ : G →* GL (Fin 2) ℂ) (f : G) (q d : ℕ) : Prop :=
  (∀ g ∈ wild K, ∀ X : Matrix (Fin 2) (Fin 2) ℂ, (τ g).val * X = X * (τ g).val) →
  (d:ℝ) = ((q:ℝ)+1) / (q:ℝ)^2 *
    Real.sqrt ((q:ℝ) ^ (3 - Module.finrank ℂ (ACSP.Adjoint.fixed (inertia K) τ))) *
    ‖ACSP.Adjoint.euler (inertia K) τ f 1‖ / ‖ACSP.Adjoint.euler (inertia K) τ f (q:ℂ)⁻¹‖

theorem TameDegree.bound {τ : G →* GL (Fin 2) ℂ} {f : G} {q d : ℕ}
    (deg : TameDegree τ f q d) (gt : 1 < q) (pos : 0 < d)
    (frob : ∀ x : Ω, ‖x‖ ≤ 1 → ‖f x - x ^ q‖ < 1)
    (sc : OddScalars τ) : d ≤ 2 := by
  have h := deg (by
    intro g hg X
    obtain ⟨c,eq,-⟩ := sc g hg
    rw [eq,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one])
  have nz : ACSP.Adjoint.euler (inertia K) τ f 1 ≠ 0 := by
    intro e
    rw [e,norm_zero,mul_zero,zero_div] at h
    exact Nat.cast_ne_zero.mpr pos.ne' h
  obtain ⟨dim,a,ha,eu⟩ := tame_euler τ sc f frob nz
  rw [dim,show 3 - 1 = (2:ℕ) from rfl,Real.sqrt_sq (Nat.cast_nonneg _),eu,one_mul,eu] at h
  have b : (d:ℝ) ≤ 2 := by
    rw [h]
    rcases linear_degree gt ha with e | e
    · exact e.le
    · exact e.trans_le (by norm_num)
  exact_mod_cast b

end
end ACSP.LocalInertia
