import ACSP.EmbeddingHeight

/-! # The change in the signed norm under translation -/
namespace ACSP.PrimeSeries
open NumberField IsDedekindDomain Filter Topology Ideal Asymptotics
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [NumberField K]
local notation "Pl" => HeightOneSpectrum (𝓞 K)
local notation "Idl" => Ideal (𝓞 K)


theorem prod_error {ι : Type} (S : Finset ι) {f g : ι → ℂ} {R B : ℝ}
    (pos : 0 ≤ R) (hf : ∀ i, ‖f i‖ ≤ R) (hg : ∀ i, ‖g i‖ ≤ R)
    (err : ∀ i, ‖f i-g i‖ ≤ B) :
    ‖(∏ i ∈ S, f i) - ∏ i ∈ S, g i‖ * R ≤ (S.card : ℝ) * B * R^S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    let F := ∏ i ∈ S, f i
    let G := ∏ i ∈ S, g i
    have small : ‖G‖ ≤ R^S.card := by
      unfold G
      rw [norm_prod,← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hg i)
    have step : ‖f a*F-g a*G‖ ≤ R*‖F-G‖ + B*R^S.card := by
      rw [show f a*F-g a*G = f a*(F-G)+(f a-g a)*G by ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,norm_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (hf a) (norm_nonneg _))
        (mul_le_mul (err a) small (norm_nonneg _) ((norm_nonneg _).trans (err a)))
    rw [Finset.prod_insert ha,Finset.prod_insert ha,Finset.card_insert_of_notMem ha,
      Nat.cast_add,Nat.cast_one,pow_succ]
    calc
      _ ≤ (R*‖F-G‖ + B*R^S.card)*R := mul_le_mul_of_nonneg_right step pos
      _ = R*(‖F-G‖*R) + B*R^S.card*R := by ring
      _ ≤ R*((S.card:ℝ)*B*R^S.card)+B*R^S.card*R :=
        add_le_add_left (mul_le_mul_of_nonneg_left ih pos) _
      _ = _ := by ring

local notation "d" => Module.finrank ℚ K

def fieldNorm (x : 𝓞 K) : ℝ := Algebra.norm ℤ x

theorem norms_prod (x : 𝓞 K) :
    (fieldNorm x : ℂ) = ∏ φ : K →ₐ[ℚ] ℂ, φ x := by
  rw [← Algebra.norm_eq_prod_embeddings,← Algebra.coe_norm_int]
  simp [fieldNorm]

theorem norm_height (x : 𝓞 K) : |fieldNorm x| ≤ height x ^ d := by
  rw [← Real.norm_eq_abs,← Complex.norm_real,norms_prod,norm_prod,
    ← AlgHom.card ℚ K ℂ,← Finset.card_univ,← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun φ _ => le_height φ.toRingHom x)

/-- Both endpoints lie in a ball of radius R. The estimate is useful
with R twice the height of either endpoint. -/
theorem norm_difference (x y : 𝓞 K) {R : ℝ} (hx : height x ≤ R) (hy : height y ≤ R) :
    |fieldNorm x - fieldNorm y| * R ≤ (d:ℝ) * height (x-y) * R^d := by
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,norms_prod,norms_prod,
    ← AlgHom.card ℚ K ℂ,← Finset.card_univ]
  refine prod_error Finset.univ (f := fun φ : K →ₐ[ℚ] ℂ => φ x)
    (g := fun φ : K →ₐ[ℚ] ℂ => φ y) ((height_nonneg x).trans hx)
    (fun φ => (le_height φ.toRingHom x).trans hx)
    (fun φ => (le_height φ.toRingHom y).trans hy) ?_
  intro φ
  have h := le_height φ.toRingHom (x-y)
  simpa using h

end
end ACSP.PrimeSeries
