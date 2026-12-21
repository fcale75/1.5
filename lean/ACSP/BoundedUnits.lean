import ACSP.NormRatio

/-! # A finite set of units relating balanced generators -/
namespace ACSP.PrimeSeries
open NumberField IsDedekindDomain Filter Topology Ideal Asymptotics
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [NumberField K]
local notation "Pl" => HeightOneSpectrum (𝓞 K)
local notation "Idl" => Ideal (𝓞 K)

local notation "d" => Module.finrank ℚ K
open NumberField.mixedEmbedding

theorem norm_omit_factor (x : 𝓞 K) (φ : K →+* ℂ) :
    |fieldNorm x| ≤ ‖φ x‖ * height x ^ (d-1) := by
  let ψ := φ.toRatAlgHom
  let S := (Finset.univ : Finset (K →ₐ[ℚ] ℂ)).erase ψ
  have card : S.card = d-1 := by
    rw [show S = _ from rfl,Finset.card_erase_of_mem (Finset.mem_univ ψ),Finset.card_univ,
      AlgHom.card]
  rw [← Real.norm_eq_abs,← Complex.norm_real,norms_prod,norm_prod,
    ← Finset.mul_prod_erase _ (fun σ : K →ₐ[ℚ] ℂ => ‖σ x‖) (Finset.mem_univ ψ),
    ← card,← Finset.prod_const]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg (φ x))
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun σ _ => le_height σ.toRingHom x)

theorem all_embeddings {x : 𝓞 K} (hx : x ≠ 0) {D : ℝ} (hd : 0 ≤ D)
    (good : height x ^ d ≤ D * |fieldNorm x|) (φ : K →+* ℂ) :
    height x ≤ D * ‖φ x‖ := by
  have step := good.trans (mul_le_mul_of_nonneg_left (norm_omit_factor x φ) hd)
  have pos : 1 ≤ d := Module.finrank_pos
  apply le_of_mul_le_mul_right _ (pow_pos (height_pos hx) (d-1))
  rwa [← pow_succ',Nat.sub_add_cancel pos,mul_assoc]

theorem height_translate {x : 𝓞 K} {D : ℝ} (hd : 1 ≤ D) (u : (𝓞 K)ˣ)
    (good : height (x*u.val) ^ d ≤ D * |fieldNorm (x*u.val)|) :
    height (x*u.val) ≤ D * height x := by
  have nd : d ≠ 0 := Module.finrank_pos.ne_zero
  have h := height_nonneg x
  apply le_of_pow_le_pow_left₀ nd (mul_nonneg (zero_le_one.trans hd) h)
  rw [mul_pow]
  rw [fieldNorm_unit] at good
  exact good.trans (mul_le_mul (le_self_pow₀ hd nd) (norm_height x) (abs_nonneg _)
    (by positivity))

theorem unit_bound {x : 𝓞 K} (hx : x ≠ 0) {D : ℝ} (hd : 1 ≤ D) (u : (𝓞 K)ˣ)
    (good : height x ^ d ≤ D * |fieldNorm x|)
    (shift : height (x*u.val) ^ d ≤ D * |fieldNorm (x*u.val)|) :
    height u.val ≤ D^2 := by
  apply height_le.mpr
  intro φ
  have hp := height_pos hx
  have dd := zero_le_one.trans hd
  have step := all_embeddings hx dd good φ
  have le := le_height φ (x*u.val)
  simp only [map_mul,norm_mul] at le
  apply le_of_mul_le_mul_left _ hp
  calc
    _ ≤ D * ‖φ x‖ * ‖φ u.val‖ := mul_le_mul_of_nonneg_right step (norm_nonneg _)
    _ = D * (‖φ x‖ * ‖φ u.val‖) := mul_assoc _ _ _
    _ ≤ D * (D * height x) := mul_le_mul_of_nonneg_left (le.trans (height_translate hd u shift)) dd
    _ = _ := by ring

def smallUnits (K : Type) [Field K] [NumberField K] (D : ℝ) : Finset (𝓞 K)ˣ :=
  ((height_finite K (D^2)).preimage Units.val_injective.injOn).toFinset

theorem smallUnits_mem (u : (𝓞 K)ˣ) (D : ℝ) :
    u ∈ smallUnits K D ↔ height u.val ≤ D^2 :=
  Set.Finite.mem_toFinset _

end
end ACSP.PrimeSeries
