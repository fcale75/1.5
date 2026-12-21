import ACSP.FrequencyExact

/-!
# Evaluation at zero and its translates

The Heisenberg commutation relation shifts the character of the
modulations. Consequently evaluation at zero after all translations
detects every vector in the central quotient. An operator commuting
with translations is determined by its values at zero.
-/
namespace ACSP.Frequency

variable {H k Y T : Type*} [Group H] [Field k] [AddCommGroup Y] [Module k Y]
    (μ : H →* Y ≃ₗ[k] Y) (χ₀ : H →* kˣ) (τ : T → Y ≃ₗ[k] Y)

/-- A translation moving the given frequency to the reference character. -/
def Shift (χ : H →* kˣ) (b : T) : Prop :=
  ∀ h y, τ b (μ h y) = ((χ h / χ₀ h : kˣ) : k) • μ h (τ b y)

theorem shifted {χ : H →* kˣ} {b : T} (shift : Shift μ χ₀ τ χ b) {y : Y}
    (freq : Occurs μ χ y) : Occurs μ χ₀ (τ b y) := by
  obtain ⟨f,nz,eq⟩ := (functional μ χ y).mp freq
  let l := f.comp (τ b).symm.toLinearMap
  have left (v : Y) : l (τ b v) = f v := by simp [l]
  refine (functional μ χ₀ _).mpr ⟨l,by rwa [left],?_⟩
  intro h z
  obtain ⟨v,rfl⟩ := (τ b).surjective z
  have e := congrArg l (shift h v)
  rw [left,eq,map_smul,smul_eq_mul,Units.val_div_eq_div_val] at e
  rw [left]
  apply mul_left_cancel₀ (div_ne_zero (χ h).ne_zero (χ₀ h).ne_zero)
  rw [← e,← mul_assoc,div_mul_cancel₀ _ (χ₀ h).ne_zero]

variable [IsAlgClosed k]

theorem translated_zero (comm : ∀ a b, Commute (μ a) (μ b)) (per : LocalPeriods μ)
    (shifts : ∀ χ y, Occurs μ χ y → ∃ b, Shift μ χ₀ τ χ b)
    (v : Y) (zero : ∀ b, (relations μ χ₀).mkQ (τ b v) = 0) : v = 0 := by
  by_contra nz
  obtain ⟨χ,occ⟩ := detect μ comm per v nz
  obtain ⟨b,hb⟩ := shifts χ v occ
  exact shifted μ χ₀ τ hb occ (zero b)

/-- Compare the two actions of one lifted upper shear using only
their equality at zero and the Heisenberg intertwining property. -/
theorem compare_operator (comm : ∀ a b, Commute (μ a) (μ b)) (per : LocalPeriods μ)
    (shifts : ∀ χ y, Occurs μ χ y → ∃ b, Shift μ χ₀ τ χ b)
    (a b : Y ≃ₗ[k] Y) (intertwine : ∀ u, Commute (a * b⁻¹) (τ u))
    (agree : ∀ v, (relations μ χ₀).mkQ (a v) = (relations μ χ₀).mkQ (b v)) :
    a = b := by
  let π := (relations μ χ₀).mkQ
  have ev (v : Y) : π ((a * b⁻¹) v) = π v := by
    obtain ⟨w,rfl⟩ := b.surjective v
    rw [← LinearEquiv.mul_apply,mul_assoc,inv_mul_cancel,mul_one]
    exact agree w
  apply mul_inv_eq_one.mp
  apply LinearEquiv.ext
  intro v
  apply sub_eq_zero.mp
  apply translated_zero μ χ₀ τ comm per shifts
  intro u
  change π (τ u ((a * b⁻¹) v - v)) = 0
  rw [map_sub,map_sub,← LinearEquiv.mul_apply,← (intertwine u).eq,
    LinearEquiv.mul_apply,ev,sub_self]

end ACSP.Frequency
