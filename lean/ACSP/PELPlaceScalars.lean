import ACSP.PELDefinitePlace

/-! # Commuting with the field forces a complex-linear operator at every place -/
namespace ACSP.Picard.Sim.PEL
open Matrix NegativeLines
open scoped ComplexConjugate Matrix
noncomputable section
local notation "ι" => Complex.I
variable {J : Type} [Fintype J]
local notation "W" => J → V
variable {K : Type} [Field K] (φ : J → K →+* ℂ)
    (c : J → Fin 3 → ℝ) (u : J → ℂ)

def scalePlaces (z : J → ℂ) (x : W) : W := fun j => z j • x j

structure PolarizesAll (L : (W) → (W)) : Prop where
  linear : IsLinearMap ℝ L
  commutes : ∀ (z : K) x, L (scalePlaces (fun j => φ j z) x) =
    scalePlaces (fun j => φ j z) (L x)
  square : ∀ x, L (L x) = -x
  preserves : ∀ x y, realPair c u (L x) (L y) = realPair c u x y
  positive : ∀ x, x ≠ 0 → 0 < realPair c u x (L x)

def ScalarSpanning : Prop :=
  ∀ z : J → ℂ, ∀ p : (J → ℂ) → Prop,
    (∀ (r : ℝ) (b : K), p (fun j => (r:ℂ) * φ j b)) →
    (∀ v w, p v → p w → p (v + w)) → p z

variable {φ c u} {L : (J → V) → (J → V)}

theorem PolarizesAll.scalar (h : PolarizesAll φ c u L) (span : ScalarSpanning φ)
    (z : J → ℂ) (x : W) : L (scalePlaces z x) = scalePlaces z (L x) := by
  apply span z (fun v => L (scalePlaces v x) = scalePlaces v (L x))
  · intro r b
    have e (v : W) : scalePlaces (fun j => (r:ℂ) * φ j b) v =
        r • scalePlaces (fun j => φ j b) v := by
      funext j i
      simp only [scalePlaces,Pi.smul_apply,smul_eq_mul,Complex.real_smul,mul_assoc]
    rw [e,e,h.linear.map_smul,h.commutes]
  intro v w hv hw
  have e (y : W) : scalePlaces (v+w) y = scalePlaces v y + scalePlaces w y :=
    funext fun j => add_smul (v j) (w j) (y j)
  rw [e,e,h.linear.map_add,hv,hw]

variable [DecidableEq J]

def component (L : (W) → (W)) (j : J) (x : V) : V :=
  L (Pi.single j x) j

theorem PolarizesAll.component_apply (h : PolarizesAll φ c u L) (span : ScalarSpanning φ)
    (j : J) (x : W) : component L j (x j) = L x j := by
  have e (y : W) : scalePlaces (Pi.single j 1) y = Pi.single j (y j) := by
    funext i
    by_cases h : i = j <;> simp [scalePlaces,h]
  have eq := h.scalar span (Pi.single j 1) x
  rw [e,e] at eq
  rw [component,eq,Pi.single_eq_same]

theorem PolarizesAll.component_linear (h : PolarizesAll φ c u L) (span : ScalarSpanning φ)
    (j : J) : IsLinearMap ℂ (component L j) := by
  constructor
  · intro x y
    simp only [component,Pi.single_add,h.linear.map_add,Pi.add_apply]
  intro r x
  have e : Pi.single j (r • x) = scalePlaces (fun _ => r) (Pi.single j x) := by
    funext i
    by_cases h : i = j <;> simp [scalePlaces,h]
  rw [component,e,h.scalar span]
  rfl

end
end ACSP.Picard.Sim.PEL
