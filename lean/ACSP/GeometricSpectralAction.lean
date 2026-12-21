import ACSP.SplitSpectralRestriction

/-! # Restriction only at smooth geometric torus characters

We need no evaluation away from conjugates of diagonal parameters.
The same evaluation will define localization of the geometric tower. -/
namespace ACSP.Picard.Sim
open Matrix LocalInertia ClassSet Weil CosetInduction
open scoped Matrix
noncomputable section

structure GeometricSpectralAction (t : ℕ) [Fact t.Prime] (I k : Type) [Fintype I] [Field k] where
  Z : Type
  [ringZ : CommRing Z]
  center : SmoothCenter (GroupAt ℚ_[t] I) k Z
  value : ∀ χ : Torus ℚ_[t] I →* kˣ, IsLocallyConstant χ → Z →+* k
  invariant : ∀ (χ η : Torus ℚ_[t] I →* kˣ) (h : IsLocallyConstant χ) (j : IsLocallyConstant η),
    isConjugate (toralImage χ⁻¹) (toralImage η⁻¹) → value χ h = value η j
  restrict : Z →+* TorusAlgebra.limitRing (Torus ℚ_[t] I) k
  levi : ∀ q : kˣ, q.val = (t:k) → ∀ (χ : Torus ℚ_[t] I →* kˣ)
    (lc : IsLocallyConstant χ) (z : Z), TorusAlgebra.value χ lc (restrict z) =
      value (normalized 1 (inverseHalf q) χ) (normalized_smooth _ _ lc) z
  induction : ∀ (χ : Torus ℚ_[t] I →* kˣ) (lc : IsLocallyConstant χ) (z : Z)
    (v : Principal.space (upper ℚ_[t] I) diag χ),
    (center.act (Principal.series (upper ℚ_[t] I) diag χ)
      (Principal.smooth _ _ _) z v).val 1 =
      TorusAlgebra.action (characterLine χ) (characterLine_smooth χ lc) (restrict z) (v.val 1)

attribute [local instance] GeometricSpectralAction.ringZ
open scoped Classical
variable {I k : Type} [Fintype I] [Field k] {t : ℕ} [Fact t.Prime]
    (P : GeometricSpectralAction t I k)
local notation "W" => weil t
local notation "T" => Torus ℚ_[t] I

namespace GeometricSpectralAction

def represents (φ : (W) →* GroupAt k I) (χ : (T) →* kˣ) : Prop :=
  IsLocallyConstant χ ∧ isConjugate φ (toralImage χ⁻¹)

omit [Fintype I] in
theorem transport {φ ψ : (W) →* GroupAt k I} (h : isConjugate φ ψ)
    {χ : (T) →* kˣ} (e : represents ψ χ) : represents φ χ := by
  obtain ⟨g,r⟩ := h
  obtain ⟨lc,u,s⟩ := e
  refine ⟨lc,g*u,fun w => ?_⟩
  rw [r,s]
  group

omit [Fintype I] in
theorem reverse {φ ψ : (W) →* GroupAt k I} (h : isConjugate φ ψ) : isConjugate ψ φ := by
  obtain ⟨g,r⟩ := h
  refine ⟨g⁻¹,fun w => ?_⟩
  rw [r]
  group

/-- A value on unused parameters is needed only for the type of SplitRestriction. -/
def extend (φ : (W) →* GroupAt k I) : P.Z →+* k :=
  if h : ∃ χ, represents φ χ then P.value h.choose h.choose_spec.1
  else P.value 1 (IsLocallyConstant.const 1)

theorem extend_eq {φ : (W) →* GroupAt k I} {χ : (T) →* kˣ} (e : represents φ χ) :
    P.extend φ = P.value χ e.1 := by
  have h : ∃ η, represents φ η := ⟨χ,e⟩
  rw [extend,dite_eq_left h]
  exact P.invariant _ _ _ _ (transport (reverse h.choose_spec.2) e).2

theorem on_torus (χ : (T) →* kˣ) (lc : IsLocallyConstant χ) :
    P.extend (toralImage χ⁻¹) = P.value χ lc :=
  P.extend_eq (χ := χ) ⟨lc,1,fun w => by simp⟩

def split : SplitRestriction t I k where
  Z := P.Z
  center := P.center
  eval := P.extend
  restrict := P.restrict
  induction := P.induction
  invariant := by
    intro φ ψ h
    by_cases e : ∃ χ, represents ψ χ
    · exact (P.extend_eq (transport h e.choose_spec)).trans (P.extend_eq e.choose_spec).symm
    have f : ¬∃ χ, represents φ χ := fun ⟨χ,l⟩ => e ⟨χ,transport (reverse h) l⟩
    rw [extend,extend,dite_eq_right e,dite_eq_right f]
  levi := by
    intro q hq χ lc z
    rw [twist_unnormalized,P.levi q hq χ lc]
    exact (DFunLike.congr_fun (P.on_torus _ (normalized_smooth 1 (inverseHalf q) lc)) z).symm

end GeometricSpectralAction
end
end ACSP.Picard.Sim
