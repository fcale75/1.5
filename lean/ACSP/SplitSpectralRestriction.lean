import ACSP.TorusProjectionValue
import ACSP.ParabolicCenterAction

/-! # The restriction of spectral functions to the diagonal torus

Use the identification of the split torus spectral centre in
Fargues–Scholze IX.6.4–5 and the induction diagram IX.7.3. On the torus
only the restriction of elements of the ambient ring is used. The
inverse limit acts on every smooth representation by TorusAlgebra.pull.
No choice of an action on the torus or of a torus evaluation is needed. -/
namespace ACSP.Picard.Sim
open Matrix LocalInertia ClassSet Weil CosetInduction
open scoped Matrix
noncomputable section

structure SplitRestriction (t : ℕ) [Fact t.Prime] (I k : Type) [Fintype I] [Field k] where
  Z : Type
  [ringZ : CommRing Z]
  center : SmoothCenter (GroupAt ℚ_[t] I) k Z
  eval : (weil t →* GroupAt k I) → Z →+* k
  invariant : ∀ φ ψ, isConjugate φ ψ → eval φ = eval ψ
  restrict : Z →+* TorusAlgebra.limitRing (Torus ℚ_[t] I) k
  /-- Evaluation of the twisted Levi pullback at a character. -/
  levi : ∀ q : kˣ, q.val = (t:k) → ∀ (χ : Torus ℚ_[t] I →* kˣ)
    (lc : IsLocallyConstant χ) (z : Z),
    TorusAlgebra.value χ lc (restrict z) =
      eval (diag.comp (geometricTwist t I q * torusParameter χ⁻¹)) z
  /-- The induction diagram at the identity of the group. -/
  induction : ∀ (χ : Torus ℚ_[t] I →* kˣ) (lc : IsLocallyConstant χ) (z : Z)
    (v : Principal.space (upper ℚ_[t] I) diag χ),
    (center.act (Principal.series (upper ℚ_[t] I) diag χ)
      (Principal.smooth _ _ _) z v).val 1 =
      TorusAlgebra.action (characterLine χ) (characterLine_smooth χ lc) (restrict z) (v.val 1)

attribute [local instance] SplitRestriction.ringZ
variable {I k : Type} [Fintype I] [Field k] {t : ℕ} [Fact t.Prime]
    (P : SplitRestriction t I k)

/-- Use Z itself on both sides of the diagram, with its torus action
given by restriction. Thus values on all parameters of the torus are
defined by pullback, even though only smooth characters are tested. -/
def SplitRestriction.parabolic (nt : (t:k) ≠ 0) : ParabolicCenter t I k where
  Z := P.Z
  ZT := P.Z
  center := P.center
  torus := TorusAlgebra.pull P.restrict
  restrict := RingHom.id _
  eval := P.eval
  evalT r := P.eval (diag.comp (geometricTwist t I (Units.mk0 (t:k) nt) * r))
  invariant := P.invariant
  levi := by
    intro q hq r _
    have e : Units.mk0 (t:k) nt = q := Units.ext hq.symm
    rw [e]
    rfl
  reciprocity := by
    intro χ lc
    refine ⟨TorusAlgebra.kernel χ lc,le_rfl,fun z => ?_⟩
    exact (TorusAlgebra.pull_value χ P.restrict lc (J := TorusAlgebra.kernel χ lc)
      le_rfl z).trans (P.levi (Units.mk0 (t:k) nt) rfl χ lc z)
  induction := P.induction

end
end ACSP.Picard.Sim
