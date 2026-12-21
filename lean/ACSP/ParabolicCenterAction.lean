import ACSP.GeometricInductionTwist
import ACSP.TorusCenterValue

/-! # Two external comparisons for the split Picard group

The torus assertion is the evaluation of the group algebra in
Fargues–Scholze IX.6.5. The induction assertion is IX.7.3 on a character,
evaluated at the identity in the unnormalized induced representation.
The map of centres is the pullback along the twisted dual Levi inclusion.
No comparison on an irreducible constituent is assumed. -/
namespace ACSP.Picard.Sim
open Matrix LocalInertia ClassSet Weil
open scoped Matrix
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime]
local notation "T" => Torus ℚ_[t] I
local notation "G" => GroupAt ℚ_[t] I
local notation "W" => weil t

open CosetInduction

structure ParabolicCenter (t : ℕ) [Fact t.Prime] (I k : Type) [Fintype I] [Field k] where
  Z : Type
  ZT : Type
  [ringZ : CommRing Z]
  [ringT : CommRing ZT]
  center : SmoothCenter (GroupAt ℚ_[t] I) k Z
  torus : SmoothCenter (Torus ℚ_[t] I) k ZT
  restrict : Z →+* ZT
  eval : (weil t →* GroupAt k I) → Z →+* k
  evalT : (weil t →* Torus k I) → ZT →+* k
  invariant : ∀ φ ψ, isConjugate φ ψ → eval φ = eval ψ
  levi : ∀ q : kˣ, q.val = (t:k) → ∀ r : weil t →* Torus k I, IsLocallyConstant r →
    (evalT r).comp restrict = eval (diag.comp (geometricTwist t I q * r))
  reciprocity : ∀ χ : Torus ℚ_[t] I →* kˣ, IsLocallyConstant χ →
    ∃ J : OpenSubgroup (Torus ℚ_[t] I), J.toSubgroup ≤ χ.ker ∧
      ∀ u, torusValue torus χ J u = evalT (torusParameter χ⁻¹) u
  induction : ∀ (χ : Torus ℚ_[t] I →* kˣ) (lc : IsLocallyConstant χ) (z : Z)
    (v : Principal.space (upper ℚ_[t] I) diag χ),
    (center.act (Principal.series (upper ℚ_[t] I) diag χ)
      (Principal.smooth _ _ _) z v).val 1 =
      torus.act (characterLine χ) (characterLine_smooth χ lc) (restrict z) (v.val 1)

attribute [local instance] ParabolicCenter.ringZ ParabolicCenter.ringT
variable [Fintype I] (P : ParabolicCenter t I k)
    (χ : Torus ℚ_[t] I →* kˣ) (lc : IsLocallyConstant χ)
local notation "π" => Principal.series (upper ℚ_[t] I) diag χ
local notation "sm" => Principal.smooth (upper ℚ_[t] I) diag χ

theorem ParabolicCenter.torus_scalar (u : P.ZT) (x : k) :
    P.torus.act (characterLine χ) (characterLine_smooth χ lc) u x =
      P.evalT (torusParameter χ⁻¹) u * x := by
  obtain ⟨J,sub,e⟩ := P.reciprocity χ lc
  have h := (torusValue_eq P.torus χ lc J sub u).trans (e u)
  have a := map_smul (P.torus.act (characterLine χ) (characterLine_smooth χ lc) u) x (1:k)
  rw [h,smul_eq_mul,mul_one,smul_eq_mul,mul_comm x] at a
  exact a

include lc in
theorem ParabolicCenter.induced_scalar (q : kˣ) (hq : q.val = (t:k)) (z : P.Z)
    (v : Principal.space (upper ℚ_[t] I) diag χ) :
    P.center.act (π) (sm) z v =
      P.eval (toralImage (normalized 1 (inverseHalf q) χ)⁻¹) z • v := by
  have eq := P.levi q hq _ (torusParameter_smooth (η := χ⁻¹) lc.inv)
  rw [twist_unnormalized] at eq
  apply Subtype.ext
  funext g
  have h := P.induction χ lc z ((π) g v)
  rw [← P.center.commutes,P.torus_scalar χ lc] at h
  change (P.center.act (π) (sm) z v).val (1*g) =
    ((P.evalT (torusParameter χ⁻¹)).comp P.restrict) z * v.val (1*g) at h
  rw [one_mul,eq] at h
  exact h

end
end ACSP.Picard.Sim
