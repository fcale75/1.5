import ACSP.GeometricSpectralAction

/-! # Three inputs from Fargues–Scholze on the split product

The ring map on the Levi, the action on torus character lines, and
compatibility with unnormalized induction are separate statements.
Evaluation on the ambient ring is needed only at smooth diagonal
parameters. No assertion about the normalized principal series is used. -/
namespace ACSP.Picard.Sim
open Matrix LocalInertia ClassSet Weil CosetInduction
open scoped Matrix
noncomputable section

structure SplitSpectralDiagram (t : ℕ) [Fact t.Prime] (I k : Type) [Field k] where
  Z : Type
  ZT : Type
  [ringZ : CommRing Z]
  [ringT : CommRing ZT]
  center : SmoothCenter (GroupAt ℚ_[t] I) k Z
  torus : SmoothCenter (Torus ℚ_[t] I) k ZT
  restrict : Z →+* ZT
  eval : ∀ r : weil t →* Torus k I, IsLocallyConstant r → Z →+* k
  evalT : ∀ r : weil t →* Torus k I, IsLocallyConstant r → ZT →+* k
  invariant : ∀ r s h j, isConjugate (diag.comp r) (diag.comp s) → eval r h = eval s j

attribute [local instance] SplitSpectralDiagram.ringZ SplitSpectralDiagram.ringT

namespace SplitSpectralDiagram
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime]
    (P : SplitSpectralDiagram t I k)
local notation "W" => weil t
local notation "T" => Torus ℚ_[t] I

/-- The value at a torus character with uniformizers corresponding to
geometric Frobenius, IX.6.4–5. -/
def torusAction : Prop :=
  ∀ (χ : (T) →* kˣ) (lc : IsLocallyConstant χ) (r : (W) →* Torus k I)
    (sm : IsLocallyConstant r),
    (∀ w, r w = (χ (multiplierUnit (artin t w)⁻¹),
      fun i j => χ (diagonalUnit i j (artin t w)⁻¹))) →
    ∀ z : P.ZT, P.torus.act (characterLine χ) (characterLine_smooth χ lc) z 1 =
      P.evalT r sm z

/-- The map just before IX.7.2. The three positive coroots in each
factor contribute their product at the chosen square root. -/
def pullback : Prop :=
  ∃ u : kˣ, u.val^2 = (t:k) ∧
    ∀ (r s : (W) →* Torus k I) (lc : IsLocallyConstant r) (sm : IsLocallyConstant s),
    (∀ w, s w = ((1,fun _ j =>
        ((![u,u⁻¹,1] : Fin 3 → kˣ) * ![u,1,u⁻¹] * ![1,u,u⁻¹]) j ^
          (-w.val.2.toAdd)) : Torus k I) * r w) →
    (P.evalT r lc).comp P.restrict = P.eval s sm

/-- The action square of IX.7.3 on induced functions. -/
def induction : Prop :=
  ∀ (χ : (T) →* kˣ) (lc : IsLocallyConstant χ) (z : P.Z)
    (v : Principal.space (upper ℚ_[t] I) diag χ) (g : GroupAt ℚ_[t] I),
    (P.center.act (Principal.series (upper ℚ_[t] I) diag χ)
      (Principal.smooth _ _ _) z v).val g =
      P.torus.act (characterLine χ) (characterLine_smooth χ lc) (P.restrict z) (v.val g)

end SplitSpectralDiagram
end
end ACSP.Picard.Sim
