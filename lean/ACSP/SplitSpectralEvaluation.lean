import ACSP.SplitSpectralDiagram

/-! # Evaluating the induction diagram with the geometric convention -/
namespace ACSP.Picard.Sim.SplitSpectralDiagram
open Matrix LocalInertia ClassSet Weil CosetInduction
open scoped Matrix
noncomputable section
attribute [local instance] SplitSpectralDiagram.ringZ SplitSpectralDiagram.ringT

variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime]
    (P : SplitSpectralDiagram t I k)
local notation "W" => weil t
local notation "T" => Torus ℚ_[t] I

def restriction : P.Z →+* TorusAlgebra.limitRing (T) k :=
  (TorusAlgebra.toLimit P.torus).comp P.restrict

theorem action_eq (χ : (T) →* kˣ) (lc : IsLocallyConstant χ) (z : P.Z) :
    TorusAlgebra.action (characterLine χ) (characterLine_smooth χ lc) (P.restriction z) =
      P.torus.act (characterLine χ) (characterLine_smooth χ lc) (P.restrict z) :=
  TorusAlgebra.recover _ _ _ _

variable [Fintype I]

theorem compare (a : P.torusAction) (b : P.pullback)
    (q : kˣ) (hq : q.val = (t:k)) (χ : (T) →* kˣ) (lc : IsLocallyConstant χ) (z : P.Z) :
    TorusAlgebra.value χ lc (P.restriction z) =
      P.eval (torusParameter (normalized 1 (inverseHalf q) χ)⁻¹)
        (torusParameter_smooth (normalized_smooth _ _ lc).inv) z := by
  obtain ⟨u,sq,h⟩ := b
  have e : u^2 = q := Units.ext (by rw [Units.val_pow_eq_pow_val,sq,hq])
  have relation := h (torusParameter χ⁻¹)
    (torusParameter (normalized 1 (inverseHalf q) χ)⁻¹)
    (torusParameter_smooth lc.inv)
    (torusParameter_smooth (normalized_smooth _ _ lc).inv) (by
      intro w
      rw [← twist_unnormalized,MonoidHom.mul_apply]
      apply congrArg (· * torusParameter χ⁻¹ w)
      refine Prod.ext rfl (funext fun i => funext fun j => ?_)
      rw [three_coroots q u e i]
      rfl)
  have tor := a χ lc _ (torusParameter_smooth (η := χ⁻¹) lc.inv)
    (geometric_parameter χ) (P.restrict z)
  have val : TorusAlgebra.action (characterLine χ) (characterLine_smooth χ lc)
      (P.restriction z) 1 = TorusAlgebra.value χ lc (P.restriction z) :=
    (TorusAlgebra.pull_character χ P.restriction lc z 1).trans (mul_one _)
  rw [P.action_eq χ lc z] at val
  exact val.symm.trans (tor.trans (DFunLike.congr_fun relation z))

def geometric (a : P.torusAction) (b : P.pullback) (c : P.induction) :
    GeometricSpectralAction t I k where
  Z := P.Z
  center := P.center
  value χ lc := P.eval (torusParameter χ⁻¹) (torusParameter_smooth lc.inv)
  invariant := fun _ _ _ _ h => P.invariant _ _ _ _ h
  restrict := P.restriction
  levi := P.compare a b
  induction := by
    intro χ lc z v
    rw [P.action_eq χ lc z]
    exact c χ lc z v 1

end
end ACSP.Picard.Sim.SplitSpectralDiagram
