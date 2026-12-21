import ACSP.PrincipalRatios

/-! # Testing the trace only for generic normalized induction

The exceptional ratios constrain values on a uniformizer only. Wild
inertia sees no change when undoing the half modulus. -/
namespace ACSP.Picard.Sim
open LocalInertia ClassSet Weil Generation
open scoped Matrix
noncomputable section

structure RegularTraceOperators (t : ℕ) [Fact t.Prime] (I k : Type) [Fintype I] [Field k] where
  Z : Type
  [ringZ : CommRing Z]
  center : SmoothCenter (GroupAt ℚ_[t] I) k Z
  eval : (weil t →* GroupAt k I) → Z →+* k
  invariant : ∀ (φ : weil t →* GroupAt k I) (B : I → Matrix.GeneralLinearGroup (Fin 3) k),
    RingHom.ker (eval (changeBasis B φ)) = RingHom.ker (eval φ)
  attach : ∀ {X : Type} [AddCommGroup X] [Module k X] [Nontrivial X]
    (σ : GroupAt ℚ_[t] I →* X ≃ₗ[k] X) (sm : Smooth σ), Admissible σ →
    (∀ W, Stable σ W → W ≠ ⊥ → W = ⊤) →
    ∃ φ : weil t →* GroupAt k I, IsLocallyConstant φ ∧
      ∀ z x, center.act σ sm z x = eval φ z • x
  K : Type
  [fieldK : Field K]
  [closedK : IsAlgClosed K]
  [zeroK : CharZero K]
  R : Type
  [ringR : CommRing R]
  ι : R →+* K
  inj : Function.Injective ι
  red : R →+* k
  Z₀ : Type
  [ringZ₀ : CommRing Z₀]
  classicalCenter : SmoothCenter (GroupAt ℚ_[t] I) K Z₀
  trace : ∀ (i : I) (w : weilWild t), ∃ (z : Z) (u : Z₀),
    (∀ φ : weil t →* GroupAt k I, IsLocallyConstant φ → eval φ z = ((φ w.val).2 i).val.trace) ∧
    Ball.LiftedCoefficients center classicalCenter ι red z u ∧
    ∀ q : Kˣ, q.val = (t : K) →
    ∀ η : Torus ℚ_[t] I →* Kˣ, IsLocallyConstant η → GoodRatios η →
    let χ := halfModulus t I q * η
    ∀ v : Principal.space (upper ℚ_[t] I) diag χ,
      classicalCenter.act (Principal.series _ _ χ) (Principal.smooth _ _ _) u v =
        (∑ j, ((torusParameter η w.val).2 i j).val) • v

attribute [local instance] RegularTraceOperators.ringZ RegularTraceOperators.ringZ₀
  RegularTraceOperators.fieldK RegularTraceOperators.closedK RegularTraceOperators.zeroK
  RegularTraceOperators.ringR
variable {I k : Type} [Fintype I] [Field k] {t : ℕ} [Fact t.Prime]
    (P : RegularTraceOperators t I k)

def RegularTraceOperators.operators : WildTraceOperators t I k where
  Z := P.Z
  center := P.center
  eval := P.eval
  invariant := P.invariant
  attach := P.attach
  test := by
    intro i w
    obtain ⟨z,u,hz,lift,law⟩ := P.trace i w
    let a := fun j => diagonalUnit i j (artin t w.val)
    let q := Units.mk0 (t : P.K) (Nat.cast_ne_zero.mpr (Fact.out : t.Prime).ne_zero)
    refine ⟨z,hz,Ball.jacquet_of_regular_lift P.center P.classicalCenter P.ι P.inj P.red z u a
      lift (excludedRatios t I q) (excluded_expand q) ?_⟩
    intro χ lc avoid
    have h := law q rfl (normalized 1 (inverseHalf q) χ) (normalized_smooth _ _ lc)
      (normalized_good q χ avoid)
    dsimp only at h
    rw [normalize_cancel] at h
    have eq : torusParameter (normalized 1 (inverseHalf q) χ) w.val = torusParameter χ w.val :=
      diagonal_injective (normalized_inertia _ _ _ _ w.property.2)
    rw [eq] at h
    exact h

def RegularTraceOperators.traces : WildTraceCenter t I k := P.operators.traces

end
end ACSP.Picard.Sim
