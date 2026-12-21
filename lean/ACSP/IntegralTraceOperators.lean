import ACSP.IntegralHeckeAction
import ACSP.RegularTraceOperators

/-! # A single integral spectral action suffices for the wild trace test

The two coefficient fields share the same integral operators. The
comparison at every principal level follows from naturality. -/
namespace ACSP.Picard.Sim
open LocalInertia ClassSet Weil Generation
noncomputable section
variable {I R k K Z : Type} [Fintype I] [CommRing R] [Field k] [Field K]
    [CommRing Z] {t : ℕ} [Fact t.Prime]
    (C : IntegralSmoothCenter (GroupAt ℚ_[t] I) R Z)
    (ι : R →+* K) (red : R →+* k)

theorem lifted_at_all_levels (z : Z) (n : ℕ) :
    let J := fullLevel t I n
    ∃ b : (GroupAt ℚ_[t] I ⧸ J) →₀ R,
      b.mapRange ι (map_zero ι) = CosetInduction.coefficients J (C.specialize ι) (full_open n) z ∧
      b.mapRange red (map_zero red) =
        CosetInduction.coefficients J (C.specialize red) (full_open n) z := by
  exact ⟨IntegralSmoothCenter.coefficients _ C (full_open n) z,
    IntegralSmoothCenter.coefficients_specialize _ ι C (full_open n) z,
    IntegralSmoothCenter.coefficients_specialize _ red C (full_open n) z⟩

theorem lifted_integral (z : Z) :
    Ball.LiftedCoefficients (C.specialize red) (C.specialize ι) ι red z z :=
  (Filter.Eventually.of_forall (lifted_at_all_levels C ι red z)).frequently

variable [IsAlgClosed K] [CharZero K]

def integralTraces (inj : Function.Injective ι)
    (eval : (weil t →* GroupAt k I) → Z →+* k)
    (invariant : ∀ (φ : weil t →* GroupAt k I) (B : I → Matrix.GeneralLinearGroup (Fin 3) k),
      RingHom.ker (eval (changeBasis B φ)) = RingHom.ker (eval φ))
    (attach : ∀ {X : Type} [AddCommGroup X] [Module k X] [Nontrivial X]
      (σ : GroupAt ℚ_[t] I →* X ≃ₗ[k] X) (sm : Smooth σ), Admissible σ →
      (∀ W, Stable σ W → W ≠ ⊥ → W = ⊤) →
      ∃ φ : weil t →* GroupAt k I, IsLocallyConstant φ ∧
        ∀ z x, (C.specialize red).act σ sm z x = eval φ z • x)
    (trace : ∀ (i : I) (w : weilWild t), ∃ z : Z,
      (∀ φ : weil t →* GroupAt k I, IsLocallyConstant φ → eval φ z = ((φ w.val).2 i).val.trace) ∧
      ∀ q : Kˣ, q.val = (t : K) →
      ∀ η : Torus ℚ_[t] I →* Kˣ, IsLocallyConstant η → GoodRatios η →
      let χ := halfModulus t I q * η
      ∀ v : Principal.space (upper ℚ_[t] I) diag χ,
        (C.specialize ι).act (Principal.series _ _ χ) (Principal.smooth _ _ _) z v =
          (∑ j, ((torusParameter η w.val).2 i j).val) • v) : WildTraceCenter t I k :=
  RegularTraceOperators.traces
    { Z := Z
      center := C.specialize red
      eval := eval
      invariant := invariant
      attach := attach
      K := K
      R := R
      ι := ι
      inj := inj
      red := red
      Z₀ := Z
      classicalCenter := C.specialize ι
      trace := by
        intro i w
        obtain ⟨z,hz,law⟩ := trace i w
        exact ⟨z,z,hz,lifted_integral C ι red z,law⟩ }

end
end ACSP.Picard.Sim
