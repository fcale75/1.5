import ACSP.JacquetTest

/-! # Recovering the wild comparison from the image of a trace operator

The spectral point of an irreducible is arbitrary. For each wild element
and each linear factor, test the corresponding trace operator on the
identity coset, modulo upper unipotent differences. The half modulus is
trivial there because the reciprocity image is a unit. -/
namespace ACSP.Picard.Sim
open LocalInertia ClassSet Weil Generation
open scoped Matrix
noncomputable section

structure WildTraceOperators (t : ℕ) [Fact t.Prime] (I k : Type) [Fintype I] [Field k] where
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
  test : ∀ (i : I) (w : weilWild t), ∃ z : Z,
    (∀ φ : weil t →* GroupAt k I, IsLocallyConstant φ → eval φ z = ((φ w.val).2 i).val.trace) ∧
    Ball.JacquetTest center z (fun j => diag (diagonalUnit i j (artin t w.val)))

attribute [local instance] WildTraceOperators.ringZ
variable {I k : Type} [Fintype I] [Field k] {t : ℕ} [Fact t.Prime]
    (P : WildTraceOperators t I k)

theorem half_wild (q : kˣ) (i : I) (j : Fin 3) (w : weilWild t) :
    halfModulus t I q (diagonalUnit i j (artin t w.val)) = 1 := by
  rw [halfModulus,MonoidHom.inv_apply,torusTwist_coordinate,artin_degree,
    show w.val.val.2 = 1 from w.property.2]
  simp

theorem WildTraceOperators.comparison {X : Type} [AddCommGroup X] [Module k X] [Nontrivial X]
    (σ : GroupAt ℚ_[t] I →* X ≃ₗ[k] X) (sm : Smooth σ)
    (φ : weil t →* GroupAt k I) (lc : IsLocallyConstant φ)
    (scalar : ∀ z x, P.center.act σ sm z x = P.eval φ z • x)
    (q : kˣ) (η : Torus ℚ_[t] I →* kˣ)
    (e : Principal.Embeds (upper ℚ_[t] I) diag (halfModulus t I q * η) σ) :
    WildTraces φ (torusParameter η) := by
  intro i x hx
  let w : weilWild t := ⟨x,hx⟩
  obtain ⟨z,hz,test⟩ := P.test i w
  obtain ⟨v,hv⟩ := exists_ne (0 : X)
  have h := test.induced sm e (a := fun j => diagonalUnit i j (artin t w.val))
    (fun _ => rfl) v
  rw [scalar,hz φ lc] at h
  refine (smul_left_injective k hv h).trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [MonoidHom.mul_apply,half_wild,one_mul]
  rfl

def WildTraceOperators.traces : WildTraceCenter t I k where
  Z := P.Z
  center := P.center
  eval := P.eval
  invariant := P.invariant
  attach := by
    intro X _ _ _ σ sm ad irr q _ η _ _ e
    obtain ⟨φ,lc,scalar⟩ := P.attach σ sm ad irr
    refine ⟨φ,lc,P.comparison σ sm φ lc scalar q η e,?_⟩
    let _ : Module P.Z X := Module.compHom X (P.center.act σ sm)
    obtain ⟨v,hv⟩ := exists_ne (0 : X)
    refine ⟨LocalizedModule.mk v (1 : denominators (P.eval φ)),
      LocalizedModule.mk (0 : X) 1,fun eq => ?_⟩
    obtain ⟨z,hz⟩ := LocalizedModule.mk_eq.mp eq
    rw [one_smul,one_smul,smul_zero] at hz
    change P.center.act σ sm z.val v = 0 at hz
    rw [scalar] at hz
    exact smul_ne_zero (show P.eval φ z.val ≠ 0 from z.property) hv hz

end
end ACSP.Picard.Sim
