import ACSP.WildTransport

/-! # The local unit component in degree one

Use the inverse cyclotomic character, in the convention sending a
uniformizer to arithmetic Frobenius. Only its restriction to inertia
will be used. -/
namespace ACSP.LocalInertia
open FiniteIdeles
noncomputable section
variable {K : Type} [NontriviallyNormedField K] {p : ℕ} [Fact p.Prime]
    (e : K ≃+* ℚ_[p])

def toPadicGalois : Galois K →* Galois ℚ_[p] where
  toFun g := {
    toRingEquiv := ((closureChart e).symm.trans g.toRingEquiv).trans (closureChart e)
    commutes' a := by
      change closureChart e (g ((closureChart e).symm
        (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) a))) = _
      have b := closureChart_base e (e.symm a)
      rw [RingEquiv.apply_symm_apply] at b
      rw [← b,RingEquiv.symm_apply_apply,g.commutes] }
  map_one' := by
    apply AlgEquiv.ext
    intro x
    exact (closureChart e).apply_symm_apply x
  map_mul' g h := by
    apply AlgEquiv.ext
    intro x
    change closureChart e (g (h ((closureChart e).symm x))) =
      closureChart e (g ((closureChart e).symm (closureChart e (h ((closureChart e).symm x)))))
    rw [RingEquiv.symm_apply_apply]

theorem toPadicGalois_transport (g : Galois ℚ_[p]) :
    toPadicGalois e (transport e g) = g := by
  apply AlgEquiv.ext
  intro x
  change closureChart e ((closureChart e).symm (g (closureChart e ((closureChart e).symm x)))) = _
  rw [RingEquiv.apply_symm_apply,RingEquiv.apply_symm_apply]

def unitComponent : Galois K →* Kˣ where
  toFun g := wildUnit e (toPadicGalois e g)
  map_one' := by simp [wildUnit]
  map_mul' g h := by simp [wildUnit,mul_comm]

theorem unitComponent_transport (g : Galois ℚ_[p]) :
    unitComponent e (transport e g) = wildUnit e g :=
  congrArg (wildUnit e) (toPadicGalois_transport e g)

end
end ACSP.LocalInertia
