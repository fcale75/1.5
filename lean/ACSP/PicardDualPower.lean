import ACSP.OddSymmetricPull
import ACSP.LinePicardRepresentatives

/-! # Pullback by [d] on classes negated by inversion -/
namespace ACSP.Inversion
noncomputable section

theorem CubeLaw.dual_power {M H : Type} [CommGroup M] [AddCommGroup H] {c : M → H}
    (h : CubeLaw c) (x : M) (neg : c x⁻¹ = -c x) (n : ℕ) : c (x^n) = n • c x := by
  have z : CubeLaw.mixed c x x = 0 := by
    have e := h.cube x x⁻¹ x
    rw [mul_inv_cancel,one_mul,inv_mul_cancel,h.one,neg] at e
    unfold CubeLaw.mixed
    calc
      _ = (0 + c (x*x) + 0 - c x - -c x - c x) - c x := by abel
      _ = 0 := by rw [← e,sub_self]
  induction n with
  | zero => rw [pow_zero,h.one,zero_smul]
  | succ n ih =>
    have m := h.power_left x x n
    rw [z,smul_zero,CubeLaw.mixed,sub_eq_zero,sub_eq_iff_eq_add,ih] at m
    rw [pow_succ,m,succ_nsmul,add_comm]

namespace ProjectivePair.Cech.OddCohomology
open AlgebraicGeometry CategoryTheory MonObj

variable {k H : Type} [Field k] [AddCommGroup H]
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X] [IsCommMonObj X]
    {E : H → X.left.Modules} {a : H} (V : PicardValues (X := X) (E a) H)
    (faithful : ∀ b c, Nonempty (E b ≅ E c) → b = c)
    (values : ∀ f : X ⟶ X, Nonempty ((Scheme.Modules.pullback f.left).obj (E a) ≅ E (V.value f)))
    (neg : Nonempty ((Scheme.Modules.pullback (inverseMap X)).obj (E a) ≅ E (-a)))

include faithful values neg in
theorem PicardValues.dual_pull (n : ℕ) :
    Nonempty ((Scheme.Modules.pullback ((𝟙 X)^n).left).obj (E a) ≅ E (n • a)) := by
  have idv : V.value (𝟙 X) = a :=
    faithful _ _ ⟨(values (𝟙 X)).some.symm ≪≫ (Scheme.Modules.pullbackId X.left).app (E a)⟩
  have inv : V.value (𝟙 X)⁻¹ = -a :=
    faithful _ _ ⟨(values (𝟙 X)⁻¹).some.symm ≪≫ neg.some⟩
  have t := values ((𝟙 X)^n)
  rw [V.law.dual_power (𝟙 X) (by rw [inv,idv]),idv] at t
  exact t

end ProjectivePair.Cech.OddCohomology
end
end ACSP.Inversion
