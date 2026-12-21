import ACSP.RightHermitianForm
import ACSP.QuaternionLatticeKernel

/-! # Presenting the division algebra and the right Hermitian space -/
namespace ACSP.Hermitian
open Module NumberField IsDedekindDomain QuaternionModel Arithmetic.RealIsometries
open scoped TensorProduct
noncomputable section
variable {F D W : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] [AddCommGroup W] [Module Dᵐᵒᵖ W] {σ : F →+* ℝ}

def ScalarFixed.coordinates (fix : ScalarFixed F D) (dim : finrank F D = 4) :
    QuaternionModel F Dᵐᵒᵖ := (fix.exists_model dim).some.opposite

theorem ScalarFixed.definite (fix : ScalarFixed F D) (dim : finrank F D = 4)
    (hd : RealDivision F D) : (fix.coordinates dim).definite :=
  ((fix.exists_model dim).some.definite_iff_tensor).mpr hd

theorem ScalarFixed.nonHamilton (fix : ScalarFixed F D) (dim : finrank F D = 4)
    (nh : ¬ Hamilton F D) : ¬ Hamilton F Dᵐᵒᵖ :=
  mt (fix.exists_model dim).some.opposite_hamilton.mp nh

def ScalarFixed.ramified (fix : ScalarFixed F D) (dim : finrank F D = 4)
    (v : Balls.Place F) (odd : (2 : 𝓞 F) ∉ v.asIdeal)
    (division : NoZeroDivisors (v.adicCompletion F ⊗[F] D)) :
    Arithmetic.RamifiedPrime (fix.coordinates dim) :=
  ⟨v,odd,((fix.exists_model dim).some.divisionAt_iff_tensor v).mpr division⟩

theorem RightForm.coordinates (H : RightForm D W) (sig : H.signature σ)
    (size : 3 ≤ finrank Dᵐᵒᵖ W) (fix : ScalarFixed F D) (dim : finrank F D = 4)
    (hd : RealDivision F D) :
    ∃ b : W ≃ₗ[Dᵐᵒᵖ] ((Fin 3 ⊕ Fin (finrank Dᵐᵒᵖ W - 3)) → Dᵐᵒᵖ),
      RealSignature (fix.coordinates dim) b H.left σ := by
  have : CharZero D := (RingHom.charZero_iff (algebraMap F D).injective).mp inferInstance
  have : FiniteDimensional Dᵐᵒᵖ W := FiniteDimensional.of_finrank_pos (by omega)
  refine ⟨LinearEquiv.ofFinrankEq _ _ ?_,
    (H.signature_iff (fix.exists_model dim).some σ _ (fix.definite dim hd)).mp sig⟩
  rw [finrank_pi_fintype]
  simp
  omega

end
end ACSP.Hermitian
