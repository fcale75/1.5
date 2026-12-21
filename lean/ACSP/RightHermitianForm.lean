import ACSP.IntrinsicRamification
import ACSP.SignatureClassification

/-! # Right quaternionic vector spaces

Keep the vector space and every linear map unchanged. The opposite
algebra acts on the left, and the form takes (x,y) to op(h(y,x)). -/
namespace ACSP.Hermitian
open Module MulOpposite QuaternionModel Arithmetic.RealIsometries QuadraticForms
noncomputable section
variable {F D W : Type} [Field F] [DivisionRing D] [StarRing D] [Algebra F D]
    [AddCommGroup W] [Module Dᵐᵒᵖ W]

def QuaternionModel.starIso (B : QuaternionModel F D) : Dᵐᵒᵖ ≃ₐ[F] D where
  toRingEquiv := starRingEquiv.symm
  commutes' c := B.star_scalar c

def QuaternionModel.opposite (B : QuaternionModel F D) : QuaternionModel F Dᵐᵒᵖ where
  a := B.a
  b := B.b
  equiv := B.starIso.trans B.equiv
  conj x := B.conj (star (unop x))

theorem QuaternionModel.opposite_hamilton (B : QuaternionModel F D) :
    Hamilton F Dᵐᵒᵖ ↔ Hamilton F D :=
  ⟨fun ⟨e⟩ => ⟨B.starIso.symm.trans e⟩,fun ⟨e⟩ => ⟨B.starIso.trans e⟩⟩

structure RightForm (D W : Type) [DivisionRing D] [StarRing D]
    [AddCommGroup W] [Module Dᵐᵒᵖ W] where
  h : W → W → D
  add : ∀ x y z, h x (y+z) = h x y + h x z
  mul : ∀ a x y, h x (op a • y) = h x y * a
  symm : ∀ x y, h y x = star (h x y)

namespace RightForm
variable (H : RightForm D W)

def left : Form Dᵐᵒᵖ W where
  h x y := op (H.h y x)
  add x y z := congrArg op (H.add z x y)
  mul a x y := congrArg op (H.mul (unop a) y x)
  symm x y := congrArg op (H.symm y x)

theorem isometry (g : W ≃ₗ[Dᵐᵒᵖ] W) :
    g ∈ H.left.group ↔ ∀ x y, H.h (g x) (g y) = H.h x y :=
  ⟨fun h x y => op_injective (h y x),fun h x y => congrArg op (h y x)⟩

def signature (σ : F →+* ℝ) : Prop :=
  ∃ (e : W) (c : F), H.h e e = algebraMap F D c ∧ σ c < 0 ∧
    (∀ x : W, x ≠ 0 → H.h e x = 0 → ∀ r : F, H.h x x = algebraMap F D r → 0 < σ r) ∧
    ∀ τ : F →+* ℝ, τ ≠ σ → ∀ x : W, x ≠ 0 → ∀ r : F,
      H.h x x = algebraMap F D r → 0 < τ r

theorem signature_left (σ : F →+* ℝ) :
    H.signature σ ↔ ∃ e c, Signature H.left σ e c := by
  simp only [signature,Signature,left,MulOpposite.algebraMap_apply,op_inj,op_eq_zero_iff]

variable [NumberField F] [CharZero D] (B : QuaternionModel F D) (σ : F →+* ℝ)
    {m : ℕ} (b : W ≃ₗ[Dᵐᵒᵖ] ((Fin 3 ⊕ Fin m) → Dᵐᵒᵖ))

theorem signature_iff (hd : B.definite) :
    H.signature σ ↔ RealSignature B.opposite b H.left σ := by
  rw [H.signature_left]
  refine ⟨?_,fun h => h.rational hd⟩
  rintro ⟨e,c,s⟩
  let _ : FiniteDimensional Dᵐᵒᵖ W := Module.Finite.of_surjective b.symm.toLinearMap b.symm.surjective
  have dim : 3 + m = finrank Dᵐᵒᵖ W := by rw [b.finrank_eq,finrank_pi_fintype]; simp
  let law := PositiveNorms.model (reduced_norm F) (B := B.opposite) hd σ
  obtain ⟨f,_,eq⟩ := s.normal_form B.opposite law dim
  exact real_of_normal b ⟨s.2.1,s.other⟩ f eq

end RightForm
end
end ACSP.Hermitian
