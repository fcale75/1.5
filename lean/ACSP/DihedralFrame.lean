import ACSP.DihedralGramEquiv

/-! # The integral Gram matrix adapted to the two reflections -/
namespace ACSP.Hermitian.Form.UnitPair
open Module Isotropic
noncomputable section
variable {D V : Type} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module D V]
    {H : Form D V} {P : H.UnitPair} {z : V} {m : ℕ}
local notation "J" => Fin 3 ⊕ Fin m
open QuaternionModel

structure Frame (P : H.UnitPair) (m : ℕ) where
  f : ((Fin 3 ⊕ Fin m) → D) ≃ₗ[D] V
  gram : ∀ x y, H.h (f x) (f y) = ∑ j, x (swap m j) * star (y j)
  axis : f (Pi.basisFun D _ (.inl 0)) = P.e
  unit : f (Pi.basisFun D _ (.inl 1)) = P.first
  dual : P.Partner (f (Pi.basisFun D _ (.inl 2)))
  perp : ∀ i, H.h (f (Pi.basisFun D _ (.inr i))) P.first = 0
  ortho : ∀ i, H.h (f (Pi.basisFun D _ (.inr i))) P.e = 0

variable {F : Type} [Field F] [CharZero F] [Algebra F D]
    {σ : F →+* ℝ} {u : V} {a : F} [CharZero D] [FiniteDimensional D V]

theorem frame_exists (B : QuaternionModel F D) (sur : B.NormTheorem)
    (sig : Signature H σ u a) (P : H.UnitPair) (dim : 3 + m = finrank D V) :
    Nonempty (P.Frame m) := by
  obtain ⟨z,h⟩ := P.partner_exists (nondegenerate sig)
  obtain ⟨b,be,bf,bz,bb⟩ := h.complement sig B sur m dim.le
  have size : Fintype.card (Fin 3 ⊕ Fin m) = finrank D V := by rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,dim]
  obtain ⟨f,eq,gram⟩ := gram_equiv (swap m) _ (frame_gram h b be bf bz bb) size
  refine ⟨⟨f,gram,eq (.inl 0),eq (.inl 1),?_,?_,?_⟩⟩
  · rw [eq]; exact h
  · intro i; rw [eq]; exact bf i
  intro i; rw [eq]; exact be i

end
end ACSP.Hermitian.Form.UnitPair
