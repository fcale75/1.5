import ACSP.DihedralHyperplaneDimension
import ACSP.OddForm

/-! # The same rational binary form in each orthogonal complement

The negative vector in the complement need not have the prescribed
length. The quotient of the two negative lengths is totally positive,
so rescale by the reduced norm theorem.
-/
namespace ACSP.Hermitian.Trace
open Module QuaternionModel Isotropic
noncomputable section
variable {F D V : Type} [Field F] [CharZero F] [DivisionRing D] [StarRing D] [Algebra F D]
    [AddCommGroup V] [Module D V] [FiniteDimensional D V] (B : QuaternionModel F D)
    {H : Form D V} {σ : F →+* ℝ} {u : V} {a : F} (sig : Signature H σ u a)
    (norm : B.NormTheorem) {L : Submodule D V}

include sig norm in
theorem negative_prescribed (h : PositiveOn H σ L) :
    ∃ x, Perp H L x ∧ H.h x x = algebraMap F D a := by
  obtain ⟨v,b,p,vv,neg⟩ := negative_perp B sig h
  have nb : b ≠ 0 := fun e => neg.ne (by rw [e,map_zero])
  have nz (w : V) (c : F) (nc : c ≠ 0) (hw : H.h w w = algebraMap F D c) : w ≠ 0 := by
    intro e
    rw [e,zero_left] at hw
    exact nc ((algebraMap F D).injective (hw.symm.trans (map_zero _).symm))
  have pos (τ : F →+* ℝ) : 0 < τ (a/b) := by
    rw [map_div₀]
    by_cases he : τ = σ
    · rw [he]
      exact div_pos_of_neg_of_neg sig.2.1 neg
    exact div_pos (sig.2.2.2 τ he u (nz u a sig.nonzero sig.1) a sig.1)
      (sig.2.2.2 τ he v (nz v b nb vv) b vv)
  obtain ⟨t,ht⟩ := norm (a/b) (div_ne_zero sig.nonzero nb) pos
  refine ⟨t • v,fun y hy => ?_,?_⟩
  · rw [H.mul,p y hy,mul_zero]
  rw [H.mul_right,H.mul,vv,← Algebra.commutes b t,mul_assoc,← B.nrd_scalar,ht,
    ← map_mul,mul_div_cancel₀ _ nb]

include sig norm in
theorem perpendicular_pair (defi : B.definite) (h : RationalSpace H σ L) :
    ∃ x y, Perp H L x ∧ Perp H L y ∧ Signature H σ x a ∧
      H.h y x = 0 ∧ H.h y y = 1 := by
  obtain ⟨x,hx,xx⟩ := negative_prescribed B sig norm h.1
  have s := change_axis B defi sig xx sig.2.1
  have t := onSpace_signature s (L := orthogonal H L) hx
  have eq := Submodule.finrank_add_eq_of_isCompl h.1.complement
  have dim : 1 < finrank D (orthogonal H L) := by have := h.2.2; omega
  obtain ⟨b,perp,diag,_⟩ := Form.unit_list (t.rescale B norm) 1 dim
  exact ⟨x,(b 0).val,hx,(b 0).property,s,perp 0,diag 0⟩

end
end ACSP.Hermitian.Trace
