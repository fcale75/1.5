import ACSP.AlbertDiagonalChange
import ACSP.TheoremBExceptionalRank

/-! # Real forms with last diagonal entry of prescribed sign -/
namespace ACSP.Cayley.Double
open Module NumberField Arithmetic
noncomputable section
variable {O : Type} [NonAssocRing O] [Module ℝ O] [StarRing O]
    [IsScalarTower ℝ O O] [SMulCommClass ℝ O O]

def sameProduct (S : ScalarStar ℝ O) (d s : ℝˣ) : Prop :=
  ∃ e : space (weights d) S ≃ₗ[ℝ] space (weights s) S,
    ∀ x y, e (jordan x y) = jordan (e x) (e y)

theorem sameProduct_of_sign (S : ScalarStar ℝ O) (d s : ℝˣ)
    (pos : 0 < d.val / s.val) : sameProduct S d s := by
  let u : ℝˣ := Units.mk0 (Real.sqrt (d.val / s.val)) (Real.sqrt_pos.mpr pos).ne'
  have last : d.val = s.val * u.val ^ 2 := by
    change d.val = s.val * (Real.sqrt (d.val / s.val)) ^ 2
    rw [Real.sq_sqrt pos.le,mul_div_cancel₀ _ s.ne_zero]
  have rel (i : Fin 3) :
      (weights d i).val = (weights s i).val * (weights u i).val ^ 2 := by
    fin_cases i <;> simp [weights,last]
  exact ⟨diagonalEquiv S (weights u) rel,diagonal_jordan S (weights u) rel⟩

variable {F V : Type} [Field F] [NumberField F] [NonAssocRing V] [Module F V] [StarRing V]
    [IsScalarTower F V V] [SMulCommClass F V V] [Nontrivial V] [FiniteDimensional F V]
    (M : Composition F V) (d : Fˣ) (ξ : F →+* ℝ)

def signedForms : Prop :=
  ∀ τ : F →+* ℝ, let U := RealFiber.completed M τ
    finrank ℝ U.O = 8 ∧ (∀ x : U.O, x ≠ 0 → 0 < U.N.norm x) ∧
    (τ = ξ → sameProduct U.starLaw (RealFiber.weight d τ) (-1)) ∧
    (τ ≠ ξ → sameProduct U.starLaw (RealFiber.weight d τ) 1)

theorem signedForms_of_positive (dim : finrank F V = 8)
    (pos : ∀ τ : F →+* ℝ, ∀ x : V, x ≠ 0 → 0 < τ (M.norm x))
    (sign : QuadraticForms.singleNegative ξ d) : signedForms M d ξ := by
  intro τ U
  refine ⟨U.dim.symm.trans dim,RealFiber.norm_positive M τ (pos τ),?_,?_⟩
  · intro eq
    apply sameProduct_of_sign
    change 0 < τ d.val / (-1 : ℝ)
    rw [eq]
    exact div_pos_of_neg_of_neg sign.1 (by norm_num)
  intro ne
  apply sameProduct_of_sign
  change 0 < τ d.val / (1:ℝ)
  rw [div_one]
  exact sign.2 τ ne

end
end ACSP.Cayley.Double
