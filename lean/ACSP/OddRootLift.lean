import ACSP.RegularShear
import ACSP.OddRoot

/-!
# Recovering a trace character before reduction

If the reduction of an additive character of the matrix space is
trivial on the kernel of the trace pairing, so is the character.
The geometric sum gives the needed injectivity on roots of unity.
-/
namespace ACSP.Balls
open Matrix
noncomputable section
variable {R F k : Type} [CommRing R] [IsDomain R] [Field F] [Field k]

theorem SplitRegular.section_pair {M : Matrix (Fin 2) (Fin 2) F} (reg : SplitRegular M) :
    ∃ B : Matrix (Fin 2) (Fin 2) F, (M * B).trace = 1 := by
  have ne : ∃ i j, M i j ≠ 0 := by
    by_contra! all
    rcases reg.nonscalar with h|h|h
    · exact h (all _ _)
    · exact h (all _ _)
    · exact h ((all _ _).trans (all _ _).symm)
  obtain ⟨i,j,h⟩ := ne
  exact ⟨Matrix.single j i (M i j)⁻¹,by
    rw [trace_mul_comm,trace_single_mul,smul_eq_mul,inv_mul_cancel₀ h]⟩

variable [Fintype F]

theorem lift_pairing (σ : R →+* k) (card : (Fintype.card F : k) ≠ 0)
    (ψ : F → kˣ) (add : ∀ x y, ψ (x+y) = ψ x * ψ y)
    {M : Matrix (Fin 2) (Fin 2) F} (reg : SplitRegular M)
    (χ : Matrix (Fin 2) (Fin 2) F → R) (one : χ 0 = 1)
    (plus : ∀ X Y, χ (X+Y) = χ X * χ Y)
    (red : ∀ X, σ (χ X) = (ψ (M * X).trace : k)) :
    ∃ φ : F → R, (∀ x y, φ (x+y) = φ x * φ y) ∧
      (∀ x, σ (φ x) = (ψ x : k)) ∧ ∀ X, χ X = φ (M*X).trace := by
  obtain ⟨B,hB⟩ := reg.section_pair
  have sec (x : F) : (M * (x • B)).trace = x := by
    rw [Matrix.mul_smul,trace_smul,hB,smul_eq_mul,mul_one]
  have pow (X : Matrix (Fin 2) (Fin 2) F) (d : ℕ) : χ (d • X) = χ X ^ d := by
    induction d with
    | zero => rw [zero_smul,one,pow_zero]
    | succ d ih => rw [succ_nsmul,plus,ih,pow_succ]
  have exp (X : Matrix (Fin 2) (Fin 2) F) : χ X ^ Fintype.card F = 1 := by
    have h : Fintype.card F • X = 0 := by
      ext i j
      rw [Matrix.smul_apply,Matrix.zero_apply,← Nat.card_eq_fintype_card]
      exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard _)
    rw [← pow,h,one]
  refine ⟨fun x => χ (x • B),fun x y => by simp only [add_smul,plus],
    fun x => by simp only [red,sec],?_⟩
  intro X
  let Y := (M*X).trace • B
  have h : χ (X-Y) = 1 := by
    apply odd_root σ card (exp _)
    rw [red,Matrix.mul_sub,trace_sub,show (M*Y).trace = _ from sec _,sub_self,
      Duality.zero add,Units.val_one]
  have e := plus (X-Y) Y
  rwa [sub_add_cancel,h,one_mul] at e

end
end ACSP.Balls

