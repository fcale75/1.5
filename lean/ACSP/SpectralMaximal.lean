import ACSP.SpectralSupport
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! # Evaluation over an algebraic extension of a finite field
Every nonzero element of the image has its inverse in the image.
No surjectivity assumption on the evaluation homomorphism is needed. -/
namespace ACSP.Picard
open IntermediateField
noncomputable section
variable (F : Type) [Field F] [Finite F] {k R : Type} [Field k] [CommRing R]
    [Algebra F k] [Algebra.IsAlgebraic F k]

include F in
theorem evaluation_power {x : k} (ne : x ≠ 0) : ∃ n : ℕ, 0 < n ∧ x^n = 1 := by
  let L := F⟮x⟯
  have : FiniteDimensional F L :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have : Finite L := Module.finite_of_finite F
  let y : L := ⟨x,mem_adjoin_simple_self _ _⟩
  have ny : y ≠ 0 := fun e => ne (congrArg Subtype.val e)
  obtain ⟨n,pos,h⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite (Units.mk0 y ny))
  refine ⟨n,pos,?_⟩
  have e := congrArg Units.val h
  rw [Units.val_pow_eq_pow_val,Units.val_one] at e
  exact congrArg (fun z : L => z.val) e

include F in
theorem evaluation_maximal (ev : R →+* k) : (RingHom.ker ev).IsMaximal := by
  apply Ideal.isMaximal_iff.mpr
  refine ⟨by rw [RingHom.mem_ker,map_one]; exact one_ne_zero,?_⟩
  intro J x le ne hx
  obtain ⟨n,pos,e⟩ := evaluation_power F (show ev x ≠ 0 from fun h => ne (RingHom.mem_ker.mpr h))
  have sub : 1 - x^n ∈ J := le (by rw [RingHom.mem_ker,map_sub,map_one,map_pow,e,sub_self])
  have pow : x^n ∈ J := by
    cases n with
    | zero => omega
    | succ m => rw [pow_succ]; exact J.mul_mem_left _ hx
  simpa only [sub_add_cancel] using J.add_mem sub pow

theorem spectral_denominators (ev : R →+* k) [(RingHom.ker ev).IsPrime] :
    denominators ev = (RingHom.ker ev).primeCompl := by
  ext x
  exact not_congr RingHom.mem_ker.symm

end
end ACSP.Picard
