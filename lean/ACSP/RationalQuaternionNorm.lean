import ACSP.IntegerNorm
import ACSP.NormForms
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-!
# Every positive rational is a norm from every definite quaternion algebra

The integral calculation applies after multiplying each of the three
parameters by the square of its denominator. The final statement is
transported to any totally real number field with just one real embedding.
-/
namespace ACSP.Hermitian.QuaternionModel
open NumberField Module
noncomputable section

theorem Represents.unscale {a b c : ℚ} (x y z : ℚ) (nz : z ≠ 0)
    (h : Represents (a*x^2) (b*y^2) (c*z^2)) : Represents a b c := by
  obtain ⟨r,s,u,v,e⟩ := h
  refine ⟨r/z,x*s/z,y*u/z,x*y*v/z,?_⟩
  field_simp
  linear_combination e

theorem clear_square (t : ℚ) : ((t.num * (t.den : ℤ) : ℤ) : ℚ) = t * t.den^2 := by
  have nz : (t.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr t.den_ne_zero
  have e := (div_eq_iff nz).mp t.num_div_den
  rw [Int.cast_mul,Int.cast_natCast,e,mul_assoc,sq]

theorem rational_norm {a b c : ℚ} (ha : a < 0) (hb : b < 0) (hc : 0 < c) :
    Represents a b c := by
  have den (t : ℚ) : (0 : ℤ) < t.den := by exact_mod_cast t.den_pos
  have h := integer_norm
    (mul_neg_of_neg_of_pos (Rat.num_neg.mpr ha) (den a))
    (mul_neg_of_neg_of_pos (Rat.num_neg.mpr hb) (den b))
    (mul_pos (Rat.num_pos.mpr hc) (den c))
  rw [clear_square,clear_square,clear_square] at h
  exact Represents.unscale _ _ _ (Nat.cast_ne_zero.mpr c.den_ne_zero) h

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Subsingleton (F →+* ℝ)]

theorem rational_onto (F : Type) [Field F] [NumberField F] [IsTotallyReal F]
    [Subsingleton (F →+* ℝ)] : Function.Surjective (algebraMap ℚ F) := by
  have rank : finrank ℚ F = 1 := by
    apply le_antisymm _ (Nat.succ_le_of_lt finrank_pos)
    rw [← Embeddings.card F ℂ, Fintype.card_le_one_iff]
    intro σ τ
    have hs := IsTotallyReal.complexEmbedding_isReal σ
    have ht := IsTotallyReal.complexEmbedding_isReal τ
    ext x
    rw [← hs.coe_embedding_apply x,← ht.coe_embedding_apply x,
      Subsingleton.elim hs.embedding ht.embedding]
  exact (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp rank).surjective

theorem normForms_of_one_place (σ : F →+* ℝ) {a : F} (ha : σ a < 0) :
    NormForms a := by
  intro b hb c _ hc
  have pos := hc σ
  have neg := hb σ
  obtain ⟨x,rfl⟩ := rational_onto F a
  obtain ⟨y,rfl⟩ := rational_onto F b
  obtain ⟨z,rfl⟩ := rational_onto F c
  change σ (x : F) < 0 at ha
  change σ (y : F) < 0 at neg
  change 0 < σ (z : F) at pos
  rw [map_ratCast,Rat.cast_lt_zero] at ha neg
  rw [map_ratCast,Rat.cast_pos] at pos
  obtain ⟨r,s,u,v,e⟩ := rational_norm ha neg pos
  refine ⟨algebraMap ℚ F r,algebraMap ℚ F s,algebraMap ℚ F u,algebraMap ℚ F v,?_⟩
  simpa only [map_sub,map_mul,map_pow] using congrArg (algebraMap ℚ F) e

end
end ACSP.Hermitian.QuaternionModel
