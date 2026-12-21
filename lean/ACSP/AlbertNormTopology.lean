import ACSP.AlbertProduct
import ACSP.CompositionBasis

/-! # Continuity of the scalar part and norm of a composition algebra -/
namespace ACSP.Cayley.Composition
noncomputable section


open Double
variable {K O : Type} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
    [NormedEntries O] [NormedSpace K O] [StarRing O] [IsScalarTower K O O]
    [SMulCommClass K O O] [FiniteDimensional K O] [Nontrivial O] (C : Composition K O)

omit [IsScalarTower K O O] [SMulCommClass K O O] in
theorem re_continuous : Continuous C.re :=
  (show O →ₗ[K] K from ⟨⟨C.re,C.re_add⟩,C.re_smul⟩).continuous_of_finiteDimensional

omit [CompleteSpace K] [FiniteDimensional K O] [IsScalarTower K O O] [SMulCommClass K O O] in
theorem re_unit : C.re 1 = 1 := by
  apply mul_left_cancel₀ (two_ne_zero : (2:K) ≠ 0)
  apply smul_left_injective K (one_ne_zero : (1:O) ≠ 0)
  dsimp only
  rw [← C.trace,star_one,mul_one,two_smul]

theorem norm_continuous : Continuous C.norm := by
  let m : O →ₗ[K] O →ₗ[K] O := LinearMap.mk₂ K (fun x y : O => x * y)
    add_mul smul_mul_assoc mul_add (by intro a x b; rw [mul_smul_comm])
  let c : O →ₗ[K] O := ⟨⟨star,star_add⟩,C.scalar⟩
  have ct : Continuous (fun x : O => x * star x) :=
    (continuousBilinear m).continuous.clm_apply c.continuous_of_finiteDimensional
  have eq : C.re ∘ (fun x => x * star x) = C.norm := by
    ext x
    rw [Function.comp_apply,C.norm_eq,C.re_smul,C.re_unit,mul_one]
  rw [← eq]
  exact C.re_continuous.comp ct

end
end ACSP.Cayley.Composition
