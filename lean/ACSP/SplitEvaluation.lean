import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Evaluation on a finite set of distinct homomorphisms

For each ordered pair choose an element taking values 1 and 0.
Products give the indicator functions and thus surjectivity.
-/
namespace ACSP.Auxiliary
open TensorProduct
variable {A P I : Type*} [CommRing A] [Field P] [Algebra P A] [Fintype I]
    (φ : I → A →ₐ[P] P) (inj : Function.Injective φ)

omit [Fintype I] in
include inj in
theorem separate (i j : I) (ne : i ≠ j) : ∃ a : A, φ i a = 1 ∧ φ j a = 0 := by
  obtain ⟨a,d⟩ := Function.ne_iff.mp (show (φ i : A → P) ≠ φ j from
    fun h => ne (inj (AlgHom.ext (congrFun h))))
  refine ⟨(φ i a - φ j a)⁻¹ • (a - algebraMap P A (φ j a)),?_,?_⟩
  · rw [map_smul,map_sub,AlgHom.commutes,Algebra.algebraMap_self_apply,smul_eq_mul,inv_mul_cancel₀ (sub_ne_zero.mpr d)]
  · rw [map_smul,map_sub,AlgHom.commutes,Algebra.algebraMap_self_apply,sub_self,smul_zero]

include inj in
theorem interpolate : Function.Surjective (AlgHom.pi φ) := by
  classical
  have delta (i : I) : ∃ a : A, ∀ j, φ j a = if i = j then 1 else 0 := by
    have pair (j : I) : ∃ a : A, φ i a = 1 ∧ (i ≠ j → φ j a = 0) := by
      by_cases eq : i = j
      · exact ⟨1,map_one _,fun h => (h eq).elim⟩
      obtain ⟨a,h,k⟩ := separate φ inj i j eq
      exact ⟨a,h,fun _ => k⟩
    choose a h k using pair
    refine ⟨∏ j, a j,fun j => ?_⟩
    rw [map_prod]
    split
    · subst j; exact Finset.prod_eq_one (fun l _ => h l)
    · rename_i ne
      exact Finset.prod_eq_zero (Finset.mem_univ j) (k j ne)
  choose a h using delta
  intro y
  refine ⟨∑ i, y i • a i,?_⟩
  funext j
  change φ j _ = y j
  simp [map_sum,h]

variable (F E P : Type*) [Field F] [Field E] [Field P] [Algebra F E] [Algebra F P]
    [FiniteDimensional F E] [Fintype (E →ₐ[F] P)]

noncomputable def evaluation : P ⊗[F] E →ₐ[P] ((E →ₐ[F] P) → P) :=
  AlgHom.pi (fun σ => AlgHom.liftEquiv F P E P σ)

theorem evaluation_bijective (card : Fintype.card (E →ₐ[F] P) = Module.finrank F E) :
    Function.Bijective (evaluation F E P) := by
  have h : Function.Surjective (evaluation F E P) :=
    interpolate _ (AlgHom.liftEquiv F P E P).injective
  have eq : Module.finrank P (P ⊗[F] E) = Module.finrank P ((E →ₐ[F] P) → P) := by
    rw [Module.finrank_baseChange,Module.finrank_pi,card]
  have : FiniteDimensional P (P ⊗[F] E) := FiniteDimensional.of_finrank_pos
    (by rw [Module.finrank_baseChange]; exact Module.finrank_pos)
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (evaluation F E P).toLinearMap) eq).mpr h,h⟩

end ACSP.Auxiliary
