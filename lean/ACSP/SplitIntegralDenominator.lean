import ACSP.IntegralSplitImage
import Mathlib.NumberTheory.Padics.WithVal

/-! # Clearing denominators without changing the lattice at the split prime -/
namespace ACSP.Auxiliary.SplitAt
open NumberField IsDedekindDomain Matrix EmbeddingPrime
open scoped TensorProduct Classical
noncomputable section
variable {E : Type} [Field E] [NumberField E] {p : ℕ} [Fact p.Prime]
local notation "T" => E →ₐ[ℚ] ℚ_[p]
local notation "O" => ℤ_[p]
local notation "A" => ℤ_[p] ⊗[ℤ] (𝓞 E)
open Picard.Sim.Geometric
local notation "B" => ℚ_[p] ⊗[ℚ] E

theorem integral_functional (s : SplitAt E p) (f : E →ₗ[ℚ] ℚ)
    (hf : ∀ a : 𝓞 E, ∃ z : ℤ, f (algebraMap (𝓞 E) E a) = z)
    (x : E) (h : ∀ i : T, ‖i x‖ ≤ 1) :
    ‖(f x : ℚ_[p])‖ ≤ 1 := by
  let u : (B) →ₗ[ℚ_[p]] ℚ_[p] :=
    (Algebra.TensorProduct.rid ℚ ℚ_[p] ℚ_[p]).toLinearMap.comp (f.baseChange ℚ_[p])
  have val (b : ℚ_[p]) (y : E) : u (b ⊗ₜ[ℚ] y) = (f y : ℚ_[p]) * b := by
    change Algebra.TensorProduct.rid ℚ ℚ_[p] ℚ_[p] (f.baseChange ℚ_[p] _) = _
    rw [LinearMap.baseChange_tmul,Algebra.TensorProduct.rid_tmul,Algebra.smul_def]
    rfl
  have hx : IsIntegral (O) ((1:ℚ_[p]) ⊗ₜ[ℚ] x) := by
    have hi : IsIntegral (O) (s.product ((1:ℚ_[p]) ⊗ₜ[ℚ] x)) := by
      apply (integral_product _).mpr
      intro i
      rw [product_apply,one_mul]
      exact h i
    simpa only [AlgEquiv.coe_toAlgHom,AlgEquiv.symm_apply_apply] using
      hi.map s.product.symm.toAlgHom
  have good (y : A) : u (s.extendOrder y) ∈ PadicInt.subring p := by
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => rw [map_add,map_add]; exact (PadicInt.subring p).add_mem hy hz
    | tmul b a =>
      obtain ⟨z,e⟩ := hf a
      rw [extendOrder_tmul,val,e,Rat.cast_intCast]
      exact (PadicInt.subring p).mul_mem (intCast_mem _ _) b.property
  obtain ⟨y,e⟩ := (s.extendOrder_range _).mpr hx
  have hv := good y
  rw [e,val,mul_one] at hv
  exact hv

theorem clear_denominator (s : SplitAt E p) (x : E) (h : ∀ i : T, ‖i x‖ ≤ 1) :
    ∃ m : ℕ, p.Coprime m ∧ IsIntegral ℤ ((m:E)*x) := by
  let b := integralBasis E
  let c := b.repr x
  let m := ∏ j, (c j).den
  refine ⟨m,Nat.coprime_prod_right_iff.mpr ?_,?_⟩
  · intro j _
    rw [(Fact.out : p.Prime).coprime_iff_not_dvd,← Rat.padicValuation_le_one_iff,
      ← Padic.norm_rat_le_one_iff_padicValuation_le_one]
    exact s.integral_functional (b.coord j)
      (fun a => ⟨(RingOfIntegers.basis E).repr a j,integralBasis_repr_apply E a j⟩) x h
  have eq : (m:E) * x = ∑ j, algebraMap ℚ E ((m:ℚ) * c j) * b j := by
    conv_lhs => rhs; rw [← b.sum_repr x]
    simp only [Finset.mul_sum,Algebra.smul_def,map_mul,map_natCast,mul_assoc,c]
  rw [eq]
  apply IsIntegral.sum
  intro j _
  have hd : (c j).den ∣ m := Finset.dvd_prod_of_mem (fun i => (c i).den) (Finset.mem_univ j)
  obtain ⟨r,e⟩ := hd
  rw [e,mul_comm (c j).den,Nat.cast_mul,mul_assoc,Rat.den_mul_eq_num,map_mul,map_natCast,
    map_intCast,show b j = _ from integralBasis_apply E j]
  exact ((isIntegral_natCast r).mul (isIntegral_intCast _)).mul (RingOfIntegers.isIntegral_coe _)

end
end ACSP.Auxiliary.SplitAt
