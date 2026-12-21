import ACSP.IntegralSplitTensor
import ACSP.IntegralSplitOrder

/-! # Integral closure in the split local algebra -/
namespace ACSP.Auxiliary.SplitAt
open NumberField IsDedekindDomain Matrix EmbeddingPrime
open scoped TensorProduct Classical
noncomputable section
variable {E : Type} [Field E] [NumberField E] {p : ℕ} [Fact p.Prime]
local notation "T" => E →ₐ[ℚ] ℚ_[p]
local notation "O" => ℤ_[p]
local notation "A" => ℤ_[p] ⊗[ℤ] (𝓞 E)
local notation "B" => ℚ_[p] ⊗[ℚ] E
open Picard.Sim.Geometric

def extendOrder (s : SplitAt E p) : (A) →ₐ[O] (B) :=
  let f := AlgHom.pi (fun i : T => (Algebra.ofId (O) ℚ_[p]).comp (Pi.evalAlgHom (O) _ i))
  (s.product.symm.restrictScalars (O)).toAlgHom.comp (f.comp s.integerProduct.toAlgHom)

theorem extendOrder_apply (s : SplitAt E p) (x : A) (i : T) :
    s.product (s.extendOrder x) i = (s.integerProduct x i : ℚ_[p]) := by
  change s.product (s.product.symm (fun j => (s.integerProduct x j : ℚ_[p]))) i = _
  rw [AlgEquiv.apply_symm_apply]

theorem extendOrder_tmul (s : SplitAt E p) (c : O) (a : 𝓞 E) :
    s.extendOrder (c ⊗ₜ[ℤ] a) = (c : ℚ_[p]) ⊗ₜ[ℚ] (algebraMap (𝓞 E) E a) := by
  apply s.product.injective
  funext i
  rw [extendOrder_apply,integerProduct_tmul]

theorem extendOrder_injective (s : SplitAt E p) : Function.Injective s.extendOrder := by
  intro x y h
  apply s.integerProduct.injective
  funext i
  apply Subtype.ext
  exact ((s.extendOrder_apply x i).symm.trans
    (congrFun (congrArg s.product h) i)).trans (s.extendOrder_apply y i)

theorem extendOrder_range (s : SplitAt E p) (x : B) :
    x ∈ Set.range s.extendOrder ↔ IsIntegral (O) x := by
  constructor
  · rintro ⟨y,rfl⟩
    exact (IsIntegral.of_finite (O) y).map s.extendOrder
  intro hx
  have h : IsIntegral (O) (s.product x) := hx.map s.product.toAlgHom
  let c : (T) → O := fun i => ⟨s.product x i,(integral_product _).mp h i⟩
  refine ⟨s.integerProduct.symm c,s.product.injective (funext fun i => ?_)⟩
  rw [extendOrder_apply,AlgEquiv.apply_symm_apply]

end
end ACSP.Auxiliary.SplitAt
