import ACSP.SplitEvaluation
import ACSP.SplitPrime
import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.NumberTheory.Padics.ProperSpace

/-!
# Scalar extension and approximation at all places above t

The simultaneous evaluation map is an isomorphism. The image of
the number field is dense since a rational scalar can approximate
the first factor of each simple tensor.
-/
namespace ACSP.Auxiliary.SplitAt
open TensorProduct
variable {E : Type*} [Field E] [NumberField E] {t : ℕ} [Fact t.Prime]
variable (s : SplitAt E t)

noncomputable def product (h : SplitAt E t) :
    ℚ_[t] ⊗[ℚ] E ≃ₐ[ℚ_[t]] ((E →ₐ[ℚ] ℚ_[t]) → ℚ_[t]) :=
  AlgEquiv.ofBijective _ (evaluation_bijective ℚ E ℚ_[t] h.count)

theorem product_apply (h : SplitAt E t) (x : ℚ_[t]) (a : E) (σ : E →ₐ[ℚ] ℚ_[t]) :
    h.product (x ⊗ₜ[ℚ] a) σ = x * σ a := rfl

include s in
theorem dense : DenseRange (fun a : E => fun σ : E →ₐ[ℚ] ℚ_[t] => σ a) := by
  let f := (AlgHom.pi (fun σ : E →ₐ[ℚ] ℚ_[t] => σ)).toRingHom.toAddMonoidHom
  let D := f.range.topologicalClosure
  intro y
  change y ∈ D
  obtain ⟨z,rfl⟩ := s.product.surjective y
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add]; exact D.add_mem hx hy
  | tmul x a =>
    have ct : Continuous (fun r : ℚ_[t] => s.product (r ⊗ₜ[ℚ] a)) :=
      continuous_pi fun σ => show Continuous (fun r : ℚ_[t] => r * σ a) from
        continuous_id.mul continuous_const
    refine (Padic.denseRange_ratCast t).induction_on
      (p := fun r => s.product (r ⊗ₜ[ℚ] a) ∈ D) x
      (f.range.isClosed_topologicalClosure.preimage ct) ?_
    intro r
    apply f.range.le_topologicalClosure
    refine ⟨(r : E) * a,?_⟩
    funext σ
    change σ ((r:E)*a) = _
    rw [map_mul,map_ratCast,product_apply]

end ACSP.Auxiliary.SplitAt
