import ACSP.FlatInterchange
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-!
# Descent of the coordinates of a finite group scheme

A point of a finite algebra takes integral values. If the points
are fixed over the quadratic extension, their coordinates lie in
its ring of integers. The group law descends along the inclusion.
-/
namespace ACSP.IntegralPoints
open TensorProduct
open Algebra.TensorProduct (productMap productMap_apply_tmul)
noncomputable section

variable {R S A Ω X W : Type} [CommRing R] [CommRing S] [CommRing A]
    [Algebra R A] [Algebra R S] [Field Ω] [Algebra R Ω]
    [AddCommGroup X] [Group W] {ι : S →ₐ[R] Ω}

theorem factor_point (inj : Function.Injective ι) (P : A →ₐ[R] Ω)
    (img : ∀ a, ∃ z, ι z = P a) :
    ∃ Q : A →ₐ[R] S, ∀ a, ι (Q a) = P a := by
  choose q h using img
  let Q : A →ₐ[R] S :=
    { toFun := q
      map_zero' := inj (by rw [h,map_zero,map_zero])
      map_one' := inj (by rw [h,map_one,map_one])
      map_mul' := fun a b => inj (by rw [h,map_mul,map_mul,h,h])
      map_add' := fun a b => inj (by rw [h,map_add,map_add,h,h])
      commutes' := fun c => inj (by rw [h,P.commutes,ι.commutes]) }
  exact ⟨Q,h⟩

theorem factor_product {p q : A →ₐ[R] S} {x y : A →ₐ[R] Ω}
    (px : ∀ a, ι (p a) = x a) (qy : ∀ a, ι (q a) = y a) (u : A ⊗[R] A) :
    ι (productMap p q u) = productMap x y u := by
  induction u using TensorProduct.inductionOn with
  | tmul a b => rw [productMap_apply_tmul,map_mul,px,qy,productMap_apply_tmul]
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add]

variable [Module.Finite R A]

theorem descend (inj : Function.Injective ι)
    (Δ : A →ₐ[R] A ⊗[R] A) (P : X → A →ₐ[R] Ω) (sep : Function.Injective P)
    (law : ∀ x y a, productMap (P x) (P y) (Δ a) = P (x+y) a)
    {H : Subgroup W} {τ : W →* (Ω ≃ₐ[R] Ω)}
    (fixed : ∀ z, IsIntegral R z → (∀ g ∈ H, τ g z = z) → ∃ s, ι s = z)
    (inv : ∀ x a, ∀ g ∈ H, τ g (P x a) = P x a) :
    ∃ Q : X → A →ₐ[R] S, Function.Injective Q ∧ (∀ x a, ι (Q x a) = P x a) ∧
      ∀ x y a, productMap (Q x) (Q y) (Δ a) = Q (x+y) a := by
  have img (x : X) (a : A) : ∃ z, ι z = P x a :=
    fixed _ (IsIntegral.map (P x) (Algebra.IsIntegral.isIntegral a)) (inv x a)
  choose Q h using fun x => factor_point inj (P x) (img x)
  refine ⟨Q,?_,h,?_⟩
  · intro x y eq
    apply sep
    apply AlgHom.ext
    intro a
    rw [← h,eq,h]
  intro x y a
  apply inj
  rw [factor_product (h x) (h y),law,h]

end
end ACSP.IntegralPoints
