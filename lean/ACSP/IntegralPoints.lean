import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Translation and differences of integral coordinates

Translation by an integral point preserves congruence modulo every
principal ideal. For two pairs of points exchanged by a translation,
the least valuations of their coordinate differences therefore agree.
-/
namespace ACSP.IntegralPoints
open TensorProduct IsDiscreteValuationRing
open Algebra.TensorProduct (productMap productMap_apply_tmul)
noncomputable section

variable {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
    [Algebra R A] [Algebra R S]

theorem preserve {x y : A →ₐ[R] S} {d : S} (h : ∀ a, d ∣ x a - y a)
    (z : A →ₐ[R] S) (u : A ⊗[R] A) :
    d ∣ productMap z x u - productMap z y u := by
  induction u using TensorProduct.inductionOn with
  | tmul a b =>
    rw [productMap_apply_tmul,productMap_apply_tmul,← mul_sub]
    exact dvd_mul_of_dvd_right (h b) _
  | add a b ha hb =>
    rw [map_add,map_add,add_sub_add_comm]
    exact dvd_add ha hb

variable [IsDomain S] [IsDiscreteValuationRing S]

theorem least (x y : A →ₐ[R] S) : ∃ a, ∀ b, x a - y a ∣ x b - y b := by
  let f := fun a => addVal S (x a - y a)
  obtain ⟨_,⟨a,rfl⟩,min⟩ := wellFounded_lt.has_min (Set.range f) ⟨f 0,0,rfl⟩
  exact ⟨a,fun b => addVal_le_iff_dvd.mp (le_of_not_gt (min _ ⟨b,rfl⟩))⟩

theorem differences (Δ : A →ₐ[R] A ⊗[R] A) (z t x y : A →ₐ[R] S)
    (distinct : x ≠ y)
    (xz : ∀ a, productMap x z (Δ a) = x a) (xt : ∀ a, productMap x t (Δ a) = y a)
    (xx : ∀ a, productMap x x (Δ a) = z a) (xy : ∀ a, productMap x y (Δ a) = t a) :
    ∃ a b, z a - t a ≠ 0 ∧ Associated (z a - t a) (x b - y b) := by
  obtain ⟨a,ha⟩ := least z t
  obtain ⟨b,hb⟩ := least x y
  have first (c : A) : z a - t a ∣ x c - y c := by
    rw [← xz c,← xt c]
    exact preserve ha x _
  have second : x b - y b ∣ z a - t a := by
    rw [← xx a,← xy a]
    exact preserve hb x _
  refine ⟨a,b,?_,associated_of_dvd_dvd (first b) second⟩
  intro zero
  apply distinct
  apply AlgHom.ext
  intro c
  have h := first c
  rw [zero,zero_dvd_iff,sub_eq_zero] at h
  exact h

end
end ACSP.IntegralPoints
