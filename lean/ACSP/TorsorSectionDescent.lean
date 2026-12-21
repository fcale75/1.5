import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! # Descent of sections over an affine finite torsor -/
namespace ACSP.Inversion.ProjectivePair.Cech
open TensorProduct
noncomputable section
variable {R S M : Type} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [Module.FaithfullyFlat R S]

/-- Modulo the image of M the second pullback vanishes. Faithful
flatness therefore makes the original class vanish in the quotient. -/
theorem section_equalizer (x : S ⊗[R] M)
    (eq : (1:S) ⊗ₜ[R] x = (TensorProduct.mk R S M 1).lTensor S x) :
    ∃ y : M, (1:S) ⊗ₜ[R] y = x := by
  let i := TensorProduct.mk R S M 1
  let q := (LinearMap.range i).mkQ
  have zero : q.comp i = 0 := by
    ext y
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨y,rfl⟩
  have h : q x = 0 := by
    apply Module.FaithfullyFlat.tensorProduct_mk_injective (A := R) (B := S)
    change (1:S) ⊗ₜ[R] q x = (1:S) ⊗ₜ[R] (0 : _)
    rw [← LinearMap.lTensor_tmul,eq]
    change q.lTensor S (i.lTensor S x) = _
    rw [← LinearMap.lTensor_comp_apply,zero]
    simp
  exact (Submodule.Quotient.mk_eq_zero (LinearMap.range i)).mp h

variable {G : Type} [Fintype G]

/-- A section fixed by the translations has equal pullbacks on the
fiber square, since this square is the disjoint union of their graphs. -/
theorem torsor_descent (σ : G → S →ₗ[R] S)
    (e : S ⊗[R] S ≃ₗ[R] (G → S))
    (graphs : ∀ a b g, e (a ⊗ₜ[R] b) g = a * σ g b)
    (one : ∀ g, σ g 1 = 1)
    (x : S ⊗[R] M) (fixed : ∀ g, (σ g).rTensor M x = x) :
    ∃ y : M, (1:S) ⊗ₜ[R] y = x := by
  classical
  let E := ((TensorProduct.assoc R S S M).symm.trans
    (TensorProduct.congr e (LinearEquiv.refl R M))).trans
      (TensorProduct.piLeft R M (fun _ : G => S))
  have first (z : S ⊗[R] M) (g : G) : E ((1:S) ⊗ₜ[R] z) g = (σ g).rTensor M z := by
    induction z using TensorProduct.inductionOn with
    | tmul a m => simp [E,graphs]
    | add a b ha hb => rw [tmul_add,map_add,Pi.add_apply,ha,hb,map_add]
  have second (z : S ⊗[R] M) (g : G) :
      E ((TensorProduct.mk R S M 1).lTensor S z) g = z := by
    induction z using TensorProduct.inductionOn with
    | tmul a m => simp [E,graphs,one]
    | add a b ha hb => rw [map_add,map_add,Pi.add_apply,ha,hb]
  apply section_equalizer
  apply E.injective
  funext g
  rw [first,second,fixed]

end
end ACSP.Inversion.ProjectivePair.Cech
