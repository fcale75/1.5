import ACSP.TensorEvaluation
import ACSP.MultipleSections
import ACSP.InversionInterchange

/-! # Restricting the first-factor inversion on a Künneth tensor -/
namespace ACSP.Arithmetic.HamiltonSplit.LocalFunctions
noncomputable section
open TensorProduct Module
variable {k X W Z : Type} [Field k] [AddCommGroup X] [AddCommGroup W] [Module k W]
    [AddCommGroup Z] [Module k Z] (D : FirstBundle k X)
    (e : D.Y ⊗[k] W ≃ₗ[k] Z)

namespace FirstBundle

def fibers : Z →ₗ[k] (X → W) :=
  (D.functions.tensorValues D.M W).comp e.symm.toLinearMap

theorem fibers_injective : Function.Injective (D.fibers e) :=
  (D.functions.tensorValues_injective D.M W).comp e.symm.injective

theorem fibers_product (y : D.Y) (w : W) (x : X) :
    D.fibers e (e (y ⊗ₜ[k] w)) x = y.val x • w := by
  simp only [fibers,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,
    tensorValues_tmul]

theorem fibers_contract (v : Z) (l : W →ₗ[k] k) :
    (fun x => l (D.fibers e v x)) ∈ D.functions.sections D.M := by
  obtain ⟨t,rfl⟩ := e.surjective v
  induction t using TensorProduct.inductionOn with
  | tmul y w =>
    convert (D.functions.sections D.M).smul_mem (l w) y.property using 1
    ext x
    simp [D.fibers_product,mul_comm]
  | add u v hu hv =>
    convert (D.functions.sections D.M).add_mem hu hv using 1
    ext x
    simp

theorem free_M (x : X) : ∃ y : D.Y, y.val x ≠ 0 := by
  have eq : multiple D.M 1 = D.M := by ext; simp [multiple]
  have h := D.free_multiple 1 x
  rwa [eq] at h

theorem fibers_regular [Nontrivial W] {c : X → kˣ}
    (act : ∀ v, ∃ u, ∀ x, D.fibers e u x = (c x).val • D.fibers e v (-x)) :
    D.functions.RegularChange (pullFrame D.M Neg.neg) D.M c := by
  obtain ⟨w,hw⟩ := exists_ne (0 : W)
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one k hw
  intro x
  obtain ⟨s,hs⟩ := D.free_M (-x)
  obtain ⟨u,hu⟩ := act (e (s ⊗ₜ[k] w))
  apply D.functions.cancel x _ _ (D.regular_inversion x _ (s.property (-x)))
    (mul_ne_zero (D.M (-x) (-x)).ne_zero hs)
  convert D.fibers_contract e u l x using 1
  ext y
  change (D.M (-x) (-y)).val * s.val (-y) *
    (D.M x y * c y / D.M (-x) (-y)).val = (D.M x y).val * l (D.fibers e u y)
  rw [hu,D.fibers_product,map_smul,map_smul,hl,smul_eq_mul,smul_eq_mul,mul_one,
    mul_right_comm,← Units.val_mul,mul_div_cancel,Units.val_mul,mul_assoc]

theorem negative_product {c : X → kˣ}
    (h : D.functions.RegularChange (pullFrame D.M Neg.neg) D.M c)
    (v : Z) (y : D.Y) (w : W)
    (act : ∀ x, D.fibers e v x = (c x).val • D.fibers e (e (y ⊗ₜ[k] w)) (-x)) :
    v = e (D.liftNegative h y ⊗ₜ[k] w) := by
  apply D.fibers_injective e
  funext x
  rw [act,D.fibers_product,D.fibers_product,← mul_smul]
  rfl

end FirstBundle
end
end ACSP.Arithmetic.HamiltonSplit.LocalFunctions
