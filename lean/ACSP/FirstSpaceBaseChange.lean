import ACSP.FirstSpaceSemilinear
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-! # The canonical base change map for first cohomology

Its bijectivity is the usual flat base change input over a field.
The map itself is defined by pullback followed by multiplication. -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules TensorProduct
noncomputable section
variable {k : Type} [Field k] [CharP k 2]
set_option maxHeartbeats 900000

namespace FirstSpace
variable {C D E : FirstSpace k}
    {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
variable {V : Type} [AddCommGroup V] [Module k V]
    {j : V ≃ₗ[k] C.H1}

namespace Coefficients
variable (P : Coefficients D A) (π : Map C D) (j : V ≃ₗ[k] C.H1)

def comparison : A ⊗[k] V →ₗ[k] D.H1 :=
  TensorProduct.lift
    { toFun := fun a => (P.action a).comp (π.pull.comp j.toLinearMap)
      map_add' := by
        intro a b
        ext x
        simp only [map_add,LinearMap.comp_apply,LinearMap.add_apply]
      map_smul' := by
        intro t a
        ext x
        rw [Algebra.smul_def,map_mul]
        exact P.constant t (P.action a (π.pull (j x))) }

theorem comparison_tmul (a : A) (v : V) :
    P.comparison π j (a ⊗ₜ[k] v) = P.action a (π.pull (j v)) := rfl

theorem comparison_one (v : V) :
    P.comparison π j (1 ⊗ₜ[k] v) = π.pull (j v) := by
  rw [comparison_tmul,map_one]
  rfl

theorem comparison_smul (a : A) (x : A ⊗[k] V) :
    P.comparison π j (a • x) = P.action a (P.comparison π j x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [smul_add,map_add,hx,hy,map_add,map_add]
  | tmul b v =>
    rw [smul_tmul',smul_eq_mul,comparison_tmul,comparison_tmul,map_mul]
    rfl

theorem comparison_natural (Q : Coefficients E B) (ρ : Map C E)
    (i : A →ₐ[k] B) (u : Map D E) (over : u.overRing P Q i)
    (triangle : Map.composite π u ρ) (x : A ⊗[k] V) :
    u.pull (P.comparison π j x) = Q.comparison ρ j (i.toLinearMap.rTensor V x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul a v =>
    rw [comparison_tmul,u.semilinear P Q i over,Map.pull_composite triangle,
      LinearMap.rTensor_tmul,comparison_tmul]
    rfl

end Coefficients

structure BaseChange (j : V ≃ₗ[k] C.H1) (A : Type) [CommRing A] [Algebra k A] where
  space : FirstSpace k
  P : Coefficients space A
  π : Map C space
  bijective : Function.Bijective (P.comparison π j)

namespace BaseChange
variable (U : BaseChange j A)

def identify : A ⊗[k] V ≃ₗ[k] U.space.H1 :=
  LinearEquiv.ofBijective _ U.bijective

theorem identify_smul (a : A) (v : A ⊗[k] V) :
    U.identify (a • v) = U.P.action a (U.identify v) :=
  U.P.comparison_smul U.π j a v

end BaseChange
end FirstSpace
end
end ACSP.Inversion.ProjectivePair.Cech
