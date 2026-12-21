import ACSP.PELDualKernel

/-! # The kernel over the dual numbers is the additive Lie algebra -/
namespace ACSP.Picard.Sim.PEL
open Matrix NegativeLines
open scoped ComplexConjugate Matrix
noncomputable section
local notation "ι" => Complex.I
open NumberField Hermitian.QuaternionModel Inversion.Index Module
open scoped TensorProduct
variable {F : Type} [Field F] [NumberField F]
    {a : F} [Fact (∀ r : F, r^2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local notation "δ" => (QuadraticAlgebra.omega : QuadraticAlgebra F a 0)
local instance : NumberField E := NumberField.of_module_finite F E
local notation "T" => ℝ ⊗[ℚ] (Fin 3 → QuadraticAlgebra F a 0)
variable (ha : ∀ ν : F →+* ℝ, ν a < 0) (d : Fin 3 → Fˣ)
open Geometric
local notation "B" => LinearMap.BilinForm.baseChange ℝ (pairing δ (diagonalForm a d))

variable {S : Type} [CommRing S] [Algebra ℚ S]
local notation "M" => S ⊗[ℚ] (Fin 3 → QuadraticAlgebra F a 0)

open scoped DualNumber
open TrivSqZeroExt
local notation "W" => (DualNumber S) ⊗[ℚ] (Fin 3 → QuadraticAlgebra F a 0)
local notation "q" => pairing δ (diagonalForm a d)
local notation "q₀" => LinearMap.BilinForm.baseChange S (pairing δ (diagonalForm a d))
local notation "G₁" => groupOver (DualNumber S) a d
local notation "action" => pelAction (DualNumber S) a d
local notation "red" => pushGroup d (fstHom ℚ S S) a
local notation "lie" => pelTangent (a := a) d S
local notation "ker₁" => MonoidHom.ker (pushGroup d (fstHom ℚ S S) a)

def differential (g : ker₁) : lie := ⟨_,derivative_mem d g.val g.property⟩

theorem differential_apply (g : ker₁) (x y : M) :
    ((action) g.val).2 (dualVector x y) = dualVector x (y + (differential d g).val x) :=
  firstOrderPart_apply _ ((reduction_iff d g.val).mp g.property) x y

theorem differential_injective : Function.Injective (differential (a := a) (S := S) d) := by
  intro g h e
  apply Subtype.ext
  apply pel_faithful
  intro v
  obtain ⟨x,y,rfl⟩ := dualVector_surj v
  rw [differential_apply,differential_apply,e]

theorem differential_surjective : Function.Surjective (differential (a := a) (S := S) d) := by
  intro X
  obtain ⟨c,g,hg⟩ := (dual_in_image d X.val).mp X.property
  have h : (red) g = 1 := by
    rw [reduction_iff]
    intro v
    obtain ⟨x,y,rfl⟩ := dualVector_surj v
    rw [hg]
    exact (congrArg vectorValue (firstOrderAut_apply X.val x y)).trans
      ((dualVector_value _ _).trans (dualVector_value _ _).symm)
  refine ⟨⟨g,h⟩,Subtype.ext ?_⟩
  change firstOrderPart ((action) g).2 = X.val
  rw [hg]
  exact firstOrderPart_aut _

theorem differential_mul (g h : ker₁) :
    differential d (g*h) = differential d g + differential d h := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  have e := differential_apply d (g*h) x 0
  rw [Subgroup.coe_mul,map_mul,Prod.snd_mul,LinearEquiv.mul_apply,differential_apply,
    differential_apply,zero_add,zero_add,dualVector_eq] at e
  exact e.2.symm.trans (add_comm _ _)

def tangentEquiv : (ker₁) ≃* Multiplicative (lie) where
  toEquiv := (Equiv.ofBijective (differential d)
    ⟨differential_injective d,differential_surjective d⟩).trans Multiplicative.ofAdd
  map_mul' g h := congrArg Multiplicative.ofAdd (differential_mul d g h)

end
end ACSP.Picard.Sim.PEL

