import ACSP.JordanScalarExtension

/-! # Characterizing the diagonal using only the action on rational matrices -/
namespace ACSP.Cayley.Double
open Module Topology Hermitian Filter NumberField IsDedekindDomain Arithmetic
open scoped Matrix Matrix.Norms.Elementwise NumberField.AdeleRing
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
  LocalAlbert.group

variable {F V : Type} [Field F] [NumberField F] [NonAssocRing V] [Module F V] [StarRing V]
    [IsScalarTower F V V] [SMulCommClass F V V] [Nontrivial V] [FiniteDimensional F V]
    {M : Composition F V} {d : Fˣ} 
    {v : HeightOneSpectrum (𝓞 F)}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" => v.adicCompletion F
local notation "S" => (Composition.scalar M)
local notation "J" => space (weights d) S
local notation "Γ" => automorphisms (weights d) S
open scoped LocalAlbert

namespace JordanPlaces
open Arithmetic.AmbientPlane.LocalActions ACSP.Cayley.Double.Fiber
variable {I : Type} [Fintype I] [DecidableEq I]
    (T : ∀ v : HeightOneSpectrum (𝓞 F), Fiber M v)
    (nd : M.Nondegenerate) (b : Basis I F (space (weights d) M.scalar))
local notation "Idx" => Bool × I × I


open Kernel
open scoped Classical
local notation "L" => groups T nd b
local notation "δ" => Fiber.diagonal T nd b


local notation "A" => RealFiber.full M d
local notation "B" => productGroup F (fun x y : space (weights d) S => jordan x y)
local notation "allLoc" => MonoidHom.prod (Fiber.diagonal T nd b) (RealFiber.diagonal M d nd)
set_option maxHeartbeats 4000000

def rational (M : Composition F V) (d : Fˣ) :
    productGroup F (fun x y : space (weights d) M.scalar => jordan x y) ≃*
      automorphisms (weights d) M.scalar :=
  productEquiv _ (LinearEquiv.refl F _) (fun _ _ => rfl)

def extendsAction (f : B →* (L).H × A) : Prop :=
  (∀ (w : Pl) (g : B) (x : J),
    let E := (T w).e.mapSpace M.scalar (T w).starLaw (weight_val d w)
    ((f g).1 w).val (E x) = E (g.val x)) ∧
  (∀ (τ : F →+* ℝ) (g : B) (x : J),
    let U := RealFiber.completed M τ
    let E := U.e.mapSpace M.scalar U.starLaw (show τ d.val = (RealFiber.weight d τ).val from rfl)
    ((f g).2 τ).val (E x) = E (g.val x))

theorem diagonal_extends :
    extendsAction T nd b ((allLoc).comp (rational M d).toMonoidHom) := by
  constructor
  · intro w g x
    exact (T w).e.automorphism_apply M.scalar (T w).starLaw (weight_val d w)
      (T w).dim nd (rational M d g) x
  intro τ g x
  let U := RealFiber.completed M τ
  exact U.e.automorphism_apply M.scalar U.starLaw (show τ d.val = (RealFiber.weight d τ).val from rfl)
    U.dim nd (rational M d g) x

theorem diagonal_unique (f : B →* (L).H × A) (h : extendsAction T nd b f) :
    f = (allLoc).comp (rational M d).toMonoidHom := by
  apply MonoidHom.ext
  intro g
  apply Prod.ext
  · apply RestrictedProduct.ext
    intro w
    exact (T w).e.automorphism_unique M.scalar (T w).starLaw (weight_val d w)
      (T w).dim nd (rational M d g) ((f g).1 w) (h.1 w g)
  funext τ
  let U := RealFiber.completed M τ
  exact U.e.automorphism_unique M.scalar U.starLaw (show τ d.val = (RealFiber.weight d τ).val from rfl)
    U.dim nd (rational M d g) ((f g).2 τ) (h.2 τ g)

end JordanPlaces
end
end ACSP.Cayley.Double
