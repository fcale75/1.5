import ACSP.AlbertJordanDiagonal

/-! # Comparing restriction in degree two for the Jordan and square actions -/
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

def restrictionFormula : Prop :=
  ∃ f : B →* (L).H × A, extendsAction T nd b f ∧
    Nonempty (metaplecticKernel f ≃+ RootDual F)

theorem compareRestriction (f : B →* (L).H × A) (h : extendsAction T nd b f) :
    Nonempty (metaplecticKernel f ≃+ metaplecticKernel (allLoc)) := by
  let u := ContinuousMulEquiv.refl ((L).H × A)
  have sq (g : B) : u (f g) = (allLoc) (rational M d g) := by
    rw [diagonal_unique T nd b f h]
    rfl
  exact ⟨(metaEquiv f).symm.trans
    ((changeMeasurable (allLoc) f (rational M d) u sq).symm.trans (metaEquiv (allLoc)))⟩

theorem restriction_iff : restrictionFormula T nd b ↔
    Nonempty (metaplecticKernel (allLoc) ≃+ RootDual F) := by
  constructor
  · rintro ⟨f,h,⟨e⟩⟩
    obtain ⟨u⟩ := compareRestriction T nd b f h
    exact ⟨u.symm.trans e⟩
  rintro ⟨e⟩
  obtain ⟨u⟩ := compareRestriction T nd b _ (diagonal_extends T nd b)
  exact ⟨_,diagonal_extends T nd b,⟨u.trans e⟩⟩

end JordanPlaces
end
end ACSP.Cayley.Double
