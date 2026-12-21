import ACSP.AlbertIntegerKernel
import ACSP.AlbertSeparation

/-! # Transfer the adelic order calculation to integer levels of the Albert group -/
namespace ACSP.Cayley.Double
open Module Topology Hermitian Filter NumberField IsDedekindDomain Arithmetic
open scoped Matrix Matrix.Norms.Elementwise NumberField.AdeleRing
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
  LocalAlbert.group

variable {F V : Type} [Field F] [NumberField F] [NonAssocRing V] [Module F V] [StarRing V]
    [IsScalarTower F V V] [SMulCommClass F V V] [Nontrivial V] [FiniteDimensional F V]
    {M : Composition F V} {d : Fˣ} {S : ScalarStar F V}
    {v : HeightOneSpectrum (𝓞 F)}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" => v.adicCompletion F
local notation "J" => space (weights d) S
local notation "Γ" => automorphisms (weights d) S
open scoped LocalAlbert

namespace Fiber
open Arithmetic.AmbientPlane.LocalActions
variable {I : Type} [Fintype I] [DecidableEq I]
    (T : ∀ v : HeightOneSpectrum (𝓞 F), Fiber M v)
    (nd : M.Nondegenerate) (b : Basis I F (space (weights d) S))
local notation "Idx" => Bool × I × I


open Levels Arithmetic.Principal
open scoped Classical
local notation "L" => groups T nd b
local notation "δ" => diagonal T nd b

local notation "U" => LocalGroups.Box.level (integralBox T nd b)
local notation "cp" => LocalGroups.Box.level_compact (integralBox T nd b)
local notation "A" => MatrixLevels.action (matrixLevels T nd b)

open Detection Kernel
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous

/-- Apply this with the adelic order calculation of `Arithmetic.albert_separated`. -/
theorem integer_order
    (order : ∀ (W : OpenSubgroup (L).H) (cw : IsCompact (W : Set (L).H)),
      Nonempty (Ab (congruence δ W cw).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence δ W cw).ker)) :
    Nonempty (Ab (Principal.projection A).ker ≃ₜ+ ZMod 2) ∧
      Finite (Ab (Principal.projection A).ker) := by
  rw [integer_kernel_eq]
  exact order U cp

end Fiber
end
end ACSP.Cayley.Double
