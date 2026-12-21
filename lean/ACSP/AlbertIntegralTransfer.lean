import ACSP.AlbertIntegerKernel
import ACSP.AlbertOneNormalPlace

/-! # Passing from the compact integral level to ordinary integer reductions -/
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


open Levels Arithmetic.Principal Kernel Detection
open scoped Classical
local notation "L" => groups T nd b
local notation "δ" => diagonal T nd b

local notation "U" => LocalGroups.Box.level (integralBox T nd b)
local notation "Δ" => lattice (diagonal T nd b) (LocalGroups.Box.level (integralBox T nd b))
local notation "m₀" => MonoidHom.comp (rationalMatrix b) (Subgroup.subtype
  (lattice (diagonal T nd b) (LocalGroups.Box.level (integralBox T nd b))))

local notation "cp" => LocalGroups.Box.level_compact (integralBox T nd b)
local notation "A" => MatrixLevels.action (matrixLevels T nd b)


def integerConclusion (P Q : Prop) : Prop :=
  (P → Finite (Ab (Principal.projection A).ker)) ∧
    (Q → Nonempty (Ab (Principal.projection A).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (Principal.projection A).ker))

set_option maxHeartbeats 350000 in
theorem integer_transfer (P Q : Prop)
    (h : (P → Finite (Ab (congruence δ U cp).ker)) ∧
      (Q → Nonempty (Ab (congruence δ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence δ U cp).ker))) :
    integerConclusion T nd b P Q := by
  change (P → Finite (Ab (Principal.projection A).ker)) ∧
    (Q → Nonempty (Ab (Principal.projection A).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (Principal.projection A).ker))
  rw [integer_kernel_eq T nd b]
  exact h

end Fiber
end
end ACSP.Cayley.Double

