import ACSP.AlbertIntegerLevels

/-! # The congruence kernel for integer reductions of Albert automorphisms -/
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
local notation "Δ" => lattice (diagonal T nd b) (LocalGroups.Box.level (integralBox T nd b))
local notation "m₀" => MonoidHom.comp (rationalMatrix b) (Subgroup.subtype
  (lattice (diagonal T nd b) (LocalGroups.Box.level (integralBox T nd b))))

local notation "cp" => LocalGroups.Box.level_compact (integralBox T nd b)
local notation "A" => MatrixLevels.action (matrixLevels T nd b)

theorem faithful_integer_action : Function.Injective A :=
  integerAction_injective m₀ (matrixLevels T nd b).rational_integral
    ((rational_injective b).comp Subtype.val_injective)

theorem integer_kernel_eq :
    (Principal.projection A).ker = (congruence δ U cp).ker :=
  (projection_kernel A).trans ((matrixLevels T nd b).kernel_eq (congruence δ U cp)
    (congruence_continuous δ U cp) (congruence_apply δ U cp))

theorem integer_completion (dense : DenseRange δ) :
    ∃ e : Principal.inverseLimit A ≃ₜ* (U).toSubgroup,
      ∀ x, e (Principal.projection A x) = congruence δ U cp x :=
  (matrixLevels T nd b).completion (congruence δ U cp)
    (congruence_continuous δ U cp) (congruence_apply δ U cp) (dense_atLevel dense (U).isOpen)

theorem integer_kernel (dense : DenseRange δ) (W : OpenSubgroup (L).H)
    (cw : IsCompact (W : Set (L).H)) :
    Nonempty ((Principal.projection A).ker ≃ₜ* (congruence δ W cw).ker) := by
  rw [integer_kernel_eq]
  exact kernel_at_levels δ U W cp cw dense

end Fiber
end
end ACSP.Cayley.Double
