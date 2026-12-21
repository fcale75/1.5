import ACSP.SchemeTowerCohomology
import ACSP.PELBallComparison

/-! # The Picard surface input on the big étale site -/
namespace ACSP.Picard
open NumberField Auxiliary Matrix Hermitian.QuaternionModel QuasiSplit NegativeLines
open scoped Matrix
noncomputable section
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (a : F) [Fact (∀ r : F, r^2 ≠ a + 0*r)] (σ : F →+* ℝ)
local notation "E" => QuadraticAlgebra F a 0
local notation "ι" => algebraMap F (QuadraticAlgebra F a 0)
local instance : NumberField E := NumberField.of_module_finite F E

open Sim.PEL
open scoped Sim.Geometric

open Sim.Away.Quadratic Topology

open scoped NumberField.AdeleRing
open Sim.Ball.DoubleCosets
variable (c : Fˣ)
local notation "G" => Sim.Geometric.groupOver 𝔸ᶠ[ℚ] a ![c,1,1]


open Sim Shear
local notation "d₀" => (![c,1,1] : Fin 3 → Fˣ)
local notation "δ" => (QuadraticAlgebra.omega : QuadraticAlgebra F a 0)
local notation "J" => GU (diagonalForm a d₀)
set_option maxHeartbeats 3400000

variable {a σ c} {centres : PELSpectrum F}

namespace BallCoordinates
variable (b : BallCoordinates a σ c)


open ComplexGeometry
attribute [local instance] adelic_group_topological

/-- The schemes at every level and the uniformization of their complex
points at sufficiently small levels. The shifts are morphisms over ℂ. -/
structure AlgebraicTower where
  schemes : SchemeTower (G)
  chart : Uniformizes schemes.betti (pelRational d₀ a) b.ball.D

namespace AlgebraicTower
variable {b} (T : b.AlgebraicTower) (art : ∀ (ℓ : ℕ) [Fact ℓ.Prime], PrimeArtin ℓ)

/-- The prime-field tower comes from the degree-one étale groups and their
actual pullbacks. Finiteness merely lets us use small vector spaces. -/
def groups (art : ∀ (ℓ : ℕ) [Fact ℓ.Prime], PrimeArtin ℓ)
    (ℓ : ℕ) [Fact ℓ.Prime] : PrimeCohomology (G) ℓ :=
  T.schemes.prime ℓ (T.schemes.small (art ℓ))

def artin (ℓ : ℕ) [Fact ℓ.Prime] : ArtinComparison b.tower (T.groups art ℓ) :=
  (T.schemes.compare (art ℓ) (T.schemes.small (art ℓ))).onQuotient T.chart

theorem compared (van : PELGeometricVanishing a σ c centres (T.groups art)) :
    b.compared centres :=
  ⟨T.groups art,fun ℓ _ => ⟨T.artin art ℓ⟩,van⟩

end AlgebraicTower
end BallCoordinates
end
end ACSP.Picard
