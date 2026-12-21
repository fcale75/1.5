import ACSP.PELBallUniformization
import ACSP.ArtinDoubleQuotient
import ACSP.QuadraticCM

/-! # The surface input on a single explicit double quotient

Any choice of coordinates on the ball suffices. Conversely the original
two comparison results give Artin comparison on this particular quotient,
after intersecting the two level bounds. -/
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

def compared (centres : PELSpectrum F) : Prop :=
  ∃ A : ∀ (ℓ : ℕ) [Fact ℓ.Prime], PrimeCohomology (G) ℓ,
    (∀ (ℓ : ℕ) [Fact ℓ.Prime], Nonempty (ArtinComparison b.tower (A ℓ))) ∧
    PELGeometricVanishing a σ c centres A

theorem surface (h : b.compared centres) : PELGeometricSurface a σ c centres :=
  ⟨b.tower,b.law,b.uniformization,h⟩

theorem compared_iff (hc : σ c.val < 0) (oc : ∀ ν : F →+* ℝ, ν ≠ σ → 0 < ν c.val) :
    b.compared centres ↔ PELGeometricSurface a σ c centres := by
  refine ⟨b.surface,?_⟩
  rintro ⟨T,law,u,A,cmp,van⟩
  let d : Fin 3 → Fˣ := ![c,1,1]
  have neg : σ (d 0).val < 0 := hc
  have pos (i : Fin 3) (ne : i ≠ 0) : 0 < σ (d i).val := by
    fin_cases i
    · exact (ne rfl).elim
    · simp [d]
    · simp [d]
  have other (ν : F →+* ℝ) (n : ν ≠ σ) (i : Fin 3) : 0 < ν (d i).val := by
    fin_cases i <;> simp [d,oc ν n]
  have ha := b.negative
  obtain ⟨L⟩ := (real_isometry_orbit ha d σ neg pos other).1
  have hy := (realizes_class_iff ha d σ neg pos other L b.ball).mpr (b.realizes other)
  have : ContractibleSpace b.ball.D := Ball.negative_contractible
  obtain ⟨chart⟩ := u ha (quadratic_cm ha) neg pos other (diagonal_polarized ha d σ)
    (Sim.Geometric.pel_functor d) (Sim.Geometric.reduced_simple d a)
    (Sim.Geometric.simple_geometric d a) L (hodge_conditions ha d σ neg pos other L)
    (positive_dimension ha d L σ neg pos other) b.ball hy
  refine ⟨A,?_,van⟩
  intro ℓ hl
  have : IsTopologicalGroup (G) := adelic_group_topological a d
  exact ⟨(cmp ℓ).some.onQuotient chart⟩

theorem independent (b' : BallCoordinates a σ c) (hc : σ c.val < 0)
    (oc : ∀ ν : F →+* ℝ, ν ≠ σ → 0 < ν c.val) :
    b.compared centres ↔ b'.compared centres :=
  (b.compared_iff hc oc).trans (b'.compared_iff hc oc).symm

end BallCoordinates
end
end ACSP.Picard
