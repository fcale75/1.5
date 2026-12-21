import ACSP.PicardTowerShifts
import ACSP.PELEtaleTower

/-! # From the Hodge conjugacy class to the ball used for restriction

The algebraic models use a single realization of the Hodge class.
Their definition does not mention a Witt basis, singular cohomology,
or a choice of comparison with étale cohomology. -/
namespace ACSP.Picard
open NumberField Auxiliary Matrix Hermitian.QuaternionModel QuasiSplit NegativeLines
open scoped Matrix
noncomputable section
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (a : F) [Fact (∀ r : F, r^2 ≠ a + 0*r)] (σ : F →+* ℝ)
local notation "E" => QuadraticAlgebra F a 0
local notation "ι" => algebraMap F (QuadraticAlgebra F a 0)
local instance picardModelField : NumberField E := NumberField.of_module_finite F E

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

open ComplexGeometry
attribute [local instance] adelic_group_topological
set_option maxHeartbeats 4500000

def vanishingOnModels (centres : PELSpectrum F) (T : SchemeTower (G)) : Prop :=
  let d : Fin 3 → Fˣ := ![c,1,1]
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (s : ∀ K, Small.{0} (Etale.group ℓ 1 (T.space K).left)),
    ∃ b : ℕ,
    ∀ (t : ℕ) [Fact t.Prime], b < t → ∀ large : 3 < t, ∀ ne : ℓ ≠ t, ∀ st : SplitAt E t,
    ∀ (τ : (F →ₐ[ℚ] ℚ_[t]) → E →+* ℚ_[t]),
    (∀ i (x : F), τ i (algebraMap F E x) = i x) →
    Sim.Covers τ → Sim.Geometric.SplitFunctor d τ →
    Sim.Geometric.HasSelfDualBasis a d t →
    Sim.Geometric.GlobalIntegralModel d st →
    ∀ (φ : Sim.Geometric.groupOver ℚ_[t] a d ≃ₜ* Sim.GroupAt ℚ_[t] (F →ₐ[ℚ] ℚ_[t])),
    Sim.Geometric.IntegralSplitting d st τ φ →
    (T.prime ℓ s).vanishing (pelAdelicSplit naturalAdelicBase d t st φ) (centres ℓ t large ne)

/-- The uniformization and vanishing theorems must refer to the same
finite-level varieties. We use the natural right action on complex points. -/
def classModels (centres : PELSpectrum F) : Prop :=
  let d : Fin 3 → Fˣ := ![c,1,1]
  (∀ ν : F →+* ℝ, ν a < 0) → IsCMField E →
    σ (d 0).val < 0 → (∀ i, i ≠ 0 → 0 < σ (d i).val) →
    (∀ ν : F →+* ℝ, ν ≠ σ → ∀ i, 0 < ν (d i).val) →
    Polarized (diagonalForm a d) →
    Sim.Geometric.PELFunctor a d →
    Sim.Geometric.ReducedSimple a d →
    Sim.Geometric.SimpleOver a d (AlgebraicClosure ℚ) →
    ∀ L : RealStructures a d, HodgeConditions d L →
    Module.finrank ℂ (positiveTangent d L) = 2 →
    ∃ Y : Domain (GU (diagonalForm a d)), RealizesClass d L Y ∧
      ∃ (X : LevelModels (pelRational d a) Y.D) (algebraic : X.Algebraic),
        vanishingOnModels a c centres algebraic.tower

variable {a σ c} {centres : PELSpectrum F}
namespace BallCoordinates

theorem model_tower (b : BallCoordinates a σ c) (hc : σ c.val < 0)
    (oc : ∀ ν : F →+* ℝ, ν ≠ σ → 0 < ν c.val) (models : classModels a σ c centres)
    (art : ∀ (ℓ : ℕ) [Fact ℓ.Prime], PrimeArtin ℓ) :
    ∃ T : b.AlgebraicTower, PELGeometricVanishing a σ c centres (T.groups art) := by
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
  obtain ⟨Y,hy,X,alg,van⟩ := models ha (quadratic_cm ha) neg pos other
    (diagonal_polarized ha d σ) (Sim.Geometric.pel_functor d)
    (Sim.Geometric.reduced_simple d a) (Sim.Geometric.simple_geometric d a) L
    (hodge_conditions ha d σ neg pos other L) (positive_dimension ha d L σ neg pos other)
  have realY := (realizes_class_iff ha d σ neg pos other L Y).mp hy
  obtain ⟨e,act⟩ := Realizes.equivariant d (b.realizes other) realY
  refine ⟨⟨alg.tower,alg.uniformization.reparametrize e act⟩,?_⟩
  intro _ _ _ _ _ _ _ _ _ _ _ _ ℓ inst
  exact van ℓ (alg.tower.small (art ℓ))

end BallCoordinates
end
end ACSP.Picard
