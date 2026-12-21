import ACSP.SmallProductVanishing
import ACSP.TheoremBGeometric

/-! # The ordinary degree-one application of Hamann–Lee at small product levels -/
namespace ACSP.Picard
open NumberField Auxiliary Matrix Hermitian.QuaternionModel QuasiSplit NegativeLines
open scoped Matrix
noncomputable section
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (a : F) [Fact (∀ r : F, r^2 ≠ a + 0*r)] (σ : F →+* ℝ)
local notation "E" => QuadraticAlgebra F a 0
local notation "ι" => algebraMap F (QuadraticAlgebra F a 0)
attribute [local instance] picardModelField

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

def ordinaryOnModels (centres : GeometricActions F) (T : SchemeTower (G)) : Prop :=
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
    (T.prime ℓ s).smallProducts (pelAdelicSplit naturalAdelicBase d t st φ) (centres ℓ t large ne)

/-- The uniformization and vanishing theorems must refer to the same
finite-level varieties. We use the natural right action on complex points. -/
def ordinaryModels (centres : GeometricActions F) : Prop :=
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
        ordinaryOnModels a c centres algebraic.tower


variable {a σ c} {centres : GeometricActions F}

omit [IsTotallyReal F] in
theorem ordinaryModels.models (h : ordinaryModels a σ c centres) :
    geometricModels a σ c centres := by
  intro neg cm sig₀ sig₁ other pol pel red simple L hodge rank
  obtain ⟨Y,domain,X,alg,van⟩ := h neg cm sig₀ sig₁ other pol pel red simple L hodge rank
  refine ⟨Y,domain,X,alg,?_⟩
  intro ℓ _ small
  obtain ⟨b,v⟩ := van ℓ small
  refine ⟨b,?_⟩
  intro t _ hb large ne st τ ext cov split basis model φ integral
  exact (v t hb large ne st τ ext cov split basis model φ integral).away

end
end ACSP.Picard
