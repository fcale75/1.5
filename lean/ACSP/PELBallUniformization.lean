import ACSP.AdelicDomainChange
import ACSP.PELAdelicGroupTopology

/-! # One negative-line ball gives all complex uniformizations needed in Theorem B -/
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

structure BallCoordinates where
  negative : ∀ ν : F →+* ℝ, ν a < 0
  φ : E →+* ℂ
  over : extendsReal φ σ
  positive : 0 < (φ δ).im
  R : GL (Fin 3) ℂ
  basis : pullForm R (witt (1:ℂ)) = φ.mapMatrix (diagonalForm a d₀)

variable {a σ c}

theorem BallCoordinates.exists_of_signs (ha : ∀ ν : F →+* ℝ, ν a < 0)
    (neg : σ c.val < 0) : Nonempty (BallCoordinates a σ c) := by
  obtain ⟨φ,u,hp⟩ := positive_extension ha σ
  have pos : ∀ i : Fin 3, i ≠ 0 → 0 < σ ((d₀) i).val := by
    intro i hi
    fin_cases i <;> simp_all
  obtain ⟨R,hr⟩ := complex_basis (fun i => σ ((d₀) i).val) neg pos
  exact ⟨⟨ha,φ,u,hp,R,hr.trans (form_at u d₀).symm⟩⟩

namespace BallCoordinates
variable (b : BallCoordinates a σ c)

abbrev ball : Domain (J) := domainAt b.φ (conjugate_quadratic b.negative b.φ) b.basis

open scoped TensorProduct
local instance : TopologicalSpace (ℝ ⊗[ℚ] (Fin 3 → E)) :=
  moduleTopology ℝ (ℝ ⊗[ℚ] (Fin 3 → E))

theorem realizes (other : ∀ ν : F →+* ℝ, ν ≠ σ → ∀ i, 0 < ν ((d₀) i).val) :
    Realizes d₀ b.ball := by
  obtain ⟨e,act⟩ := realizes_polarized b.negative d₀ σ other b.φ b.over b.positive b.basis
  let t := toBall b.φ (conjugate_quadratic b.negative b.φ) b.basis
  refine ⟨t.symm.trans e,?_⟩
  intro g y x
  have eq : t.symm (g • y) = g • t.symm y := by
    apply t.injective
    exact (t.apply_symm_apply _).trans ((toBall_act b.φ (conjugate_quadratic b.negative b.φ) b.basis g (t.symm y)).trans (congrArg (g • ·) (t.apply_symm_apply y))).symm
  rw [Homeomorph.trans_apply,eq,Homeomorph.trans_apply,act]

attribute [local instance] adelic_group_topological

def tower : BettiTower (G) := analyticTower (pelRational d₀ a) b.ball.D

theorem law : b.tower.functorial := analyticTower_functorial _ _

theorem uniformization : PELUniformization a σ c b.tower := by
  intro ha cm neg pos other pol pel red simple L hod dim Y hy ctr
  have r := (realizes_class_iff ha d₀ σ neg pos other L Y).mp hy
  obtain ⟨e,act⟩ := Realizes.equivariant d₀ r (b.realizes other)
  exact ⟨(analyticUniformization (pelRational d₀ a) b.ball.D).reparametrize e act⟩

end BallCoordinates
end
end ACSP.Picard
