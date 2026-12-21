import ACSP.PELShimuraCriteria

/-! # The real conjugacy class with the rational action -/
namespace ACSP.Picard.Sim.PEL
open Matrix NegativeLines
open scoped ComplexConjugate Matrix
noncomputable section
local notation "ι" => Complex.I
open NumberField Hermitian.QuaternionModel Inversion.Index Module
open scoped TensorProduct
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {a : F} [Fact (∀ r : F, r^2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local notation "δ" => (QuadraticAlgebra.omega : QuadraticAlgebra F a 0)
local instance : NumberField E := NumberField.of_module_finite F E
local notation "T" => ℝ ⊗[ℚ] (Fin 3 → QuadraticAlgebra F a 0)
local instance : TopologicalSpace (T) := moduleTopology ℝ (T)
local instance : IsModuleTopology ℝ (T) := ⟨rfl⟩
variable (ha : ∀ ν : F →+* ℝ, ν a < 0) (d : Fin 3 → Fˣ)
open Geometric
local notation "B" => LinearMap.BilinForm.baseChange ℝ (pairing δ (diagonalForm a d))

open QuasiSplit
variable (σ : F →+* ℝ) (neg : σ (d 0).val < 0) (pos : ∀ i, i ≠ 0 → 0 < σ (d i).val)
    (other : ∀ ν : F →+* ℝ, ν ≠ σ → ∀ i, 0 < ν (d i).val)
variable (L : RealStructures a d)

local notation "G" => GU (diagonalForm a d)

variable {Y : Domain (GU (diagonalForm a d))}

def classDomain (e : Y.D ≃ₜ ↥(realClass d L)) : Domain (G) := by
  let _ : T2Space ↥(realClass d L) := e.t2Space
  let _ : PathConnectedSpace ↥(realClass d L) := e.pathConnectedSpace
  let _ : LocallyCompactSpace ↥(realClass d L) := e.symm.isClosedEmbedding.locallyCompactSpace
  let _ : MulAction (G) ↥(realClass d L) := e.symm.toEquiv.mulAction (G)
  let _ : ContinuousConstSMul (G) ↥(realClass d L) :=
    ⟨fun g => e.continuous.comp ((continuous_const_smul g).comp e.symm.continuous)⟩
  exact { D := ↥(realClass d L) }

omit [IsTotallyReal F] in
theorem classDomain_realizes (e : Y.D ≃ₜ ↥(realClass d L))
    (act : ∀ (g : G) (y : Y.D) z x,
      (e (g • y)).val z (realOperator d g x) = realOperator d g ((e y).val z x)) :
    RealizesClass d L (classDomain d L (Y := Y) e) := by
  refine ⟨Homeomorph.refl ↥(realClass d L),?_⟩
  intro g y z x
  change ↥(realClass d L) at y
  change (e (g • e.symm y)).val z (realOperator d g x) = realOperator d g (y.val z x)
  rw [act,e.apply_symm_apply]

include ha neg pos other in
theorem classDomain_exists : ∃ D : Domain (G), RealizesClass d L D := by
  obtain ⟨φ,u,hp⟩ := positive_extension ha σ
  obtain ⟨R,hr⟩ := complex_basis (fun i => σ (d i).val) neg pos
  have eq : pullForm R (witt (1:ℂ)) = φ.mapMatrix (diagonalForm a d) :=
    hr.trans (form_at u d).symm
  let Y := polarizedDomain φ (conjugate_quadratic ha φ) eq
  obtain ⟨e,act⟩ := (realizes_class_iff ha d σ neg pos other L Y).mpr
    (realizes_polarized ha d σ other φ u hp eq)
  exact ⟨classDomain d L (Y := Y) e,classDomain_realizes d L (Y := Y) e act⟩

end
end ACSP.Picard.Sim.PEL

