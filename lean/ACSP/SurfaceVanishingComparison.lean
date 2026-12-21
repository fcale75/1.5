import ACSP.PicardIdealComparison
import ACSP.HeckeIdealSeparation
import ACSP.WildBettiSurface
import ACSP.LocalizedShimura

/-! # Two formulations of the surface hypothesis in Theorem B

The implication from spectral to Hecke localization is unconditional.
Finite class number and finite generation at one level suffice to reverse
it, even over an algebraic closure of the coefficient field. -/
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



open Sim Shear
variable {a σ} {c : Fˣ}

omit [IsTotallyReal F] in
theorem WildBettiSurface.ideals (h : WildBettiSurface a σ c) :
    HeckeIdealSurface a σ c := by
  intro ha cm neg pos other pol pel reduced simple L hd dim Y hY ℓ hl
  obtain ⟨b,hb⟩ := h ha cm neg pos other pol pel reduced simple L hd dim Y hY ℓ
  refine ⟨b,?_⟩
  intro t ht gt large ne st τ ex cov split self integral
  obtain ⟨P,van⟩ := hb t gt large ne st τ ex cov split self integral
  exact ⟨P,Sim.Away.Quadratic.ideals_of_wild t _ van⟩

set_option maxHeartbeats 3500000 in
theorem surface_vanishing_iff (arith : IntegralArithmetic a c) :
    WildBettiSurface a σ c ↔ HeckeIdealSurface a σ c := by
  refine ⟨WildBettiSurface.ideals,fun h => ?_⟩
  let d : Fin 3 → Fˣ := ![c,1,1]
  intro ha cm neg pos other pol pel reduced simple L hd dim Y hY ℓ hl
  have hy := (realizes_class_iff ha d σ neg pos other L Y).mp hY
  obtain ⟨b,hb⟩ := h ha cm neg pos other pol pel reduced simple L hd dim Y hY ℓ
  refine ⟨b,?_⟩
  intro t ht gt large ne st τ ex cov split self integral
  obtain ⟨P,van⟩ := hb t gt large ne st τ ex cov split self integral
  refine ⟨P,?_⟩
  have hf := st.subfield (IsScalarTower.toAlgHom ℚ F E)
  have : Nonempty (F →ₐ[ℚ] ℚ_[t]) := Fintype.card_pos_iff.mp
    (by rw [hf.count]; exact Module.finrank_pos)
  obtain ⟨φ,u,hp⟩ := positive_extension ha σ
  obtain ⟨R,hr⟩ := complex_basis (fun i => σ (d i).val) neg pos
  have eq : Sim.pullForm R (witt (1:ℂ)) = φ.mapMatrix (diagonalForm a d) :=
    hr.trans (form_at u d).symm
  obtain ⟨f,hf⟩ := Realizes.equivariant d hy (realizes_polarized ha d σ other φ u hp eq)
  let e := f.trans (toBall φ (conjugate_quadratic ha φ) eq)
  have act (g : GU (diagonalForm a d)) (x : Y.D) : e (g • x) = g • e x := by
    rw [show e (g • x) = toBall φ (conjugate_quadratic ha φ) eq (f (g • x)) from rfl,
      hf,toBall_act]
    rfl
  have ctr : ContractibleSpace Y.D := e.contractibleSpace_iff.mpr Ball.negative_contractible
  have bounds := transfer_bounds (Y := Y) (Y' := domainAt φ (conjugate_quadratic ha φ) eq)
    e act (all_bounds ha u eq other)
  have fin := Sim.Away.Quadratic.classNumber.arithmetic t
    (A := GeneralLinearGroup.map (algebraMap F E) (gramMatrix d)) ha cov arith.generators
    (arith.classes t large st τ ex cov (Sim.Geometric.integral_tower d st τ ex))
  exact (Sim.Away.Quadratic.wild_iff_ideals t
    (A := GeneralLinearGroup.map (algebraMap F E) (gramMatrix d)) (ZMod ℓ) Y ctr bounds cov
    fin P).mpr van

end
end ACSP.Picard
