import ACSP.MonodromyLine
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! # Triangularizing a two-dimensional representation from commutator traces -/
namespace ACSP.TwoLines
open Matrix
open scoped Matrix commutatorElement
noncomputable section
variable {G k : Type} [Group G] [Field k] (ρ : G →* GL (Fin 2) k)

theorem upper_trace (h : ∀ g, (ρ g).val 1 0 = 0) :
    ∃ α β : G →* kˣ, ∀ g, (ρ g).val.trace = (α g).val + (β g).val := by
  let a : G →* k := {
    toFun g := (ρ g).val 0 0
    map_one' := by simp
    map_mul' g u := by simp [Matrix.mul_apply,Fin.sum_univ_two,h] }
  let b : G →* k := {
    toFun g := (ρ g).val 1 1
    map_one' := by simp
    map_mul' g u := by simp [Matrix.mul_apply,Fin.sum_univ_two,h] }
  exact ⟨a.toHomUnits,b.toHomUnits,fun g => trace_fin_two _⟩

theorem upper_one_element [IsAlgClosed k] (g : G) :
    ∃ B : GL (Fin 2) k, (basisChange ρ B g).val 1 0 = 0 := by
  obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue (toLin' (ρ g).val)
  obtain ⟨v,hv,nz⟩ := hc.exists_hasEigenvector
  have ev : (ρ g).val *ᵥ v = c • v := Module.End.mem_eigenspace_iff.mp hv
  have ext : ∃ D : GL (Fin 2) k, D.val.col 0 = v := by
    by_cases e : v 0 = 0
    · have ne : v 1 ≠ 0 := fun he => nz (by funext i; fin_cases i <;> assumption)
      refine ⟨GeneralLinearGroup.mkOfDetNeZero !![v 0,1;v 1,0]
        (by simpa [det_fin_two] using ne),?_⟩
      funext i
      fin_cases i <;> rfl
    refine ⟨GeneralLinearGroup.mkOfDetNeZero !![v 0,0;v 1,1]
      (by simpa [det_fin_two] using e),?_⟩
    funext i
    fin_cases i <;> rfl
  obtain ⟨D,hd⟩ := ext
  refine ⟨D⁻¹,?_⟩
  let x : Fin 2 → k := Pi.single 0 1
  have e : D.val *ᵥ x = v := (Matrix.mulVec_single_one D.val 0).trans hd
  have eq : (basisChange ρ D⁻¹ g).val *ᵥ x = c • x := by
    change (D⁻¹ * ρ g * (D⁻¹)⁻¹).val *ᵥ x = _
    rw [inv_inv,Units.val_mul,← mulVec_mulVec,e,Units.val_mul,← mulVec_mulVec,ev,
      mulVec_smul,← e,mulVec_mulVec,← Units.val_mul,inv_mul_cancel,Units.val_one,one_mulVec]
  rw [show x = Pi.single 0 (1:k) from rfl,Matrix.mulVec_single_one] at eq
  simpa [Matrix.col] using congrFun eq 1

theorem det_additive_commutator {g h : G} (t : (ρ ⁅g,h⁆).val.trace = 2) :
    ((ρ g).val * (ρ h).val - (ρ h).val * (ρ g).val).det = 0 := by
  have d : (ρ ⁅g,h⁆).val.det = 1 := by
    change (GeneralLinearGroup.det (ρ ⁅g,h⁆)).val = 1
    rw [map_commutatorElement,map_commutatorElement,
      commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)]
    rfl
  have z : ((ρ ⁅g,h⁆).val - 1).det = 0 := by
    rw [trace_fin_two] at t
    rw [det_fin_two] at d
    simp only [det_fin_two,Matrix.sub_apply,Matrix.one_apply,↓reduceIte,Fin.zero_ne_one,show (1 : Fin 2) ≠ 0 by decide]
    linear_combination d - t
  have eq : ⁅g,h⁆ * (h*g) = g*h := by rw [commutatorElement_def]; group
  have q := congrArg (fun a => (ρ a).val) eq
  simp only [map_mul,Units.val_mul] at q
  rw [← q,show (ρ ⁅g,h⁆).val * ((ρ h).val * (ρ g).val) - (ρ h).val * (ρ g).val =
      ((ρ ⁅g,h⁆).val - 1) * ((ρ h).val * (ρ g).val) by rw [sub_mul,Matrix.one_mul],
      det_mul,z,zero_mul]

end
end ACSP.TwoLines
