import ACSP.IwahoriCell
import ACSP.IntegralGL

/-! # An explicit vector in the unnormalized principal series

The open orbit gives an invariant function with value one at the
identity and value zero at the transposition. -/
namespace ACSP.LocalGroups.Steinberg
open IsUltrametricDist Matrix Topology Filter ClassSet Picard
noncomputable section
variable {K : Type} [NormedField K] [IsUltrametricDist K]
local notation "G" => GL (Fin 2) K
local notation "det₂" => GeneralLinearGroup.det
variable (χ : Kˣ →* ℂˣ)

def inducing : (Fin 2 → Kˣ) →* ℂˣ := χ.comp {
  toFun t := t 0 * t 1
  map_one' := one_mul _
  map_mul' := fun _ _ => mul_mul_mul_comm _ _ _ _ }

def testVector (g : G) : ℂ := by
  classical
  exact if cell g then (χ (det₂ g)).val else 0

theorem testVector_right (g k : G) (small : lowerSmall k) (unit : χ (det₂ k) = 1) :
    testVector χ (g*k) = testVector χ g := by
  classical
  simp [testVector,cell_right g k small,map_mul,unit]

variable {O : Subring K} (op : IsOpen (O : Set K))
    (triv : ∀ k, integralGL O k → χ (det₂ k) = 1)

include op triv in
theorem testVector_mem :
    testVector χ ∈ Picard.Principal.space (upperOnes (Fin 2) K) diagGL (inducing χ) := by
  constructor
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have t : Tendsto (fun y : G => x⁻¹ * y) (𝓝 x) (𝓝 1) := by
      have h : Continuous (fun y : G => x⁻¹ * y) := continuous_const.mul continuous_id
      simpa only [inv_mul_cancel] using h.tendsto x
    have near : ∀ᶠ k : G in 𝓝 1, integralGL O k := by
      filter_upwards [(fullGL op).isOpen.mem_nhds (fullGL op).one_mem] with k h
      exact integralGL.iff_units.mpr h
    filter_upwards [t.eventually lowerSmall_near,t.eventually near] with y small full
    funext g
    change testVector χ (g*y) = testVector χ (g*x)
    simpa only [mul_assoc,mul_inv_cancel_left] using
      testVector_right χ (g*x) (x⁻¹*y) small (triv _ full)
  intro u hu t g
  have uz : u.val 1 0 = 0 := hu.1 (by decide : (0:Fin 2) < 1)
  have zero : (u * diagGL t).val 1 0 = 0 := by
    rw [Units.val_mul,diagGL_val,mul_diagonal,uz,zero_mul]
  have nz : (u * diagGL t).val 1 1 ≠ 0 := by
    rw [Units.val_mul,diagGL_val,mul_diagonal,hu.2,one_mul]
    exact (t 1).ne_zero
  have dt : det₂ (u * diagGL t) = t 0 * t 1 := by
    apply Units.ext
    rw [GeneralLinearGroup.val_det_apply,det_fin_two,zero,mul_zero,sub_zero,
      Units.val_mul,diagGL_val,mul_diagonal,mul_diagonal,hu.2,hu.2,one_mul,one_mul]
    rfl
  classical
  simp only [testVector,cell_left g _ zero nz,map_mul det₂ (u * diagGL t) g,dt,
    map_mul χ (t 0 * t 1) (det₂ g),Units.val_mul]
  split <;> first | rfl | exact (mul_zero _).symm

omit [IsUltrametricDist K] in
theorem testVector_not_line : ¬ ∃ c : ℂ, ∀ g, testVector χ g = (χ (det₂ g)).val * c := by
  rintro ⟨c,h⟩
  have e := h 1
  have on : cell (1:G) := by simp [cell]
  simp [testVector,on] at e
  let w : G := ⟨!![0,1;1,0],!![0,1;1,0],by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,one_apply],by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,one_apply]⟩
  have off : ¬ cell w := by
    change ¬ ‖(1 : K)‖ < ‖(0 : K)‖
    simp
  have z := h w
  simp only [testVector,off,↓reduceIte,← e,mul_one] at z
  exact (χ (det₂ w)).ne_zero z.symm

end
end ACSP.LocalGroups.Steinberg
