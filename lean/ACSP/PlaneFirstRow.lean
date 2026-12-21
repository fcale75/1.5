import ACSP.CliffordRows

/-! # Completing a nonisotropic vector to a similitude -/
namespace ACSP.Hermitian.QuaternionModel.PlaneClifford
open Matrix NumberField QuadraticForms
open scoped Matrix
noncomputable section
variable {F D : Type} [Field F] [DivisionRing D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D) {d : Fˣ}
local notation "ι" => algebraMap F D
local notation "L" => B.hermitian ![d,1]
local notation "G" => isom d.val D
local notation "e₀" => (Pi.single (0 : Fin 2) (1 : D))
local notation "e₁" => (Pi.single (1 : Fin 2) (1 : D))

theorem equal_diagonal (x : Dˣ) : Mult d.val (B.nrd x.val) (diag x.val x.val) := by
  unfold Mult
  ext i j
  rw [Matrix.smul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [gram,diag,Matrix.mul_apply,Fin.sum_univ_two,Algebra.smul_def,B.nrd_scalar]
  rw [← Algebra.commutes d.val,mul_assoc,Algebra.commutes]

omit [StarRing D] in
theorem unit_diagonal (x : Dˣ) : IsUnit (diag x.val x.val) := by
  have one : (diag (1:D) 1) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diag]
  exact ⟨⟨diag x.val x.val,diag x.inv x.inv,by rw [diag_mul,x.val_inv,one],
    by rw [diag_mul,x.inv_val,one]⟩,rfl⟩

theorem first_decomposition (w : Fin 2 → D) :
    ∃ (a : Dˣ) (v : F × D), e₀ ᵥ* (diag a.val a.val * H d.val v) = w := by
  have n := (map_ne_zero (ι)).mpr d.ne_zero
  obtain ⟨a,t,h⟩ : ∃ (a : Dˣ) (t : F), a.val * ι t = w 0 := by
    by_cases z : w 0 = 0
    · exact ⟨1,0,by rw [map_zero,mul_zero,z]⟩
    exact ⟨Units.mk0 _ z,1,by rw [map_one,mul_one]; rfl⟩
  refine ⟨a,(t,(ι d.val)⁻¹ * (a.inv * w 1)),?_⟩
  rw [single_one_vecMul]
  funext i
  fin_cases i <;> simp [diag,H,block,h,n,mul_assoc]

theorem first_row (w : Fin 2 → D) (nw : (L).h w w ≠ 0) :
    ∃ A : (Mat D)ˣ, Sim d.val A ∧ e₀ ᵥ* A.val = w := by
  obtain ⟨x,v,e⟩ := first_decomposition (d := d) w
  have h := (equal_diagonal B (d := d) x).mul (multiplier B v)
  have n : Q B d.val v ≠ 0 := by
    intro z
    have hh := change_pairing B h e₀ e₀
    rw [e,z,mul_zero,zero_smul] at hh
    exact nw hh
  obtain ⟨A,ha⟩ := (unit_diagonal x).mul (unit_block B n)
  exact ⟨A,⟨_,mul_ne_zero (B.nrd_ne_zero x) n,ha.symm ▸ h⟩,ha.symm ▸ e⟩

include B in
theorem fixes_diagonal {g : G} (fix : e₁ ᵥ* g.val.val = e₁) :
    ∃ u : D, u * star u = 1 ∧ g.val.val = diag u 1 := by
  have m : Mult d.val 1 g.val.val := g.property
  have pair := change_pairing B m e₀ e₁
  have len := change_pairing B m e₀ e₀
  rw [fix,one_smul,single_one_vecMul] at pair
  simp [hermitian,Fin.sum_univ_two] at pair
  rw [one_smul,single_one_vecMul] at len
  simp [hermitian,Fin.sum_univ_two,pair] at len
  rw [single_one_vecMul] at fix
  refine ⟨g.val.val 0 0,?_,?_⟩
  · apply mul_left_cancel₀ ((map_ne_zero (ι)).mpr d.ne_zero)
    rw [mul_one,← mul_assoc,Algebra.commutes]
    exact len
  ext i j
  fin_cases i
  · fin_cases j <;> simp [diag,pair]
  · have f : g.val.val 1 j = (e₁ : Fin 2 → D) j := congrFun fix j
    refine f.trans ?_
    fin_cases j <;> simp [diag]


end
end ACSP.Hermitian.QuaternionModel.PlaneClifford
