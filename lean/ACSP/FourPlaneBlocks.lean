import ACSP.PlaneClifford
import ACSP.CliffordProducts

/-! # A scalar product of four blocks with prescribed multipliers -/
namespace ACSP.Hermitian.QuaternionModel.PlaneClifford
open Matrix NumberField QuadraticForms
open scoped Matrix
noncomputable section
variable {F D : Type} [Field F] [DivisionRing D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D) {k : F}

abbrev H (k : F) (v : F × D) := block k v.1 v.2
abbrev Q (k : F) (v : F × D) := length B k v.1 v.2

theorem axis_square (k : F) : block k 0 (1 : D) * block k 0 (1 : D) = k • (1 : Mat D) := by
  ext i j
  rw [Matrix.smul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [block,Matrix.mul_apply,Fin.sum_univ_two,Algebra.smul_def]

theorem plane_vector {p : D} (hp : star p = -p) {s c : F} (hz : length B k s p = k*c)
    (x y : F) : ∃ v : F × D, Q B k v = k*(x^2+c*y^2) ∧
      H k v = x • block k 0 (1:D) + y • block k s p := by
  let v := (y*s,algebraMap F D x + algebraMap F D y * p)
  have eq : H k v = _ := (block_linear B k s x y p).symm
  refine ⟨v,?_,eq⟩
  have sq : H k v * H k v = Q B k v • (1 : Mat D) := square B k _ _
  have z := square B k s p
  rw [hz] at z
  rw [eq,combination_square (axis_square k) z (pure_anticommute k hp s)] at sq
  exact (smul_left_injective F (one_ne_zero : (1 : Mat D) ≠ 0)) sq.symm

theorem scalar_product [NumberField F] [IsTotallyReal F] (σ : F →+* ℝ) (hd : B.definite)
    (nk : k ≠ 0) {a b : F} (pa : Positive a) (pb : Positive b) :
    ∃ v w u : F × D, Q B k v = k*a ∧ Q B k w = k*b ∧ Q B k u = k*(a*b) ∧
      H k v * block k 0 (1:D) * H k w * H k u = (k^2*a*b) • (1 : Mat D) := by
  obtain ⟨x,y,s,p,hp,h,eq,_⟩ := common_perpendicular B hd σ nk pa pb
  let c := a-x^2
  have hx : x^2 + c = a := by unfold c; ring
  have hy : y^2 + c = b := by unfold c; rw [eq]; ring
  have hz : length B k s p = k*c := h
  obtain ⟨v,hv,ev⟩ := plane_vector B hp hz x 1
  obtain ⟨w,hw,ew⟩ := plane_vector B hp hz y 1
  obtain ⟨u,hu,eu⟩ := plane_vector B hp hz (x*y-c) (x+y)
  refine ⟨v,w,u,by simpa only [one_pow,mul_one,hx] using hv,
    by simpa only [one_pow,mul_one,hy] using hw,?_,?_⟩
  · rw [hu,← hx,← hy]
    ring
  have z := square B k s p
  rw [hz] at z
  rw [ev,ew,eu,one_smul,four_product (axis_square k) z
    (pure_anticommute k hp s),hx,hy]

end
end ACSP.Hermitian.QuaternionModel.PlaneClifford
