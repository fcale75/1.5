import ACSP.FourPlaneBlocks
import ACSP.PureFactor

/-! # A turn on one line as a product of four blocks

Write u = xy(yx)⁻¹. The four off-diagonal blocks with entries x,1,y,yx
have scalar product on the second line and act by u times the same
scalar on the first line. -/
namespace ACSP.Hermitian.QuaternionModel.PlaneClifford
open Matrix NumberField QuadraticForms
open scoped Matrix
noncomputable section
variable {F D : Type} [Field F] [DivisionRing D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D) {k : F}
local notation "ι" => algebraMap F D

include B in
theorem commutator_pair {u : D} (one : u * star u = 1) :
    ∃ x y : Dˣ, x.val * y.val = u * (y.val * x.val) := by
  by_cases neg : u = -1
  · obtain ⟨x,nx,hx,_⟩ := Isotropic.pureFactor B 1
    obtain ⟨y,ny,hy,h⟩ := Isotropic.pureFactor B x
    rw [star_mul,hx,hy,neg_mul_neg] at h
    exact ⟨Units.mk0 x nx,Units.mk0 y ny,by rw [neg,neg_one_mul]; exact h⟩
  obtain ⟨y,ny,hy,h⟩ := Isotropic.pureFactor B u
  rw [star_mul,hy,mul_neg,neg_inj] at h
  have nx : u+1 ≠ 0 := fun e => neg (eq_neg_of_add_eq_zero_left e)
  refine ⟨Units.mk0 (u+1) nx,Units.mk0 y ny,?_⟩
  change (u+1)*y = u * (y*(u+1))
  rw [add_mul,one_mul,mul_add,mul_one,← h,mul_add,← mul_assoc,one,one_mul,add_comm]

def diag (x y : D) : Mat D := !![x,0;0,y]

theorem block_pair (k : F) (x y : D) :
    block k 0 x * block k 0 y = k • diag (x * star y) (star x * y) := by
  ext i j
  rw [Matrix.smul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [block,diag,Matrix.mul_apply,Fin.sum_univ_two,Algebra.smul_def,mul_assoc]
  rw [← mul_assoc,← Algebra.commutes k (star x),mul_assoc]

omit [StarRing D] in
theorem diag_mul (a b c d : D) :
    diag a b * diag c d = diag (a*c) (b*d) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag,Matrix.mul_apply,Fin.sum_univ_two]

theorem turn_blocks (k : F) {x y u : D} (h : x*y = u*(y*x)) :
    block k 0 x * block k 0 (1:D) * block k 0 y * block k 0 (y*x) =
      (k^2 * B.nrd x * B.nrd y) • diag u 1 := by
  have e : x*(y*star (y*x)) = ι (B.nrd x * B.nrd y) * u := by
    rw [← mul_assoc,h,mul_assoc,← B.nrd_scalar,B.nrd_mul,mul_comm (B.nrd y),Algebra.commutes]
  have f : star x * (star y * (y*x)) = ι (B.nrd x * B.nrd y) := by
    rw [← mul_assoc,← star_mul,(B.comm (y*x)).eq.symm,← B.nrd_scalar,B.nrd_mul,mul_comm]
  rw [mul_assoc _ (block k 0 y),block_pair,block_pair,smul_mul_assoc,mul_smul_comm,
    star_one,mul_one,mul_one,diag_mul,e,f,smul_smul,← pow_two,mul_assoc (k^2),mul_smul]
  congr 1
  ext i j
  rw [Matrix.smul_apply]
  fin_cases i <;> fin_cases j <;> simp [diag,Algebra.smul_def]

/-- The same three nonzero lengths give the turn and the identity,
with the same normalizing scalar. The second block is unchanged. -/
theorem matched_products [NumberField F] [IsTotallyReal F] (σ : F →+* ℝ)
    (hd : B.definite) (nk : k ≠ 0) {u : D} (one : u * star u = 1) :
    ∃ (x y : Dˣ) (v w z : F × D) (r : F), r ≠ 0 ∧
      Q B k v = Q B k (0,x.val) ∧ Q B k w = Q B k (0,y.val) ∧
      Q B k z = Q B k (0,y.val*x.val) ∧
      block k 0 x.val * block k 0 (1:D) * block k 0 y.val * block k 0 (y.val*x.val) =
        r • diag u 1 ∧
      H k v * block k 0 (1:D) * H k w * H k z = r • (1 : Mat D) := by
  obtain ⟨x,y,h⟩ := commutator_pair B one
  obtain ⟨v,w,z,hv,hw,hz,s⟩ := scalar_product B σ hd nk
    (a := B.nrd x.val) (b := B.nrd y.val) (B.positive_norm hd x) (B.positive_norm hd y)
  refine ⟨x,y,v,w,z,k^2*B.nrd x.val*B.nrd y.val,
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ nk) (B.nrd_ne_zero x)) (B.nrd_ne_zero y),
    ?_,?_,?_,turn_blocks B k h,s⟩
  · simpa [Q,length] using hv
  · simpa [Q,length] using hw
  · simpa [Q,length,B.nrd_mul,mul_comm (B.nrd y.val)] using hz

end
end ACSP.Hermitian.QuaternionModel.PlaneClifford
