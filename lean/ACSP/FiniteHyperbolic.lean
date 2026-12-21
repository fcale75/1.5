import ACSP.FiniteReducedNorm

/-!
# A hyperbolic plane at every finite prime

Choose any two diagonal coefficients a and b. A quaternion of reduced
norm −a/b makes the corresponding orthogonal vectors have opposite
lengths. Their sum and their suitably normalized difference form a
hyperbolic pair. The proof works over a split matrix algebra as well.
-/
namespace ACSP.Hermitian
open Module
noncomputable section
variable {D V : Type} [Ring D] [StarRing D] [AddCommGroup V] [Module D V]

def Form.HyperbolicPair (H : Form D V) (x y : V) : Prop :=
  H.h x x = 0 ∧ H.h y y = 0 ∧ H.h x y = 1 ∧ H.h y x = 1

theorem Form.hyperbolic_of_opposite (H : Form D V) {x y : V}
    (orth : H.h x y = 0) (opp : H.h y y = -H.h x x)
    {c : D} (unit : c * (H.h x x + H.h x x) = 1) :
    H.HyperbolicPair (x + y) (c • (x - y)) := by
  have back : H.h y x = 0 := by rw [H.symm,orth,star_zero]
  have one : H.h (c • (x - y)) (x + y) = 1 := by
    rw [H.mul,H.add_right,H.sub_left,H.sub_left,back,orth,opp,sub_zero,sub_neg_eq_add,zero_add,unit]
  exact ⟨by rw [H.add,H.add_right,H.add_right,orth,back,opp,zero_add,add_zero,add_neg_cancel],
    by rw [H.mul,H.mul_right,H.sub_left,H.sub_right,H.sub_right,back,orth,opp,sub_zero,
      sub_neg_eq_add,zero_add,sub_self,zero_mul,mul_zero],by rw [H.symm,one,star_one],one⟩

end
end ACSP.Hermitian

namespace ACSP.Arithmetic.FiniteIsometries
open NumberField IsDedekindDomain Hermitian Hermitian.QuaternionModel Module FiniteQuaternions
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation
variable {F D I : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] {B : QuaternionModel F D} [Fintype I] [DecidableEq I]
    (d : I → Fˣ) (v : HeightOneSpectrum (𝓞 F))
local notation "K" => v.adicCompletion F
local notation "A" => B.completed v
local notation "ι" => algebraMap F (v.adicCompletion F)
local notation "C" => B.localModel ι

theorem hyperbolic (normThm : B.NormTheorem) {i j : I} (ne : i ≠ j) :
    ∃ x y : I → A, ((C).hermitian (localDiagonal d ι)).HyperbolicPair x y ∧
      ∀ k, k ≠ i → k ≠ j → x k = 0 ∧ y k = 0 := by
  let a := localDiagonal d ι
  let H := (C).hermitian a
  let b := Pi.basisFun A I
  let f := algebraMap K A
  obtain ⟨u,h⟩ := FiniteQuaternions.onto B v normThm
    (Units.mk0 (-(a i).val / (a j).val) (div_ne_zero (neg_ne_zero.mpr (a i).ne_zero) (a j).ne_zero))
  let z : A := (u : (A)ˣ).val
  have hz : z * star z = f (-(a i).val / (a j).val) := by
    rw [← FiniteQuaternions.scalar B v u,h]
    rfl
  have pair (k : I) : H.h (b k) (b k) = f (a k).val := by
    rw [pair_axis]
    simp [b,Pi.basisFun_apply,f]
  have perp : H.h (b i) (z • b j) = 0 := by
    rw [H.mul_right,pair_axis]
    simp [b,Pi.basisFun_apply,ne.symm]
  have opposite : H.h (z • b j) (z • b j) = -H.h (b i) (b i) := by
    rw [H.mul,H.mul_right,pair,pair,← mul_assoc,← Algebra.commutes (a j).val z,
      mul_assoc,hz,← map_mul,mul_comm (a j).val,div_mul_cancel₀ _ (a j).ne_zero,map_neg]
  let c := f ((a i).val + (a i).val)⁻¹
  have unit : c * (H.h (b i) (b i) + H.h (b i) (b i)) = 1 := by
    have nz : (a i).val + (a i).val ≠ 0 := by
      rw [← two_mul]
      exact mul_ne_zero (by norm_num) (a i).ne_zero
    unfold c
    rw [pair,← map_add,← map_mul,inv_mul_cancel₀ nz,map_one]
  refine ⟨_,_,H.hyperbolic_of_opposite perp opposite unit,?_⟩
  intro k ki kj
  simp [b,Pi.basisFun_apply,ki,kj]

end
end ACSP.Arithmetic.FiniteIsometries
