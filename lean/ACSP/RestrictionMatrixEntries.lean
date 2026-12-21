import ACSP.IntegralMatrixTest
import ACSP.ModelAbelianization

/-! # Restriction of scalars in an integral basis

For a matrix over F, express multiplication by each entry in the
integral basis of F. If all those rational matrices are integral,
applying multiplication to 1 proves integrality of the entries. -/
namespace ACSP.Arithmetic.Principal
open Matrix Module NumberField
open scoped Classical
noncomputable section
variable {Γ F I : Type} [Group Γ] [Field F] [NumberField F] [Fintype I] [DecidableEq I]
local notation "O" => 𝓞 F
local notation "ι" => algebraMap (𝓞 F) F
local notation "K" => Free.ChooseBasisIndex ℤ (𝓞 F)
local notation "R" => RingOfIntegers.basis F
local notation "J" => (Free.ChooseBasisIndex ℤ (𝓞 F) × I)

def restrictedEntry (M : Matrix I I F) (a b : J) : ℚ :=
  (integralBasis F).repr (ι ((R) b.1) * M a.2 b.2) a.1

theorem integral_from_basis (x : F)
    (h : ∀ k : K, ∃ z : ℤ, (integralBasis F).repr x k = z) :
    x ∈ (ι).range := by
  choose z hz using h
  let y := (R).equivFun.symm z
  refine ⟨y,(integralBasis F).repr.injective ?_⟩
  ext k
  have eq : (R).repr y k = z k := congrFun ((R).equivFun.apply_symm_apply z) k
  rw [hz]
  exact (integralBasis_repr_apply F y k).trans (by rw [eq,eq_intCast])

theorem integral_of_products (x : F) (h : ∀ j : K, ι ((R) j) * x ∈ (ι).range) :
    x ∈ (ι).range := by
  have hu : (∑ j : K, ι (((R).repr 1 j) • (R) j)) = 1 := by
    rw [← map_sum,(R).sum_repr,map_one]
  rw [← one_mul x,← hu,Finset.sum_mul]
  apply Subring.sum_mem
  intro j _
  rw [zsmul_eq_mul,map_mul,mul_assoc]
  exact mul_mem (RingHom.mem_range_self _ _) (h j)

omit [Fintype I] [DecidableEq I] in
theorem restricted_integral (M : Matrix I I F)
    (h : ∀ a b, ∃ z : ℤ, restrictedEntry M a b = z) (i j : I) :
    M i j ∈ (ι).range :=
  integral_of_products _ fun k => integral_from_basis _ fun l => h (l,i) (k,j)

variable (A : Γ →* Matrix I I F) (int : ∀ g i j, A g i j ∈ (algebraMap (𝓞 F) F).range)

theorem restricted_action (g : Γ) (a b : J) :
    restrictedEntry (A g) a b =
      ((integerAction A int g (Pi.single b 1) a : ℤ) : ℚ) := by
  let Z := integralMatrix A int g
  let B := (R).smulTower (Pi.basisFun (𝓞 F) I)
  have e : B.equivFun.symm (Pi.single b 1) = (R) b.1 • Pi.single b.2 1 := by
    rw [Basis.equivFun_symm_apply,Finset.sum_eq_single b]
    · rw [Pi.single_eq_same,one_smul,Basis.smulTower_apply,Pi.basisFun_apply]
    · intro j _ ne
      rw [Pi.single_eq_of_ne ne,zero_smul]
    · simp
  change _ = ((B.repr (Z *ᵥ B.equivFun.symm (Pi.single b 1)) a : ℤ) : ℚ)
  rw [e,mulVec_smul,mulVec_single_one]
  unfold B
  rw [Basis.smulTower_repr,
    Pi.basisFun_repr,Pi.smul_apply,smul_eq_mul,col_apply]
  unfold restrictedEntry
  have eq : ι (Z a.2 b.2) = A g a.2 b.2 := integralMatrix_apply A int g _ _
  rw [← eq,← map_mul]
  exact (integralBasis_repr_apply F _ _).trans (by rw [eq_intCast])

end
end ACSP.Arithmetic.Principal
