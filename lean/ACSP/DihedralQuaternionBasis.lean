import ACSP.DihedralQuaternionTrace

/-! # A basis of the extended quaternion algebra over the original algebra

Take a rational basis of the centre and apply its coordinate forms
to each of the four quaternion coefficients.
-/
namespace ACSP.Hermitian.Trace
open NumberField Module QuaternionAlgebra
open scoped Quaternion
noncomputable section
variable {F D E : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra ℚ D] [DivisionRing E] [StarRing E] [Algebra F E]
    (R : QuaternionModel ℚ D) (B : QuaternionModel F E)
local notation "ι" => algebraMap ℚ F
local notation "d₀" => algebraMap ℚ D
local notation "e₀" => algebraMap F E
variable (l : F →ₗ[ℚ] ℚ)
def component : E →+ D where
  toFun x := R.equiv.symm ⟨l (B.equiv x).re,l (B.equiv x).imI,
    l (B.equiv x).imJ,l (B.equiv x).imK⟩
  map_zero' := by apply R.equiv.injective; ext <;> simp
  map_add' x y := by apply R.equiv.injective; ext <;> simp

theorem component_coordinates (x : E) :
    R.equiv (component R B l x) =
      ⟨l (B.equiv x).re,l (B.equiv x).imI,l (B.equiv x).imJ,l (B.equiv x).imK⟩ :=
  R.equiv.apply_symm_apply _


variable {R B} (M : BaseChange R B)
theorem component_scalar (l : F →ₗ[ℚ] ℚ) (q : ℚ) (x : F) :
    l (ι q * x) = q * l x := by
  rw [← Algebra.smul_def,map_smul,smul_eq_mul]

theorem component_mul (x : D) (y : E) :
    component R B l (embed M x * y) = x * component R B l y := by
  apply R.equiv.injective
  rw [component_coordinates,map_mul,map_mul,embed_coordinates,component_coordinates]
  ext <;> simp only [re_mul,imI_mul,imJ_mul,imK_mul,M.left,M.right,
    zero_mul,add_zero,map_add,map_sub,mul_assoc,component_scalar]


variable {I : Type} [Fintype I] (b : Basis I ℚ F)

theorem expand_component (x : E) :
    ∑ i, embed M (component R B (b.coord i) x) * e₀ (b i) = x := by
  have eq (y : F) : ∑ i, ι (b.coord i y) * b i = y := by
    simp_rw [← Algebra.smul_def]
    exact b.sum_repr y
  apply B.vector.symm.injective
  rw [map_sum]
  funext k
  rw [Finset.sum_apply]
  have c (i : I) (y : E) : B.vector.symm (embed M (component R B (b.coord i) y)) k =
      ι (b.coord i (B.vector.symm y k)) := by
    change (linearEquivTuple B.a 0 B.b) (B.equiv _) k = _
    rw [embed_coordinates,component_coordinates]
    fin_cases k <;> rfl
  have val (i : I) : B.vector.symm (embed M (component R B (b.coord i) x) * e₀ (b i)) k =
      ι (b.coord i (B.vector.symm x k)) * b i := by
    rw [← Algebra.commutes,← Algebra.smul_def,map_smul,Pi.smul_apply,smul_eq_mul,c,mul_comm]
  simp_rw [val]
  exact eq _

end
end ACSP.Hermitian.Trace
