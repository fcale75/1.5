import ACSP.AlbertCornerRegular

/-! # A Gram determinant for pairs of octonions over a field of characteristic zero -/
namespace ACSP.Cayley.Composition
open Module Double.Corner Double.Entries
noncomputable section
variable {K O : Type} [Field K] [CharZero K] [NonAssocRing O] [Module K O]
    [StarRing O] [Nontrivial O] [IsScalarTower K O O] [SMulCommClass K O O]
    (M : Composition K O)

def imaginary : O →ₗ[K] O :=
  LinearMap.id - M.realPart.smulRight 1

def polarPure : O →ₗ[K] O →ₗ[K] K :=
  -(M.traceForm.compl₁₂ M.imaginary M.imaginary)

theorem polar_value (x y : O) : M.polarPure x y = -M.re (M.pure x * M.pure y) := rfl

theorem polar_sym (x y : O) : M.polarPure x y = M.polarPure y x := by
  rw [polar_value,polar_value,← re_conj M (M.pure x * M.pure y),
    star_mul,M.pure_star,M.pure_star,neg_mul_neg]

theorem polar_self (x : O) : M.polarPure x x = M.norm (M.pure x) := by
  rw [polar_value,M.square (M.pure_star x),scalar_re,neg_neg]

theorem polar_radical (nd : M.Nondegenerate) (x : O)
    (kill : ∀ y, M.polarPure x y = 0) : M.pure x = 0 := by
  apply nd
  intro y
  have h := kill y
  rw [polar_value,neg_eq_zero,show M.pure y = y - M.re y • (1:O) from rfl,
    mul_sub,mul_smul_comm,mul_one] at h
  change M.realPart (M.pure x * y - M.re y • M.pure x) = 0 at h
  rw [map_sub,map_smul] at h
  change M.re (M.pure x * y) - M.re y * M.re (M.pure x) = 0 at h
  rwa [(M.pure_iff _).mpr (M.pure_star x),mul_zero,sub_zero] at h

def pureGram (x y : O) : K := M.polarPure x x * M.polarPure y y - (M.polarPure x y)^2

theorem gram_second {x y : O} (nx : M.norm (M.pure x) ≠ 0) :
    M.pureGram x y = M.norm (M.pure x) * M.norm (M.second x y) := by
  have e (u v : O) : M.norm (M.pure u + M.pure v) =
      M.polarPure u u + 2*M.polarPure u v + M.polarPure v v := by
    have p : M.pure (u + v) = M.pure u + M.pure v := map_add M.imaginary _ _
    rw [← p,← polar_self,map_add M.polarPure,LinearMap.add_apply,map_add,map_add,
      M.polar_sym v u]
    ring
  have coeff : M.coefficient x y = -M.polarPure x y / M.polarPure x x := by
    rw [coefficient,e,← polar_self,← polar_self]
    ring
  have p : M.pure (y + M.coefficient x y • x) = M.second x y :=
    (map_add M.imaginary _ _).trans (congrArg (M.pure y + ·) (map_smul M.imaginary _ _))
  rw [← p,← polar_self,← polar_self,map_add M.polarPure,LinearMap.add_apply,
    map_add,map_add,map_smul M.polarPure,LinearMap.smul_apply,LinearMap.smul_apply,
    map_smul,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,M.polar_sym y x,coeff]
  rw [← M.polar_self] at nx
  unfold pureGram
  field_simp
  ring

end
end ACSP.Cayley.Composition
