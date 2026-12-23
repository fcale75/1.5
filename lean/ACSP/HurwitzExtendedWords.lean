import ACSP.HurwitzRankExtension

/-! # Equivariance for the two generators suffices

The embedding sends each coordinate to its image in the larger
field. If both generator matrices are obtained by applying the
field embedding to their entries, every relation row is as well.
-/
namespace ACSP.Hurwitz.Extension
open Words Presentation Module groupCohomology
noncomputable section

variable {k K : Type} [Field k] [Field K] [Algebra k K]
    {V : Rep.{0} k H} {W : Rep.{0} K H} {n : ℕ}
    (b : Basis (Fin n) k V) (c : Basis (Fin n) K W)

def embed : V →+ W where
  toFun v := c.equivFun.symm fun i => algebraMap k K (b.repr v i)
  map_zero' := by simp
  map_add' x y := by
    apply c.equivFun.injective
    rw [map_add c.equivFun,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
    ext i
    simp

theorem coordinate (x : V) (i : Fin n) :
    c.repr (embed b c x) i = algebraMap k K (b.repr x i) :=
  congrFun (c.equivFun.apply_symm_apply _) i

theorem basis_vector (i : Fin n) : embed b c (b i) = c i := by
  apply c.repr.injective
  ext j
  simp [coordinate,Finsupp.single_apply,apply_ite]

theorem scalar (a : k) (x : V) :
    embed b c (a • x) = (algebraMap k K a) • embed b c x := by
  apply c.repr.injective
  ext j
  rw [coordinate,map_smul,map_smul,Finsupp.smul_apply,Finsupp.smul_apply,coordinate]
  simp

def Compatible : Prop :=
  ∀ (g : Gen) (i : Fin n),
    embed b c (V.ρ (PresentedGroup.of g) (b i)) = W.ρ (PresentedGroup.of g) (c i)

theorem generator (h : Compatible b c) (g : Gen) (v : V) :
    embed b c (V.ρ (PresentedGroup.of g) v) = W.ρ (PresentedGroup.of g) (embed b c v) := by
  rw [← b.sum_repr v]
  simp only [map_sum,map_smul,scalar,h g,basis_vector]

theorem action (h : Compatible b c) (g : H) (v : V) :
    embed b c (V.ρ g v) = W.ρ g (embed b c v) := by
  obtain ⟨w,rfl⟩ := PresentedGroup.mk_surjective rels g
  induction w using FreeGroup.induction_on generalizing v with
  | one => simp
  | of i => exact generator b c h i v
  | inv_of i ih =>
    rw [map_inv]
    have e := ih (V.ρ (PresentedGroup.mk rels (FreeGroup.of i))⁻¹ v)
    rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one,Module.End.one_apply] at e
    rw [e,← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,Module.End.one_apply]
  | mul x y hx hy =>
    rw [map_mul,map_mul,map_mul,Module.End.mul_apply,Module.End.mul_apply,hx,hy]

theorem word (h : Compatible b c) (x : Gen → V) (w : FreeGroup Gen) :
    embed b c (value V x w) = value W (embed b c ∘ x) w := by
  induction w using FreeGroup.induction_on with
  | one => rw [value_one,value_one,map_zero]
  | of i => rw [value_letter,value_letter]; rfl
  | inv_of i ih => rw [value_inv,value_inv,map_neg,action b c h,ih]
  | mul x y hx hy => rw [value_mul,value_mul,map_add,action b c h,hx,hy]

theorem matrix_map (h : Compatible b c) :
    matrix W c = (matrix V b).map (algebraMap k K) := by
  ext ⟨i,j⟩ ⟨g,t⟩
  have eq : embed b c ∘ Pi.single g (b t) = Pi.single g (c t) := by
    funext u
    by_cases he : u = g <;> simp [he,basis_vector]
  rw [Matrix.map_apply,matrix_entry,matrix_entry,← coordinate,word b c h,eq]

theorem rank (h : Compatible b c) : (matrix W c).rank = (matrix V b).rank := by
  rw [matrix_map b c h,rank_extension]

end
end ACSP.Hurwitz.Extension
