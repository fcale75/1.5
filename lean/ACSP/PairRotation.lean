import ACSP.SplitFactorSupport
import ACSP.PellUnit

/-! # Scalar rotations in a two-coordinate subspace -/
namespace ACSP.Arithmetic.Pair
open Matrix SplitSL
open scoped Matrix
noncomputable section
variable {I F : Type} [Fintype I] [DecidableEq I] [Field F] {r : F}
    {i j : I} (ne : i ≠ j)
local notation "U" => QuadraticAlgebra F r 0

def rot (i j : I) (u : U) := pairBlock i j u.re u.im (r * u.im)


set_option maxHeartbeats 800000 in
include ne in
theorem product (u w : U) : rot i j u * rot i j w = rot i j (u*w) := by
  simp only [rot,pairBlock,Matrix.mul_add,Matrix.add_mul,one_mul,mul_one,
    single_mul_single_same,single_mul_single_of_ne _ _ _ _ ne,
    single_mul_single_of_ne _ _ _ _ ne.symm]
  ext k l
  simp only [Matrix.add_apply,single_apply,Matrix.zero_apply,QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul]
  split_ifs <;> ring

include ne in
theorem power (u : U) (n : ℕ) : (rot i j u)^n = rot i j (u^n) := by
  induction n with
  | zero => simp [rot,pairBlock,show (1:U).re = 1 from rfl,show (1:U).im = 0 from rfl]
  | succ n ih => rw [pow_succ,ih,product ne,pow_succ]

set_option maxHeartbeats 800000 in
theorem det {a b : Fin 3} (h : a ≠ b) (u : U) (one : u * star u = 1) :
    (rot a b u).det = 1 := by
  have eq := Pell.norm one
  fin_cases a <;> fin_cases b <;> try exact (h rfl).elim
  all_goals
    simp [rot,pairBlock,det_fin_three]
    linear_combination eq

include ne in
theorem adjoint (d : I → F) (scale : d i = -r * d j) (u : U) :
    (rot i j u)ᵀ * diagonal d = diagonal d * rot i j (star u) := by
  ext k l
  rw [mul_diagonal,diagonal_mul,transpose_apply]
  by_cases a : k = l
  · subst k
    by_cases b : i = l <;> by_cases c : j = l
    · exact (ne (b.trans c.symm)).elim
    all_goals simp [rot,pairBlock,b,c,mul_comm]
  by_cases b : i = k ∧ j = l
  · obtain ⟨rfl,rfl⟩ := b
    simp [rot,pairBlock,a,Ne.symm a,scale]
    ring
  by_cases c : j = k ∧ i = l
  · obtain ⟨rfl,rfl⟩ := c
    simp [rot,pairBlock,a,Ne.symm a,scale]
    ring
  have s (m : I) : ¬ (m = k ∧ m = l) := fun h => a (h.1.symm.trans h.2)
  simp only [rot,pairBlock,Matrix.add_apply,single_apply,one_apply,ite_eq_right a,ite_eq_right (Ne.symm a),
    ite_eq_right (s _),ite_eq_right b,ite_eq_right c,ite_eq_right (mt And.symm (s _)),ite_eq_right (mt And.symm b),
    ite_eq_right (mt And.symm c),zero_add,zero_mul,mul_zero]

include ne in
theorem orthogonal (d : I → F) (scale : d i = -r * d j) (u : U) (one : u * star u = 1) :
    (rot i j u)ᵀ * diagonal d * rot i j u = diagonal d := by
  rw [adjoint ne d scale,Matrix.mul_assoc,product ne,mul_comm (star u),one]
  simp [rot,pairBlock,show (1:U).re = 1 from rfl,show (1:U).im = 0 from rfl]

variable {K : Type} [Field K] (f : F →+* K)

theorem map_block (i j : I) (a b c : F) :
    f.mapMatrix (pairBlock i j a b c) = pairBlock i j (f a) (f b) (f c) := by
  ext k l
  simp [RingHom.mapMatrix_apply,pairBlock,single_apply,one_apply,apply_ite f]

variable {l m : Fin 3} (h : l ≠ m) (u : QuadraticAlgebra F r 0) (one : u * star u = 1)

def rotation (h : l ≠ m) (u : QuadraticAlgebra F r 0) (one : u * star u = 1) : SpecialLinearGroup (Fin 3) K :=
  SpecialLinearGroup.map f ⟨rot l m u,det h u one⟩

theorem rotation_power (n : ℕ) :
    ((rotation f h u one)^n).val = f.mapMatrix (rot l m (u^n)) := by
  rw [← power h]
  rw [map_pow]
  rfl

variable [StarRing K]

theorem unitary (fixed : ∀ a, star (f a) = f a) (d : Fin 3 → F)
    (scale : d l = -r * d m) :
    (rotation f h u one).valᵀ * f.mapMatrix (diagonal d) *
      (starRingEnd K).mapMatrix (rotation f h u one).val = f.mapMatrix (diagonal d) := by
  have st : (starRingEnd K).mapMatrix (rotation f h u one).val = f.mapMatrix (rot l m u) := by
    ext k n
    exact fixed _
  rw [st,show (rotation f h u one).valᵀ = f.mapMatrix (rot l m u)ᵀ from rfl,
    ← map_mul,← map_mul,orthogonal h d scale u one]

omit [StarRing K] in
theorem map_scaling (t : F) (nt : t ≠ 0) :
    SpecialLinearGroup.map f (SpecialLinearGroup.diag2n h t nt) =
      SpecialLinearGroup.diag2n h (f t) ((map_ne_zero f).mpr nt) := by
  apply Subtype.ext
  change f.mapMatrix (SpecialLinearGroup.diag2n h t nt).val = _
  rw [SpecialLinearGroup.diag2n_coe,SpecialLinearGroup.diag2n_coe]
  ext k n
  simp [RingHom.mapMatrix_apply,diagonal_apply,apply_ite f]

theorem scaling_unitary (d : Fin 3 → F) (t : K) (nt : t ≠ 0) (one : t * star t = 1) :
    (SpecialLinearGroup.diag2n h t nt).valᵀ * f.mapMatrix (diagonal d) *
      (starRingEnd K).mapMatrix (SpecialLinearGroup.diag2n h t nt).val =
        f.mapMatrix (diagonal d) := by
  let a (k : Fin 3) := if k = l then t else if k = m then t⁻¹ else 1
  have id (k) : a k * star (a k) = 1 := by
    unfold a
    split_ifs
    · exact one
    · rw [star_inv₀,← mul_inv,one,inv_one]
    · simp
  have st : (starRingEnd K).mapMatrix (diagonal a) = diagonal (fun k => star (a k)) := by
    ext k n
    by_cases z : k = n <;> simp [RingHom.mapMatrix_apply,z,starRingEnd_apply]
  rw [SpecialLinearGroup.diag2n_coe,diagonal_transpose,st]
  ext k n
  rw [mul_diagonal,diagonal_mul]
  by_cases kn : k = n
  · subst n
    rw [mul_right_comm,id,one_mul]
  simp [RingHom.mapMatrix_apply,kn]

end
end ACSP.Arithmetic.Pair
