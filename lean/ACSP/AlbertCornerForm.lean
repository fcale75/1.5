import ACSP.AlbertCorner
import ACSP.OrthogonalSquares

/-! # The orthogonal space attached to the third diagonal idempotent -/
namespace ACSP.Cayley.Double.Corner
open Matrix Entries Module
noncomputable section
variable {F O : Type} [Field F] [CharZero F] [NonAssocRing O] [Module F O] [StarRing O]
    [IsScalarTower F O O] [SMulCommClass F O O]
    {d : Fˣ} {S : ScalarStar F O}
local notation "J" => space (weights d) S
local notation "G" => automorphisms (weights d) S
local notation "e" => (fun i : Fin 3 => (axisIn i 1 : J))
local notation "X" => (offIn 0 1 (by decide) : O →ₗ[F] J)
local notation "Y" => (offIn 1 2 (by decide) : O →ₗ[F] J)
local notation "Z" => (offIn 0 2 (by decide) : O →ₗ[F] J)

def block (d : Fˣ) (S : ScalarStar F O) : (F × O) →ₗ[F] space (weights d) S :=
  (axisIn 0 - axisIn 1 : F →ₗ[F] space (weights d) S).comp (LinearMap.fst F F O) +
    (offIn 0 1 (by decide)).comp (LinearMap.snd F F O)

omit [CharZero F] [IsScalarTower F O O] [SMulCommClass F O O] in
theorem block_eq (v : F × O) : block d S v = axisIn 0 v.1 - axisIn 1 v.1 + X v.2 := rfl

omit [CharZero F] [IsScalarTower F O O] [SMulCommClass F O O] in
theorem block_val (v : F × O) :
    (block d S v).val = !![v.1 • (1:O),v.2,0;star v.2,-(v.1 • (1:O)),0;0,0,0] := by
  rw [block_eq,Submodule.coe_add,Submodule.coe_sub,off_val]
  have ax (i : Fin 3) : (axisIn i v.1 : J).val = single i i (v.1 • (1:O)) := rfl
  rw [ax,ax]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lower,weights]

theorem block_zero (v : F × O) : twiceLeft (e 2) (block d S v) = 0 := by
  apply Subtype.ext
  rw [twiceLeft_apply,block_val,e_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ] <;> simp

variable [Nontrivial O] (M : Composition F O)

def form : (F × O) →ₗ[F] (F × O) →ₗ[F] F :=
  LinearMap.mk₂ F (fun x y => x.1*y.1 + M.re (x.2 * star y.2))
    (by intros; simp only [Prod.fst_add,Prod.snd_add,add_mul,M.re_add]; ring)
    (by intros; simp only [Prod.smul_fst,Prod.smul_snd,smul_mul_assoc,M.re_smul,smul_eq_mul]; ring)
    (by intros; simp only [Prod.fst_add,Prod.snd_add,star_add,mul_add,M.re_add]; ring)
    (by intros; simp only [Prod.smul_fst,Prod.smul_snd,M.scalar,mul_smul_comm,M.re_smul,smul_eq_mul]; ring)

omit [IsScalarTower F O O] [SMulCommClass F O O] in
theorem re_conj (x : O) : M.re (star x) = M.re x := by
  apply mul_left_cancel₀ (two_ne_zero : (2:F) ≠ 0)
  apply smul_left_injective F (one_ne_zero : (1:O) ≠ 0)
  dsimp only
  rw [← M.trace,← M.trace,star_star,add_comm]

theorem form_symm (x y : F × O) : form M x y = form M y x := by
  change x.1*y.1 + M.re (x.2 * star y.2) = y.1*x.1 + M.re (y.2 * star x.2)
  rw [mul_comm,← re_conj M (x.2 * star y.2),star_mul,star_star]

theorem form_self (x : F × O) : form M x x = x.1^2 + M.norm x.2 := by
  change x.1*x.1 + M.re (x.2 * star x.2) = _
  rw [M.norm_eq,scalar_re,pow_two]

theorem form_anisotropic (ξ : F →+* ℝ) (pos : ∀ x : O, x ≠ 0 → 0 < ξ (M.norm x))
    (x : F × O) (nx : x ≠ 0) : form M x x ≠ 0 := by
  rw [form_self]
  by_cases z : x.2 = 0
  · have n : x.1 ≠ 0 := fun t => nx (Prod.ext t z)
    rw [z,show M.norm 0 = 0 by simpa using M.norm_smul 0 0,add_zero]
    exact pow_ne_zero _ n
  apply (map_ne_zero ξ).mp
  rw [map_add,map_pow]
  exact (add_pos_of_nonneg_of_pos (sq_nonneg _) (pos x.2 z)).ne'

theorem block_sq (v : F × O) :
    sq (block d S v) = form M v v • (e 0 + e 1) := by
  apply Subtype.ext
  simp only [sq,block_val,form_self,Submodule.coe_smul_of_tower,Submodule.coe_add,e_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply,Fin.sum_univ_succ] <;> simp [smul_mul_assoc,mul_smul_comm,smul_smul,
      star_order M,M.norm_eq,add_smul,pow_two,add_comm]

end
end ACSP.Cayley.Double.Corner
