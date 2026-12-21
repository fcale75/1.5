import ACSP.AlbertStabilizerExponent

/-! # The third diagonal coefficient of a translate of the negative axis

Choose a nonzero traceless block whose image has last diagonal entry zero.
The square of this image has nonpositive last coefficient at the distinguished
real place. On the other hand the square is a positive multiple of 1 - gE₃₃.
-/
namespace ACSP.Cayley.Double.Corner
open Matrix Entries Module
noncomputable section
variable {F O : Type} [Field F] [CharZero F] [NonAssocRing O] [Module F O] [StarRing O]
    [IsScalarTower F O O] [SMulCommClass F O O]
    {d : Fˣ} {S : ScalarStar F O}
local notation "J" => space (weights d) S
local notation "G" => automorphisms (weights d) S
local notation "e" => (fun i : Fin 3 => (axisIn i 1 : J))
variable [Nontrivial O] [FiniteDimensional F O] (M : Composition F O)
    (ξ : F →+* ℝ) (pos : ∀ ν : F →+* ℝ, ∀ x : O, x ≠ 0 → 0 < ν (M.norm x))

local notation "a" => (axisOut M 2 : J →ₗ[F] F)

omit [IsScalarTower F O O] [SMulCommClass F O O] [FiniteDimensional F O] in
theorem axis_one : a (e 2) = 1 := by
  change M.re ((e 2).val 2 2) = 1
  rw [e_val,single_apply_same]
  simpa using scalar_re M 1

omit [IsScalarTower F O O] [SMulCommClass F O O] [FiniteDimensional F O] in
theorem axis_face : a (e 0 + e 1 + e 2) = 1 := by
  rw [map_add,axis_one,add_eq_right]
  change M.re ((e 0 + e 1).val 2 2) = 0
  rw [Submodule.coe_add,e_val,e_val]
  simpa using scalar_re M 0

omit [FiniteDimensional F O] in
theorem square_coefficient (p : J) :
    a (sq p) = d.val * (M.norm (p.val 2 0) + M.norm (p.val 2 1)) + (a p)^2 := by
  apply smul_left_injective F (one_ne_zero : (1:O) ≠ 0)
  change M.re ((sq p).val 2 2) • (1:O) = _
  rw [← scalar_entry M]
  have flip (i : Fin 3) (ne : i ≠ 2) : p.val i 2 = d.val • star (p.val 2 i) := by
    rw [← lower_entry p 2 i]
    fin_cases i <;> simp_all [lower,weights]
  have sc : p.val 2 2 = a p • (1:O) := scalar_entry M p 2
  have diag : p.val 2 2 * p.val 2 2 = (a p)^2 • (1:O) := by
    rw [sc,smul_mul_assoc,mul_smul_comm,one_mul,smul_smul,pow_two]
  change (p.val * p.val) 2 2 = _ • (1:O)
  rw [Matrix.mul_apply,Fin.sum_univ_three,flip 0 (by decide),flip 1 (by decide),diag,
    mul_smul_comm,mul_smul_comm,M.norm_eq,M.norm_eq,add_smul,mul_add,add_smul,smul_smul,smul_smul]

omit [FiniteDimensional F O] [CharZero F] [Nontrivial O] in
theorem axis_sq : sq (e 2) = e 2 := by
  apply Subtype.ext
  change (e 2).val * (e 2).val = _
  rw [e_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_three]

omit [FiniteDimensional F O] [IsScalarTower F O O] [SMulCommClass F O O] [CharZero F] in
include pos in
theorem norm_nonneg (ν : F →+* ℝ) (x : O) : 0 ≤ ν (M.norm x) := by
  by_cases z : x = 0
  · have n : M.norm 0 = 0 := by
      apply smul_left_injective F (one_ne_zero : (1:O) ≠ 0)
      dsimp only
      rw [← M.norm_eq,zero_mul,zero_smul]
    rw [z,n,map_zero]
  exact (pos ν x z).le

include pos ξ in
theorem axis_lower (neg : ξ d.val < 0) (g : G) : 1 ≤ ξ (a (g.val (e 2))) := by
  let L := (a).comp (g.val.toLinearMap.comp (block d S))
  have n : L.ker ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [finrank_prod,finrank_self]
    have : 0 < finrank F O := finrank_pos
    omega
  obtain ⟨v,hv,nv⟩ := (Submodule.ne_bot_iff _).mp n
  let p := g.val (block d S v)
  have zero : a p = 0 := LinearMap.mem_ker.mp hv
  have le : ξ (a (sq p)) ≤ 0 := by
    rw [square_coefficient,zero,zero_pow (by decide : 2 ≠ 0),add_zero,map_mul,map_add]
    exact mul_nonpos_of_nonpos_of_nonneg neg.le (add_nonneg (norm_nonneg M pos ξ _) (norm_nonneg M pos ξ _))
  have face := congrArg a (unit_fixed g)
  rw [map_add g.val,map_add,axis_face M] at face
  have f : a (g.val (e 0 + e 1)) = 1 - a (g.val (e 2)) := eq_sub_of_add_eq face
  have pv : 0 < ξ (form M v v) := by
    apply lt_of_le_of_ne _ (map_ne_zero ξ |>.mpr (form_anisotropic M ξ (pos ξ) v nv)).symm
    rw [form_self,map_add,map_pow]
    exact add_nonneg (sq_nonneg _) (norm_nonneg M pos ξ _)
  unfold p at le
  rw [← g.property,block_sq M,map_smul,map_smul,f,smul_eq_mul,map_mul,map_sub,map_one] at le
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right le pv)

include pos ξ in
theorem axis_positive (neg : ξ d.val < 0) (other : ∀ ν : F →+* ℝ, ν ≠ ξ → 0 < ν d.val)
    (g : G) (ν : F →+* ℝ) : 0 < ν (a (g.val (e 2))) := by
  have pp := lt_of_lt_of_le zero_lt_one (axis_lower M ξ pos neg g)
  by_cases f : ν = ξ
  · rwa [f]
  have ne := (map_ne_zero ξ).mp pp.ne'
  have eq := square_coefficient M (g.val (e 2))
  rw [← g.property,axis_sq] at eq
  have h := congrArg ν eq
  rw [map_add,map_mul,map_add,map_pow] at h
  rw [h]
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (other ν f).le (add_nonneg (norm_nonneg M pos ν _) (norm_nonneg M pos ν _)))
    (sq_pos_of_ne_zero ((map_ne_zero ν).mpr ne))

end
end ACSP.Cayley.Double.Corner
