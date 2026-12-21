import ACSP.AlbertRotateCorner
import ACSP.AlbertDiagonalCorner

/-! # Every element of a proper normal subgroup has third coefficient one -/
namespace ACSP.Cayley.Double.Corner
open Hermitian Arithmetic NumberField IsDedekindDomain Module Entries
open scoped Matrix Quaternion
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
local notation "K" => v.adicCompletion F
variable {O : Type} [NormedEntries O] [NormedSpace (v.adicCompletion F) O] [StarRing O]
    [IsScalarTower (v.adicCompletion F) O O] [SMulCommClass (v.adicCompletion F) O O]
    [Nontrivial O] [FiniteDimensional (v.adicCompletion F) O]
    {d : (v.adicCompletion F)ˣ} {S : ScalarStar (v.adicCompletion F) O}
    (M : Composition (v.adicCompletion F) O) (dim : finrank (v.adicCompletion F) O = 8)
    (nd : M.Nondegenerate)
local notation "G" => automorphisms (weights d) S
local notation "J" => space (weights d) S
local notation "e" => (fun i : Fin 3 => (axisIn i 1 : J))
local notation "R" => Orthogonal.reflect (form M)

open Matrix Coordinates Topology Filter
open scoped Matrix.Norms.Elementwise
local notation "W" => weights d

include dim nd in
theorem proper_overlap (N : Subgroup G) [N.Normal] (proper : N ≠ ⊤)
    (n : G) (hn : n ∈ N) : M.re ((n.val (e 2)).val 2 2) = 1 := by
  let p := n.val (e 2)
  let b := M.re (p.val 0 0) + M.re (p.val 1 1)
  have tr : b + M.re (p.val 2 2) = 1 := local_axis_trace v M n
  by_contra bad
  have nb : b ≠ 0 := by intro h; rw [h,zero_add] at tr; exact bad tr
  have pp : p.val * p.val = p.val :=
    congrArg Subtype.val ((n.property (e 2)).symm.trans (congrArg n.val axis_sq))
  obtain ⟨g,c,nc,fix,mov⟩ := rotate_to_scalar v (d := d) (S := S) M dim nd _ nb
    (traceless_length M p pp tr)
  have corner := unit_fixed g
  rw [map_add,fix] at corner
  have eq := congrArg g.val (corner_decomposition M p)
  have com : g.val ((coordinate_sign 2).val p) = (coordinate_sign 2).val (g.val p) := by
    change g.val (signAction (e 2) p) = signAction (e 2) (g.val p)
    rw [signAction_map,fix]
  rw [map_add,com,map_add,map_add,mov,map_smul,map_smul,fix,add_right_cancel corner] at eq
  let q := g.val p
  have coord (i j : Fin 3) := congrArg (fun t : J => t.val i j) eq
  have ij := coord 0 1
  have ii := coord 0 0
  have jj := coord 1 1
  simp only [Submodule.coe_add,Matrix.add_apply,coordinate_formula,block_val,
    Submodule.coe_smul_of_tower,Matrix.smul_apply,e_val] at ij ii jj
  have off : q.val 0 1 = 0 := by
    apply smul_right_injective O (two_ne_zero : (2:K) ≠ 0)
    dsimp only
    rw [two_smul,smul_zero]
    simpa using ij
  let m := g*n*g⁻¹
  have hm : m ∈ N := Subgroup.Normal.conj_mem (inferInstance : N.Normal) n hn g
  have point : m.val (e 2) = q := by
    change g.val (n.val (g.val.symm (e 2))) = _
    rw [g.val.symm_apply_eq.mpr fix.symm]
  have diag := diagonal_corner v M dim nd N proper m hm (by rw [point]; exact off)
  rw [point] at diag
  change (g.val p).val 0 0 = (g.val p).val 1 1 at diag
  simp [diag] at ii jj
  have h : c • (1:O) = -(c • (1:O)) := add_right_cancel (ii.symm.trans jj)
  have zero : (2:K) • c • (1:O) = 0 := by rw [two_smul,← eq_neg_iff_add_eq_zero]; exact h
  exact (smul_ne_zero two_ne_zero (smul_ne_zero nc one_ne_zero)) zero

end
end ACSP.Cayley.Double.Corner

