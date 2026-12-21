import ACSP.AlbertEntries
import Mathlib.LinearAlgebra.Trace

/-!
# Automorphisms of the Albert algebra preserve the matrix trace

Compute the operator trace of twice Jordan multiplication on the three
scalar entries and the three independent octonion entries.
-/
namespace ACSP.Cayley.Double
open Matrix
noncomputable section

variable {F O : Type} [Field F] [NonAssocRing O] [Module F O] [StarRing O]
    {h : Fin 3 → Fˣ} {S : ScalarStar F O}
local notation "J" => space h S

open Entries
variable [IsScalarTower F O O] [SMulCommClass F O O] [CharZero F]

theorem twice_apply (p q : J) :
    ((2 : F) • jordan p q).val = p.val * q.val + q.val * p.val := by
  rw [Submodule.coe_smul_of_tower,jordan_apply,smul_inv_smul₀ two_ne_zero]

def twiceLeft (p : J) : J →ₗ[F] J where
  toFun q := (2 : F) • jordan p q
  map_add' x y := by
    apply Subtype.ext
    simp only [Submodule.coe_add,twice_apply,Matrix.add_mul,Matrix.mul_add]
    abel
  map_smul' a x := by
    apply Subtype.ext
    rw [twice_apply,Submodule.coe_smul_of_tower,Submodule.coe_smul_of_tower,twice_apply,
      Matrix.smul_mul,Matrix.mul_smul,smul_add,RingHom.id_apply]

theorem twiceLeft_apply (p q : J) : (twiceLeft p q).val =
    p.val * q.val + q.val * p.val := twice_apply p q

theorem twice_conj (g : automorphisms h S) (p : J) :
    g.val.conj (twiceLeft p) = twiceLeft (g.val p) := by
  apply LinearMap.ext
  intro q
  change g.val ((2 : F) • jordan p (g.val.symm q)) = (2 : F) • jordan (g.val p) q
  rw [map_smul,preserve,g.val.apply_symm_apply]

variable [Nontrivial O] (M : Composition F O)

theorem axis_block (p : J) (i : Fin 3) :
    axisOut M i ∘ₗ (twiceLeft p ∘ₗ axisIn i) =
      (2 * M.re (p.val i i)) • (LinearMap.id : F →ₗ[F] F) := by
  apply LinearMap.ext
  intro a
  change M.re ((twiceLeft p (axisIn i a)).val i i) = 2 * M.re (p.val i i) * a
  rw [twiceLeft_apply]
  change M.re ((p.val * Matrix.single i i (a • (1 : O)) +
    Matrix.single i i (a • (1 : O)) * p.val) i i) = _
  rw [Matrix.add_apply,mul_single_apply_same,single_mul_apply_same,
    mul_smul_comm,mul_one,smul_mul_assoc,one_mul,← two_smul F,M.re_smul,M.re_smul]
  ring

omit [Nontrivial O] in
theorem off_block (p : J) (i j : Fin 3) (ne : i ≠ j) :
    off i j ∘ₗ (twiceLeft p ∘ₗ offIn i j ne) =
      (M.re (p.val i i) + M.re (p.val j j)) • (LinearMap.id : O →ₗ[F] O) := by
  apply LinearMap.ext
  intro z
  change (twiceLeft p (offIn i j ne z)).val i j = (M.re (p.val i i) + M.re (p.val j j)) • z
  rw [twiceLeft_apply]
  let q := Matrix.single i j z + Matrix.single j i (lower h i j z)
  change (p.val * q + q * p.val) i j = _
  unfold q
  rw [Matrix.mul_add,Matrix.add_mul,Matrix.add_apply,Matrix.add_apply,Matrix.add_apply,
    mul_single_apply_same,single_mul_apply_same,mul_single_apply_of_ne _ _ _ _ _ ne.symm,
    single_mul_apply_of_ne _ _ _ _ _ ne,add_zero,add_zero,add_smul]
  calc
    _ = (M.re (p.val i i) • (1 : O)) * z + z * (M.re (p.val j j) • (1 : O)) := by
      rw [← scalar_entry M,← scalar_entry M]
    _ = _ := by rw [smul_mul_assoc,one_mul,mul_smul_comm,mul_one]

variable [FiniteDimensional F O]

theorem twice_trace (p : J) :
    LinearMap.trace F J (twiceLeft p) =
      (2 + 2 * (Module.finrank F O : F)) *
        (M.re (p.val 0 0) + M.re (p.val 1 1) + M.re (p.val 2 2)) := by
  have ax (i : Fin 3) :
      LinearMap.trace F J (twiceLeft p ∘ₗ (axisIn i ∘ₗ axisOut M i)) = 2 * M.re (p.val i i) := by
    rw [← LinearMap.comp_assoc,LinearMap.trace_comp_comm',axis_block,map_smul,LinearMap.trace_id]
    simp
  have pair (i j : Fin 3) (ne : i ≠ j) :
      LinearMap.trace F J (twiceLeft p ∘ₗ (offIn i j ne ∘ₗ off i j)) =
        (M.re (p.val i i) + M.re (p.val j j)) * (Module.finrank F O : F) := by
    rw [← LinearMap.comp_assoc,LinearMap.trace_comp_comm',off_block M,map_smul,LinearMap.trace_id]
    rfl
  rw [← LinearMap.comp_id (twiceLeft p),decompose M]
  simp only [LinearMap.comp_add,map_add,ax,pair]
  ring

theorem trace_preserved (g : automorphisms h S) (p : J) :
    let q := (g.val p).val
    M.re (q 0 0) + M.re (q 1 1) + M.re (q 2 2) =
      M.re (p.val 0 0) + M.re (p.val 1 1) + M.re (p.val 2 2) := by
  have n : 2 + 2 * (Module.finrank F O : F) ≠ 0 := by
    exact_mod_cast (by omega : 2 + 2 * Module.finrank F O ≠ 0)
  apply mul_left_cancel₀ n
  rw [← twice_trace,← twice_trace,← twice_conj,LinearMap.trace_conj']

end
end ACSP.Cayley.Double
