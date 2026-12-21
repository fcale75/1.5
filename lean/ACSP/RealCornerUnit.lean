import ACSP.AlbertTwoEntries
import ACSP.AlbertCornerLift
import ACSP.PairedCorrection
import ACSP.AlbertCoordinateSign
import ACSP.RealAlbertPaths

/-! # Diagonalizing a unit vector of the real traceless corner -/
namespace ACSP.Cayley.Double.Corner
open Matrix Entries Module
open scoped Matrix Matrix.Norms.Elementwise LocalAlbert
noncomputable section
attribute [local instance] LocalAlbert.group
variable {O : Type} [NormedEntries O] [NormedSpace ℝ O] [StarRing O]
    [IsScalarTower ℝ O O] [SMulCommClass ℝ O O] [FiniteDimensional ℝ O] [Nontrivial O]
    {d : ℝˣ} {S : ScalarStar ℝ O} (M : Composition ℝ O)
    (dim : finrank ℝ O = 8) (pos : ∀ x : O, x ≠ 0 → 0 < M.norm x)
local notation "J" => space (weights d) S
local notation "G" => automorphisms (weights d) S
local notation "e" => (fun i : Fin 3 => (axisIn i 1 : J))
local notation "Q" => form M
local notation "R" => Orthogonal.reflect (form M)
local notation "t₀" => ((1,0) : ℝ × O)

omit [FiniteDimensional ℝ O] in
include pos in
theorem form_positive (v : ℝ × O) (hv : v ≠ 0) : 0 < Q v v := by
  rw [form_self]
  by_cases h : v.2 = 0
  · have nv : v.1 ≠ 0 := fun he => hv (Prod.ext he h)
    rw [h,show M.norm 0 = 0 by simpa using M.norm_smul 0 0,add_zero]
    exact sq_pos_of_ne_zero nv
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (pos _ h)

omit [FiniteDimensional ℝ O] in
theorem scalar_length : Q t₀ t₀ = 1 := by
  rw [form_self]
  simp [show M.norm 0 = 0 by simpa using M.norm_smul 0 0]

include dim pos in
theorem diagonalize_unit (v : ℝ × O) (hv : Q v v = 1) :
    ∃ (g : G) (A : Module.End ℝ (ℝ × O)), A v = t₀ ∧
      (∀ x y, Q (A x) (A y) = Q x y) ∧
      ∀ x, g.val (block d S x) = block d S (A x) := by
  by_cases h : v = t₀
  · exact ⟨1,LinearMap.id,h,fun _ _ => rfl,fun _ => rfl⟩
  let y := v - t₀
  have n : 0 < Q y y := form_positive M pos _ (sub_ne_zero.mpr h)
  let w : ℝ × O := (0,Real.sqrt (Q y y) • (1:O))
  have one : M.norm 1 = 1 := by
    apply smul_left_injective ℝ (one_ne_zero : (1:O) ≠ 0)
    dsimp only
    rw [← M.norm_eq,star_one,mul_one,one_smul]
  have eq : Q w w = Q y y := by
    rw [form_self]
    simp only [w,M.norm_smul,one,Real.sq_sqrt n.le,mul_one,zero_pow (by decide : 2 ≠ 0),zero_add]
  have ani (x) (hx : x ≠ 0) : M.norm x ≠ 0 := (pos x hx).ne'
  obtain ⟨P,a,b,mw,my⟩ := Composition.containing_pair dim ani w.2 y.2
  obtain ⟨C,inc,_⟩ := P.doubling dim (Composition.trace_regular ani) a b
  obtain ⟨u,act⟩ := rotate_block (d := d) (S := S) C M P.model w y
    (by rw [inc]; exact mw) (by rw [inc]; exact my) (eq.trans_ne n.ne') eq.symm
  refine ⟨C.subgroup P.model d S u,(R w).comp (R y),?_,?_,act⟩
  · have step : R y v = t₀ := Orthogonal.carry_difference _ (form_symm M)
      (hv.trans (scalar_length M).symm) n.ne'
    have perp : Q w t₀ = 0 := by
      change 0*1 + M.re (w.2 * star 0) = 0
      simpa using scalar_re M 0
    rw [LinearMap.comp_apply,step,Orthogonal.reflect_apply,perp,mul_zero,zero_smul,sub_zero]
  intro x z
  exact (Orthogonal.reflect_form _ (form_symm M) (eq.trans_ne n.ne') _ _).trans
    (Orthogonal.reflect_form _ (form_symm M) n.ne' x z)

end
end ACSP.Cayley.Double.Corner
