import ACSP.RealCornerUnit

/-! # The symmetry at a point of the real projective line in the Albert algebra -/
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


variable (d S) in
def cornerPoint (v : ℝ × O) : space (weights d) S :=
  (2 : ℝ)⁻¹ • (e 0 + e 1 + block d S v)

omit [FiniteDimensional ℝ O] [Nontrivial O] [IsScalarTower ℝ O O] [SMulCommClass ℝ O O] in
theorem cornerPoint_start : cornerPoint d S t₀ = e 0 := by
  rw [cornerPoint,block_eq]
  rw [map_zero,add_zero,add_add_sub_cancel,← two_smul ℝ,inv_smul_smul₀ two_ne_zero]

omit [FiniteDimensional ℝ O] in
theorem start_sign (x : ℝ × O) :
    (coordinate_sign 0).val (block d S x) = block d S (-(R t₀ x)) := by
  have dot : Q t₀ x = x.1 := by
    change 1*x.1 + M.re (0 * star x.2) = x.1
    simp [show M.re 0 = 0 by simpa using scalar_re M 0]
  have act : -(R t₀ x) = (x.1,-x.2) := by
    rw [Orthogonal.reflect_apply,scalar_length,dot]
    apply Prod.ext
    · simp; ring
    · simp
  rw [act]
  apply Subtype.ext
  ext i j
  rw [coordinate_formula,block_val,block_val]
  fin_cases i <;> fin_cases j <;> simp

include dim pos in
theorem corner_symmetry (v : ℝ × O) (hv : Q v v = 1) :
    ∃ s : G, (∀ p, s.val p = signAction (cornerPoint d S v) p) ∧
      s.val (e 2) = e 2 ∧ s * s = 1 ∧
      ∀ x, s.val (block d S x) = block d S (-(R v x)) := by
  obtain ⟨g,A,av,iso,act⟩ := diagonalize_unit (d := d) (S := S) M dim pos v hv
  have fixed : g.val (e 0 + e 1) = e 0 + e 1 := by
    have sqr := g.property (block d S v)
    rw [act,av,block_sq M,block_sq M,hv,scalar_length,one_smul] at sqr
    exact sqr
  have ax : g.val (e 2) = e 2 := by
    have h := unit_fixed g
    rw [map_add,fixed] at h
    exact add_left_cancel h
  have pt : g.val (cornerPoint d S v) = e 0 := by
    rw [cornerPoint,map_smul,map_add,fixed,act,av]
    exact cornerPoint_start
  let s : G := g⁻¹ * coordinate_sign 0 * g
  have ds (p : J) : g.val (s.val p) = (coordinate_sign 0).val (g.val p) :=
    g.val.apply_symm_apply _
  refine ⟨s,fun p => g.val.injective ?_,g.val.injective ?_,?_,fun x => g.val.injective ?_⟩
  · rw [ds,signAction_map,pt]
    rfl
  · rw [ds,ax,coordinate_fixed]
  · apply Subtype.ext
    apply LinearEquiv.ext
    intro p
    change s.val (s.val p) = p
    apply g.val.injective
    rw [ds,ds]
    exact coordinate_twice 0 _
  · have eq : A (R v x) = R t₀ (A x) := by
      rw [Orthogonal.reflect_apply,Orthogonal.reflect_apply,map_sub,map_smul,← av,iso,iso]
    rw [ds,act,act,start_sign M,map_neg A,eq]

end
end ACSP.Cayley.Double.Corner
