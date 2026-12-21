import ACSP.AlbertSymmetryAxis
import ACSP.AlbertBisector

/-! # Continuous sections of the Albert group over affine charts -/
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
open Coordinates
local notation "H" => weights d
local notation "L" => columnLength M (weights d)
local notation "P" => projector M (weights d)
local notation "V" => (Fin 3 → O)

variable (d S) (i : Fin 3)
local notation "w₀" => ((weights d) i : ℝ)

def lineDomain : Set (Fin 3 → O) := {x | x i = 1 ∧ 0 < L x / w₀}
local notation "X" => lineDomain d M i

def rootLength (x : X) := Real.sqrt (L x.val / w₀)
local notation "r" => rootLength d M i

omit [FiniteDimensional ℝ O] [Nontrivial O] [IsScalarTower ℝ O O] [SMulCommClass ℝ O O] in
theorem rootLength_pos (x : X) : 0 < r x := Real.sqrt_pos.mpr x.property.2

omit [FiniteDimensional ℝ O] [Nontrivial O] [IsScalarTower ℝ O O] [SMulCommClass ℝ O O] in
theorem length_eq (x : X) : L x.val = w₀ * (r x)^2 := by
  rw [rootLength,Real.sq_sqrt x.property.2.le,mul_div_cancel₀ _ (H i).ne_zero]

def halfColumn (x : X) : V := bisector i x.val (r x)
local notation "m" => halfColumn d M i

omit [FiniteDimensional ℝ O] [IsScalarTower ℝ O O] [SMulCommClass ℝ O O] in
theorem half_real (x : X) : m x i = M.re (m x i) • (1:O) := by
  simp [halfColumn,bisector,scalar_re]

omit [FiniteDimensional ℝ O] in
theorem half_nonzero (x : X) : L (m x) ≠ 0 := by
  rw [halfColumn,bisector_length M x.property.1 (length_eq d M i x)]
  have hr := rootLength_pos d M i x
  exact mul_ne_zero (H i).ne_zero (by positivity)

theorem half_continuous : Continuous m := by
  have c : Continuous r :=
    (((length_cont M H).comp continuous_subtype_val).div_const _).sqrt
  apply continuous_pi
  intro j
  by_cases h : i = j
  · simp only [halfColumn,bisector,h,ite_true]
    exact (continuous_const.add c).smul continuous_const
  simp only [halfColumn,bisector,ite_eq_right h]
  exact (continuous_apply _).comp continuous_subtype_val

include dim pos in
theorem half_lift (x : X) :
    ∃ g : G, ∀ u : J, (g.val u).val = symmetry (P (m x)) u.val :=
  chart_symmetry M S dim (fun a h => (pos a h).ne') i
    (half_real d M i x) (half_nonzero d M i x)

def sectionAt (x : X) : G := (half_lift d S M dim pos i x).choose
local notation "σ" => sectionAt d S M dim pos i

include dim pos in
theorem section_ct : Continuous σ := by
  apply LocalAlbert.induced.continuous_iff.mpr
  apply continuous_pi
  intro u
  have eq : (fun x : X => ((σ x).val u).val) = fun x => symmetry (P (m x)) u.val :=
    funext fun x => (half_lift d S M dim pos i x).choose_spec u
  change Continuous (fun x : X => ((σ x).val u).val)
  rw [eq]
  exact continuous_iff_continuousAt.mpr fun x =>
    (symmetry_cont M H (half_nonzero d M i x) u.val).comp (f := m)
      (half_continuous d M i).continuousAt

include dim pos in
theorem section_axis (x : X) : ((σ x).val (e i)).val = P x.val := by
  have sqr := projector_square M dim (fun a h => (pos a h).ne') i
    (half_real d M i x) (half_nonzero d M i x)
  have hs := rootLength_pos d M i x
  have len := length_eq d M i x
  rw [show ((σ x).val (e i)).val = _ from (half_lift d S M dim pos i x).choose_spec (e i),e_val]
  ext j k
  rw [symmetry_axis_entry _ sqr,halfColumn,bisector_col M x.property.1 hs len,
    bisector_row M x.property.1 hs len,smul_mul_assoc,mul_smul_comm,smul_smul,
    projector,Matrix.of_apply,len]
  have hi := (H i).ne_zero
  congr 1
  field_simp

end
end ACSP.Cayley.Double.Corner
