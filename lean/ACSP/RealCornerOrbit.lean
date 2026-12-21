import ACSP.RealCornerUnit
import ACSP.AlbertStabilizer
import ACSP.PositiveLevel
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-! # The orbit map on a sphere in the traceless corner -/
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
local notation "V" => (ℝ × O)
variable (W : Submodule ℝ (ℝ × O))
local notation "N" => LinearMap.BilinForm.orthogonal (form M) W

abbrev cornerSphere := {x : N // Q x.val x.val = 1}

variable (d S) in
def frameFix : Set G :=
  {g | g.val (e 2) = e 2 ∧ ∀ w ∈ W, g.val (block d S w) = block d S w}

local notation "X" => cornerSphere M W
local notation "E" => frameFix d S W

omit [FiniteDimensional ℝ O] [IsScalarTower ℝ O O] [SMulCommClass ℝ O O] in
theorem read_block (x : V) : extract M (block d S x) = x := by
  apply Prod.ext
  · change M.re ((block d S x).val 0 0) = x.1
    rw [block_val]
    exact scalar_re M _
  · change (block d S x).val 0 1 = x.2
    rw [block_val]; rfl

omit [FiniteDimensional ℝ O] in
theorem frame_fixed (g : E) (w : V) (hw : w ∈ W) : action M g.val w = w := by
  change extract M (g.val.val (block d S w)) = w
  rw [g.property.2 w hw,read_block]

variable (x : cornerSphere M W)

def cornerOrbit (g : E) : X :=
  ⟨⟨action M g.val x.val.val,by
      intro w hw
      have eq := action_form M g.val g.property.1 w x.val.val
      rw [frame_fixed M W g w hw] at eq
      exact eq.trans (x.val.property w hw)⟩,
    (action_self M g.val g.property.1 _).trans x.property⟩

theorem cornerOrbit_eq (g : E) :
    block d S (cornerOrbit M W x g).val.val = g.val.val (block d S x.val.val) :=
  (action_eq M g.val g.property.1 _).symm

variable (d S) in
theorem cornerOrbit_ct : Continuous (cornerOrbit (d := d) (S := S) M W x) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  have c : Continuous (fun g : G => g.val (block d S x.val.val)) :=
    (continuous_apply _).comp (albert_topology LocalAlbert.induced).continuous
  exact (extract M).continuous_of_finiteDimensional.comp (c.comp continuous_subtype_val)

end
end ACSP.Cayley.Double.Corner
