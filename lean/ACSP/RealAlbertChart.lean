import ACSP.RealAlbertRead
import ACSP.RealAlbertDomain

/-! # Trivializing the group over a positive coordinate chart -/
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

local notation "X" => lineDomain d M i
local notation "a₀" => coeffAt d S M i
local notation "p₀" => pointAt d S
local notation "x₀" => affineColumn d S M i
local notation "σ" => sectionAt d S M dim pos i

local notation "U" => openChart d S M i
local notation "rd" => chartRead d S M i
abbrev lastFix := {g : G // g.val (e 2) = e 2}
local notation "K₀" => lastFix d S
variable (b : automorphisms (weights d) S) (hb : b.val (axisIn 2 1) = axisIn i 1)
local notation "t₀" => (fun x => σ x * b)

include dim pos hb in
theorem translated_axis (x : X) : (p₀ (t₀ x)).val = P x.val := by
  change ((σ x).val (b.val (e 2))).val = _
  rw [hb,section_axis]

include dim pos hb in
theorem chart_action (x : X) (k : K₀) : (p₀ (t₀ x * k.val)).val = P x.val := by
  change ((t₀ x).val (k.val.val (e 2))).val = _
  rw [k.property]
  exact translated_axis d S M dim pos i b hb x

set_option maxHeartbeats 800000 in
include dim pos hb in
def chartProduct : U ≃ₜ (X × K₀) where
  toFun g := (rd g,⟨(t₀ (rd g))⁻¹ * g.val,by
    have eq : p₀ (t₀ (rd g)) = p₀ g.val := by
      apply Subtype.ext
      rw [translated_axis d S M dim pos i b hb]
      exact affine_projector d S M i (show 0 < a₀ g.val from g.property).ne'
    change (t₀ (rd g)).val.symm (p₀ g.val) = e 2
    rw [← eq]
    exact (t₀ (rd g)).val.symm_apply_apply _⟩)
  invFun y := ⟨t₀ y.1 * y.2.val,
    (projected_chart d S M i _ _ (chart_action d S M dim pos i b hb y.1 y.2)).1⟩
  left_inv g := Subtype.ext (mul_inv_cancel_left _ _)
  right_inv y := by
    let g : U := ⟨t₀ y.1 * y.2.val,
      (projected_chart d S M i _ _ (chart_action d S M dim pos i b hb y.1 y.2)).1⟩
    have eq : rd g = y.1 := Subtype.ext
      (projected_chart d S M i _ _ (chart_action d S M dim pos i b hb y.1 y.2)).2
    refine Prod.ext eq (Subtype.ext ?_)
    change (t₀ (rd g))⁻¹ * (t₀ y.1 * y.2.val) = y.2.val
    rw [eq,inv_mul_cancel_left]
  continuous_toFun := by
    have c := chartRead_cont d S M i
    apply c.prodMk
    apply Continuous.subtype_mk
    exact (((section_ct d S M dim pos i).comp c).mul continuous_const).inv.mul continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (((section_ct d S M dim pos i).comp continuous_fst).mul continuous_const).mul
      (continuous_subtype_val.comp continuous_snd)

include dim pos hb in
theorem chart_simply : IsSimplyConnected U := by
  have : SimplyConnectedSpace K₀ := last_axis_simply d S M dim pos
  have : SimplyConnectedSpace X := line_simply d M i
  have : SimplyConnectedSpace (X × K₀) := TwoCharts.simply_prod
  exact (chartProduct d S M dim pos i b hb).toHomotopyEquiv.simplyConnectedSpace

end
end ACSP.Cayley.Double.Corner
