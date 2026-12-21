import ACSP.RealAlbertOverlap
import ACSP.ThreeOpenCharts
import ACSP.RealAlbertPositivity

/-! # Simple connectedness at every real place for the Albert group -/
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

variable (d S)
local notation "U" => openChart d S M

include dim pos in
theorem positive_simply (hd : 0 < d.val) : SimplyConnectedSpace G := by
  have chart (i : Fin 3) : IsSimplyConnected (U i) := by
    obtain ⟨b,hb⟩ := switch_axis d S M dim pos i hd
    exact chart_simply d S M dim pos i b hb
  have cover (g : G) : g ∈ U 0 ∨ g ∈ U 1 ∨ g ∈ U 2 := by
    change 0 < coeffAt d S M 0 g ∨ 0 < coeffAt d S M 1 g ∨ 0 < coeffAt d S M 2 g
    by_contra! h
    linarith [trace_point d S M g]
  let x : lineDomain d M 2 := ⟨fun _ => 1,positive_domain d M pos 2 hd _ rfl⟩
  let o := sectionAt d S M dim pos 2 x
  have mem (j : Fin 3) : o ∈ U j :=
    (chart_test d S M pos 2 hd o x (section_axis d S M dim pos 2 x) j).mpr one_ne_zero
  exact TwoCharts.three_charts (chart_open d S M 0) (chart_open d S M 1) (chart_open d S M 2)
    cover (chart 0) (chart 1) (chart 2)
    (chart_overlap d S M dim pos 0 hd 1 (by decide))
    (chart_overlap d S M dim pos 0 hd 2 (by decide))
    (chart_overlap d S M dim pos 1 hd 2 (by decide)) o (mem 0) (mem 1) (mem 2)

include dim pos in
theorem real_simply : SimplyConnectedSpace G := by
  rcases lt_or_gt_of_ne d.ne_zero with neg | hd
  · have h := chart_simply d S M dim pos 2 1 rfl
    rw [negative_chart d S M pos neg] at h
    have : SimplyConnectedSpace (Set.univ : Set G) := h
    exact (Homeomorph.Set.univ G).symm.toHomotopyEquiv.simplyConnectedSpace
  exact positive_simply d S M dim pos hd

end
end ACSP.Cayley.Double.Corner

namespace ACSP.Cayley.Double.RealFiber
open Module NumberField
open scoped Matrix Matrix.Norms.Elementwise LocalAlbert
noncomputable section
attribute [local instance] LocalAlbert.group
variable {F V : Type} [Field F] [NumberField F] [NonAssocRing V] [Module F V] [StarRing V]
    [IsScalarTower F V V] [SMulCommClass F V V] [Nontrivial V] [FiniteDimensional F V]
    (M : Composition F V) (τ : F →+* ℝ) (pos : ∀ x : V, x ≠ 0 → 0 < τ (M.norm x))

include pos in
theorem simply (dim : finrank F V = 8) (d : Fˣ) :
    SimplyConnectedSpace ((completed M τ).points d) :=
  Corner.real_simply _ _ (completed M τ).N ((completed M τ).dim.symm.trans dim)
    (norm_positive M τ pos)

end
end ACSP.Cayley.Double.RealFiber
