import ACSP.RealAlbertChart
import ACSP.RealAlbertCharts

/-! # Overlap of two affine charts for the compact real Albert group -/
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

open Set Topology
local notation "U" => openChart d S M i
local notation "K₀" => lastFix d S

include dim pos in
theorem punctured_chart (hd : 0 < d.val) (j : Fin 3) (ne : i ≠ j) :
    IsPathConnected {x : X | x.val j ≠ 0} := by
  let Z := (↑({(0 : O)}ᶜ : Set O))
  have big : 1 < Module.rank ℝ O := by rw [← finrank_eq_rank,dim]; norm_num
  have : PathConnectedSpace Z := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_compl_singleton_of_one_lt_rank big 0)
  let v (p : Z × V) (k : Fin 3) := if i = k then (1:O) else if j = k then p.1.val else p.2 k
  let f (p : Z × V) : X := ⟨v p,positive_domain d M pos i hd _ (by simp [v])⟩
  have c : Continuous f := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro k
    by_cases a : i = k
    · simp [v,a,continuous_const]
    by_cases b : j = k
    · simp only [v,ite_eq_right a,ite_eq_left b]
      exact continuous_subtype_val.comp continuous_fst
    simp only [v,ite_eq_right a,ite_eq_right b]
    exact (continuous_apply _).comp continuous_snd
  have eq : Set.range f = {x : X | x.val j ≠ 0} := by
    ext x
    constructor
    · rintro ⟨p,rfl⟩
      change v p j ≠ 0
      simpa only [v,ite_eq_right ne,ite_true] using (show p.1.val ≠ 0 from p.1.property)
    intro h
    refine ⟨(⟨x.val j,h⟩,x.val),Subtype.ext ?_⟩
    funext k
    change v _ k = _
    by_cases a : i = k
    · subst k
      simp [v,x.property.1]
    by_cases b : j = k
    · subst k
      simp [v,ne]
    simp [v,a,b]
  rw [← eq]
  exact isPathConnected_range c

include dim pos in
theorem chart_overlap (hd : 0 < d.val) (j : Fin 3) (ne : i ≠ j) :
    IsPathConnected (U ∩ openChart d S M j) := by
  obtain ⟨b,hb⟩ := switch_axis d S M dim pos i hd
  let f := chartProduct d S M dim pos i b hb
  have : SimplyConnectedSpace K₀ := last_axis_simply d S M dim pos
  have k : IsPathConnected (Set.univ : Set K₀) := pathConnectedSpace_iff_univ.mp inferInstance
  have both := (punctured_chart d M dim pos i hd j ne).prod k
  have a := (f.isPathConnected_preimage.mpr both).image continuous_subtype_val
  convert a using 1
  ext g
  constructor
  · rintro ⟨hi,hj⟩
    refine ⟨⟨g,hi⟩,⟨?_,Set.mem_univ _⟩,rfl⟩
    exact (chart_test d S M pos i hd g (chartRead d S M i ⟨g,hi⟩)
      (affine_projector d S M i (show 0 < a₀ g from hi).ne').symm j).mp hj
  rintro ⟨g,hg,rfl⟩
  exact ⟨g.property,(chart_test d S M pos i hd g.val (chartRead d S M i g)
    (affine_projector d S M i (show 0 < a₀ g.val from g.property).ne').symm j).mpr hg.1⟩

end
end ACSP.Cayley.Double.Corner
