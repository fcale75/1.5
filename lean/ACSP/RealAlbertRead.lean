import ACSP.RealAlbertSection
import ACSP.RealAlbertColumn

/-! # The positive diagonal coefficient is the reciprocal of the normalized length -/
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

def openChart : Set G := {g | 0 < a₀ g}
local notation "U" => openChart d S M i

theorem chart_open : IsOpen U := isOpen_lt continuous_const (coeff_cont d S M i)

omit [FiniteDimensional ℝ O] in
theorem coeff_projector {g : G} {x : V} (eq : (p₀ g).val = P x) (j : Fin 3) :
    coeffAt d S M j g = ((H j).val / L x) * M.norm (x j) := by
  rw [coeffAt,eq,projector,Matrix.of_apply,M.norm_eq,smul_smul,scalar_re]

omit [FiniteDimensional ℝ O] in
theorem coeff_chart {g : G} {x : V} (eq : (p₀ g).val = P x) (xi : x i = 1) :
    a₀ g = w₀ / L x := by
  have one : M.norm 1 = 1 := by simpa using norm_scalar_one M 1
  rw [coeff_projector d S M eq,xi,one,mul_one]

theorem chart_mem {g : G} (h : g ∈ U) : x₀ g ∈ X := by
  have h₀ : 0 < a₀ g := h
  have xi := affine_one d S M i h₀.ne'
  have c := coeff_chart d S M i (affine_projector d S M i h₀.ne').symm xi
  exact ⟨xi,by rw [← inv_div,← c]; exact inv_pos.mpr h₀⟩

def chartRead (g : U) : X := ⟨x₀ g.val,chart_mem d S M i g.property⟩

theorem chartRead_cont : Continuous (chartRead d S M i) := by
  apply Continuous.subtype_mk
  apply continuous_iff_continuousAt.mpr
  intro g
  have h : 0 < a₀ g.val := g.property
  exact (affine_cont d S M i h.ne').comp (f := Subtype.val) continuous_subtype_val.continuousAt

omit [FiniteDimensional ℝ O] in
theorem projected_chart (g : G) (x : X) (eq : (p₀ g).val = P x.val) :
    g ∈ U ∧ x₀ g = x.val := by
  have c := coeff_chart d S M i eq x.property.1
  have h : 0 < a₀ g := by rw [c,← inv_div]; exact inv_pos.mpr x.property.2
  refine ⟨h,?_⟩
  funext j
  rw [affineColumn,eq,projector,Matrix.of_apply,x.property.1,star_one,mul_one,← c,
    inv_smul_smul₀ h.ne']

end
end ACSP.Cayley.Double.Corner
