import ACSP.RealAlbertRead
import ACSP.AlbertAxisSign

/-! # The real affine charts in the compact and indefinite cases -/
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

include pos in
theorem negative_chart (neg : d.val < 0) : openChart d S M 2 = Set.univ := by
  have h (ν : ℝ →+* ℝ) (x : O) (hx : x ≠ 0) : 0 < ν (M.norm x) := by
    have q := pos x hx
    rw [← Real.sq_sqrt q.le,map_pow]
    exact sq_pos_of_ne_zero ((map_ne_zero ν).mpr (Real.sqrt_pos.mpr q).ne')
  apply Set.eq_univ_of_forall
  intro g
  exact lt_of_lt_of_le zero_lt_one (axis_lower M (RingHom.id ℝ) h neg g)

theorem positive_weights (hd : 0 < d.val) : 0 < w₀ := by
  fin_cases i <;> simp [weights,hd]

omit [FiniteDimensional ℝ O] in
include pos in
theorem positive_length (hd : 0 < d.val) (x : V) (xi : x i = 1) : 0 < L x := by
  have n (a : O) : 0 ≤ M.norm a := by
    by_cases h : a = 0
    · rw [h,show M.norm 0 = 0 by simpa using M.norm_smul 0 0]
    exact (pos a h).le
  refine Finset.sum_pos' (fun j _ => mul_nonneg (positive_weights d j hd).le (n _))
    ⟨i,Finset.mem_univ _,mul_pos (positive_weights d i hd) (pos _ ?_)⟩
  rw [xi]
  exact one_ne_zero

omit [FiniteDimensional ℝ O] in
include pos in
theorem positive_domain (hd : 0 < d.val) (x : V) (xi : x i = 1) : x ∈ X :=
  ⟨xi,div_pos (positive_length d M pos i hd x xi) (positive_weights d i hd)⟩

include dim pos in
theorem switch_axis (hd : 0 < d.val) : ∃ b : G, b.val (e 2) = e i := by
  let x : X := ⟨fun _ => 1,positive_domain d M pos i hd _ rfl⟩
  let y : lineDomain d M 2 := ⟨fun _ => 1,positive_domain d M pos 2 hd _ rfl⟩
  let b := sectionAt d S M dim pos 2 y
  refine ⟨(σ x)⁻¹ * b,?_⟩
  change (σ x).val.symm (b.val (e 2)) = _
  apply (σ x).val.symm_apply_eq.mpr
  apply Subtype.ext
  exact (section_axis d S M dim pos 2 y).trans (section_axis d S M dim pos i x).symm

omit [FiniteDimensional ℝ O] in
include pos in
theorem chart_test (hd : 0 < d.val) (g : G) (x : X)
    (eq : (p₀ g).val = P x.val) (j : Fin 3) :
    g ∈ openChart d S M j ↔ x.val j ≠ 0 := by
  change 0 < coeffAt d S M j g ↔ _
  rw [coeff_projector d S M eq]
  constructor
  · intro h z
    rw [z,show M.norm 0 = 0 by simpa using M.norm_smul 0 0,mul_zero] at h
    exact (lt_irrefl _ h)
  exact fun h => mul_pos (div_pos (positive_weights d j hd)
    (positive_length d M pos i hd _ x.property.1)) (pos _ h)

end
end ACSP.Cayley.Double.Corner
