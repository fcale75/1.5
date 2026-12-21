import ACSP.RealCornerNormal
import ACSP.RealCornerOrbit
import ACSP.RealAlbertFive

/-! # Orthogonal complements of subspaces of the five-space -/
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
local notation "X" => cornerSphere M W
local notation "E" => frameFix d S W


open Hermitian TwoCharts
include pos in
theorem unit_extension {U : Submodule ℝ (ℝ × O)} (lt : W < U) :
    ∃ x : X, x.val.val ∈ U ∧ x.val.val ∉ W := by
  have dis : Disjoint W N := by
    apply Submodule.disjoint_def.mpr
    intro v hv hn
    by_contra ne
    exact (form_positive M pos _ ne).ne' (hn v hv)
  have full : W ⊔ N = ⊤ := by
    have r : LinearMap.BilinForm.IsRefl Q := by
      intro v w h
      exact (form_symm M w v).trans h
    exact ((LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint r).mpr dis).sup_eq_top
  obtain ⟨v,hv,nv⟩ := Set.not_subset.mp lt.not_ge
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp
    (show v ∈ W ⊔ N by rw [full]; exact Submodule.mem_top)
  have bu : b ∈ U := by simpa using U.sub_mem hv (lt.le ha)
  have nb : b ≠ 0 := fun h => nv (by simpa [h] using ha)
  let z := normalizeCorner M b
  have hz : z ∈ N := (N).smul_mem _ hb
  have len := normalize_length M pos nb
  refine ⟨⟨⟨z,hz⟩,len⟩,U.smul_mem _ bu,fun h => ?_⟩
  change Q z z = 1 at len
  exact zero_ne_one ((hz z h).symm.trans len)

variable {D : Type} [NormedRing D] [StarRing D] [NormedAlgebra ℝ D]
    [FiniteDimensional ℝ D] [ContinuousStar D] (B : QuaternionModel ℝ D)
    (C : Coordinates ℝ D O)

omit [FiniteDimensional ℝ D] [ContinuousStar D] in
include B pos in
theorem cornerSphere_simply (sub : W ≤ cornerSpace C) : SimplyConnectedSpace X := by
  let f : D →ₗ[ℝ] (ℝ × O) := (0 : D →ₗ[ℝ] ℝ).prod C.incl
  have range (a : D) : f a ∈ N := by
    intro w hw
    rw [form_symm M]
    exact complement_orthogonal C M a w (sub hw)
  have inj : Function.Injective (f.codRestrict N range) := by
    intro a b eq
    have h : C.incl a = C.incl b := congrArg Prod.snd (congrArg Subtype.val eq)
    exact congrArg Prod.fst ((C.pair_incl a).symm.trans ((congrArg C.pair h).trans (C.pair_incl b)))
  have le := LinearMap.finrank_le_finrank_of_injective inj
  rw [Arithmetic.RealIsometries.dimension B] at le
  let A : PositiveForm N := {
    q := fun x => Q x.val x.val
    ct := (continuous_corner_form M).comp continuous_subtype_val
    pos := fun x hx => form_positive M pos _ (fun h => hx (Subtype.ext h))
    scale := by
      intro t x
      simp only [Submodule.coe_smul_of_tower,map_smul,LinearMap.smul_apply,smul_eq_mul,
        pow_two,mul_assoc] }
  exact A.simply (le_trans (by decide : 3 ≤ 4) le)

end
end ACSP.Cayley.Double.Corner
