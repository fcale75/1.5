import ACSP.CompletionGalois
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.Analysis.Normed.Group.Ultra

/-! # Inertia and finite sets of integral elements -/
namespace ACSP.LocalInertia
open Filter Topology IsUltrametricDist
noncomputable section
variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]

local notation "Ω" => AlgebraicClosure K
local notation "G" => Gal(AlgebraicClosure K/K)

@[instance_reducible] def closureNorm : NormedField Ω :=
  spectralNorm.normedField K Ω
attribute [local instance] closureNorm

theorem ultra : IsUltrametricDist Ω :=
  isUltrametricDist_of_forall_norm_add_le_max_norm isNonarchimedean_spectralNorm
attribute [local instance] ultra

theorem norm_act (g : G) (x : Ω) : ‖g x‖ = ‖x‖ :=
  (spectralNorm_eq_of_equiv g x).symm

theorem norm_base (x : K) : ‖algebraMap K Ω x‖ = ‖x‖ :=
  spectralNorm_extends x

omit [CompleteSpace K] [IsUltrametricDist K] in
theorem near_action (g : G) (x : Ω) : ∀ᶠ h : G in 𝓝 g, h x = g x := by
  have a := (stabilizer_isOpen_of_isIntegral (K := K) x).mem_nhds
    (show g⁻¹*g ∈ MulAction.stabilizer G x by rw [inv_mul_cancel]; exact Subgroup.one_mem _)
  filter_upwards [(continuous_const.mul continuous_id).continuousAt a] with h hh
  change g.symm (h x) = x at hh
  exact g.symm_apply_eq.mp hh

def fixing (S : Set Ω) : Subgroup G where
  carrier := {g | ∀ x ∈ S, ‖g x - x‖ < 1}
  one_mem' := fun x _ => by change ‖x - x‖ < 1; simp
  mul_mem' := by
    intro g h hg hh x hx
    change ‖g (h x) - x‖ < 1
    rw [← sub_add_sub_cancel (g (h x)) (g x) x]
    apply (norm_add_le_max _ _).trans_lt
    rw [← map_sub,norm_act]
    exact max_lt (hh x hx) (hg x hx)
  inv_mem' := by
    intro g hg x hx
    change ‖g.symm x - x‖ < 1
    rw [← norm_act g,map_sub,AlgEquiv.apply_symm_apply,norm_sub_rev]
    exact hg x hx

def inertia (K : Type) [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K] : Subgroup Gal(AlgebraicClosure K/K) :=
  fixing {x : AlgebraicClosure K | ‖x‖ ≤ 1}

theorem finite_choice [CharZero K] (y : Ω) (hy : ∀ g ∈ inertia K, g y = y) :
    ∃ S : Finset Ω, (∀ a ∈ S, ‖a‖ ≤ 1) ∧
      IsOpen (fixing (S : Set Ω) : Set G) ∧ ∀ g ∈ fixing (S : Set Ω), g y = y := by
  let U := fun a : Ω => {g : G | 1 ≤ ‖g a - a‖}
  have op (a : Ω) : IsOpen (U a) := by
    apply isOpen_iff_mem_nhds.mpr
    intro g hg
    filter_upwards [near_action g a] with h he
    change 1 ≤ ‖h a - a‖
    rw [he]
    exact hg
  have cp : IsCompact {g : G | g y ≠ y} := by
    apply IsClosed.isCompact
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro g hg
    filter_upwards [near_action g y] with h he
    exact fun hn => hg (fun e => hn (he.trans e))
  obtain ⟨s,hs,fin,cover⟩ := cp.elim_finite_subcover_image (b := {a : Ω | ‖a‖ ≤ 1})
    (c := U) (fun a _ => op a) (by
      intro g hg
      by_contra h
      apply hg
      apply hy
      exact fun a ha => lt_of_not_ge fun le =>
        h (Set.mem_iUnion₂.mpr ⟨a,ha,le⟩))
  refine ⟨fin.toFinset,fun a ha => hs (fin.mem_toFinset.mp ha),?_,?_⟩
  · apply Subgroup.isOpen_of_mem_nhds (g := (1 : G))
    filter_upwards [(eventually_all_finite fin).mpr (fun a _ => near_action (1 : G) a)] with g hg
    intro a ha
    rw [hg a (fin.mem_toFinset.mp ha)]
    change ‖a - a‖ < 1
    simp
  · intro g hg
    by_contra hn
    obtain ⟨a,ha,le⟩ := Set.mem_iUnion₂.mp (cover hn)
    exact (hg a (fin.mem_toFinset.mpr ha)).not_ge le

end
end ACSP.LocalInertia
