import ACSP.AlbertChartInterior

/-! # Density of the relative interior of the orbit -/
namespace ACSP.Cayley.Double.Corner
open Hermitian Arithmetic NumberField IsDedekindDomain Module Entries
open scoped Matrix Quaternion
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
local notation "K" => v.adicCompletion F
variable {O : Type} [NormedEntries O] [NormedSpace (v.adicCompletion F) O] [StarRing O]
    [IsScalarTower (v.adicCompletion F) O O] [SMulCommClass (v.adicCompletion F) O O]
    [Nontrivial O] [FiniteDimensional (v.adicCompletion F) O]
    {d : (v.adicCompletion F)ˣ} {S : ScalarStar (v.adicCompletion F) O}
    (M : Composition (v.adicCompletion F) O) (dim : finrank (v.adicCompletion F) O = 8)
    (nd : M.Nondegenerate)
local notation "G" => automorphisms (weights d) S
local notation "J" => space (weights d) S
local notation "e" => (fun i : Fin 3 => (axisIn i 1 : J))
local notation "R" => Orthogonal.reflect (form M)

open Matrix Coordinates Topology Filter
open scoped Matrix.Norms.Elementwise
local notation "W" => weights d

set_option maxHeartbeats 1500000 in
include dim nd in
theorem local_orbit_dense (N : Subgroup G) [N.Normal] (ax : reflection d S ∈ N)
    (g : G) {p : J → Prop} (h : ∀ᶠ t in 𝓝 (g.val (e 2)), p t) :
    ∃ a ∈ N, p (a.val (e 2)) ∧
      ∀ᶠ t in 𝓝 (a.val (e 2)), ∀ b : G, b.val (e 2) = t → ∃ c ∈ N, c.val (e 2) = t := by
  let t := fun i => M.re ((g.val (e 2)).val i i)
  have tr : t 0 + t 1 + t 2 = 1 := local_axis_trace v M g
  obtain ⟨i,ni⟩ : ∃ i, t i ≠ 0 := by
    by_contra! bad
    simp [bad] at tr
  obtain ⟨j,k,ji,ki,kj,all⟩ : ∃ j k : Fin 3, j ≠ i ∧ k ≠ i ∧ k ≠ j ∧
      ∀ l, l = i ∨ l = j ∨ l = k := by
    fin_cases i
    · exact ⟨1,2,by decide⟩
    · exact ⟨0,2,by decide⟩
    · exact ⟨0,1,by decide⟩
  let x := fun l => (g.val (e 2)).val l i
  let P := fun y : Fin 3 → O => (⟨projector M W y,projector_hermitian M y⟩ : J)
  obtain ⟨nl,eq⟩ := local_chart_column v M g i ni
  have ct : ContinuousAt P x := by
    apply IsInducing.subtypeVal.continuousAt_iff.mpr
    exact projector_cont M W nl
  rw [← show P x = g.val (e 2) from Subtype.ext eq] at h
  have near : ∀ᶠ y in 𝓝 x, p (P y) ∧ columnLength M W y ≠ 0 :=
    (ct.eventually h).and ((length_cont M W).continuousAt.eventually_ne nl)
  obtain ⟨y,⟨hp,ny⟩,yi,nj,gram⟩ := M.perturb_column dim nd ji ki kj near
  have real : y i = M.re (y i) • (1:O) := by rw [yi]; exact scalar_entry M (g.val (e 2)) i
  obtain ⟨a,ha,hit⟩ := local_chart_hit v M dim nd N ax all real ny nj gram
  refine ⟨a,ha,?_⟩
  rw [show a.val (e 2) = P y from Subtype.ext hit]
  obtain ⟨u,r,s⟩ := rescale_column v M y real (by rw [yi]; exact ni) ny nj gram
  exact ⟨hp,local_interior v M dim nd N ax (P y) all u r s⟩

end
end ACSP.Cayley.Double.Corner

