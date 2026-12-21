import ACSP.AffinePrincipalOutside

/-! # The S-arithmetic lattice and the kernel of congruence

The chosen arithmetic subgroup is integral outside v and contains a
principal congruence subgroup there. The kernel in the arithmetic
completion is exactly the intersection of the closures of those levels. -/
namespace ACSP.Arithmetic.FiniteIsometries
open Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain Filter Topology
open Hermitian.ScalarPoints.Equations
open scoped NumberField.AdeleRing
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
  Picard.Sim.Away.hausdorff Picard.Sim.Away.disconnected
variable {F I : Type} [Field F] [NumberField F] [Fintype I] [DecidableEq I]
  (d : I → Fˣ) (a b : F)
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "A" => 𝔸ᶠ[F]
local notation "GA" => herm a b d 𝔸ᶠ[F]
local notation "QF" => ScalarPoints.diagonal a b (RingHom.id F) d
local notation "coord" => entries (R := 𝔸ᶠ[F]) a b d
namespace Affine
set_option maxHeartbeats 1800000

variable (v : HeightOneSpectrum (𝓞 F))
local notation "H" => supported d a b v
local notation "V" => levelOutside d a b v
local notation "L" => rationalLevel d a b v
local notation "δ" => mapToAdeles d a b
local notation "q₀" => QuotientGroup.mk' (supported d a b v)

theorem integral_open_exists :
    letI := TopologicalSpace.induced (coord) inferInstance
    ∀ [IsTopologicalGroup (GA).group],
    ∃ U : OpenSubgroup (GA).group, IsCompact (U : Set (GA).group) ∧
      (U : Set (GA).group) ⊆ (V) 1 := by
  let _ := TopologicalSpace.induced (coord) inferInstance
  intro _
  have emb : IsClosedEmbedding (coord) := coordinates_closed d a b
  have : T2Space (GA).group := emb.toIsEmbedding.t2Space
  have : TotallyDisconnectedSpace (GA).group := by
    constructor
    exact isTotallyDisconnected_of_image emb.continuous.continuousOn emb.injective
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  obtain ⟨U,cp⟩ := level_exists d a b
  have : LocallyCompactSpace (GA).group := cp.locallyCompactSpace_of_mem_nhds_of_group
    (U.isOpen.mem_nhds U.one_mem)
  exact ClassSet.compact_level ((levelOutside_clopen d a b v 1).isOpen.mem_nhds
    ((levelOutside_separates d a b v 1).mpr (H).one_mem 1))

theorem away_lattice_bounds :
    letI := TopologicalSpace.induced (coord) inferInstance
    ∀ [IsTopologicalGroup (GA).group] [(H).Normal] (U : OpenSubgroup (GA).group),
      (U : Set (GA).group) ⊆ (V) 1 →
      let Γ := lattice ((q₀).comp (δ)) (awayLevel U (H))
      (∃ n, (L) n ⊆ (Γ : Set (QF).group)) ∧ (Γ : Set (QF).group) ⊆ (L) 1 := by
  let _ := TopologicalSpace.induced (coord) inferInstance
  intro _ _ U sub Γ
  obtain ⟨n,mem⟩ := principal_inside d a b v (awayLevel U (H))
  constructor
  · refine ⟨n,?_⟩
    rw [rationalLevel_eq]
    exact fun x hx => mem hx
  rw [rationalLevel_eq]
  rintro x ⟨y,hy,eq⟩
  exact (levelOutside_saturated d a b v y ((δ) x) (QuotientGroup.eq.mp eq) 1).mp (sub hy)

theorem away_kernel_levels :
    letI := TopologicalSpace.induced (coord) inferInstance
    ∀ [IsTopologicalGroup (GA).group] [(H).Normal] (U : OpenSubgroup (GA).group),
      let f := (q₀).comp (δ)
      let W := awayLevel U (H)
      ∀ x, x ∈ (p f W).ker ↔ ∀ n, x ∈ closure (j f W '' (L) n) := by
  let _ := TopologicalSpace.induced (coord) inferInstance
  intro _ _ U f W x
  simp only [rationalLevel_eq]
  exact kernel_by_levels (δ) (H) (j f W) (p f W) (rational_dense _ _)
    (projection_continuous _ _) (fun _ => rfl) (V) (levelOutside_clopen d a b v)
    (levelOutside_saturated d a b v) (levelOutside_separates d a b v) x

end Affine
end
end ACSP.Arithmetic.FiniteIsometries
