import ACSP.AffineCentrality
import ACSP.AdeleBlocks
import ACSP.CompactLevel
import ACSP.IdeleTopology

/-! # Compact open levels for the affine equations over the finite adeles -/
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

open MvPolynomial

omit [Fintype I] [DecidableEq I] in
theorem polynomial_continuous (p : Poly F I) :
    Continuous (fun x : Vars I → A => aeval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [aeval_C]; exact continuous_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul,aeval_X]; exact hp.mul (continuous_apply i)

theorem coordinates_closed :
    letI := TopologicalSpace.induced (coord) inferInstance
    IsClosedEmbedding (coord) := by
  let _ := TopologicalSpace.induced (coord) inferInstance
  refine ⟨⟨IsInducing.induced _,entries_injective a b d⟩,?_⟩
  have eq : Set.range (coord) =
      ⋂ l : Eqs I, {x : Vars I → A | aeval x (equations a b d l) = 0} := by
    ext x
    rw [Set.mem_iInter]
    change _ ↔ ∀ l, aeval x (equations a b d l) = 0
    rw [solutions]
    constructor
    · rintro ⟨g,rfl⟩
      exact ⟨g,fun l => aeval_X _ _⟩
    rintro ⟨g,h⟩
    exact ⟨g,funext fun l => (h l).symm.trans (aeval_X _ _)⟩
  rw [eq]
  exact isClosed_iInter fun l => isClosed_eq (polynomial_continuous _) continuous_const

theorem level_exists :
    letI := TopologicalSpace.induced (coord) inferInstance
    ∀ [IsTopologicalGroup (GA).group], ∃ U : OpenSubgroup (GA).group, IsCompact (U : Set (GA).group) := by
  let _ := TopologicalSpace.induced (coord) inferInstance
  intro _
  have emb : IsClosedEmbedding (coord) := coordinates_closed d a b
  have : T2Space (GA).group := emb.toIsEmbedding.t2Space
  have : TotallyDisconnectedSpace (GA).group := by
    constructor
    exact isTotallyDisconnected_of_image emb.continuous.continuousOn emb.injective
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  have : LocallyCompactSpace A :=
    (FiniteIdeles.compact_integral F).locallyCompactSpace_of_mem_nhds_of_addGroup
      ((FiniteIdeles.open_integral F).mem_nhds (FiniteIdeles.integral F).one_mem)
  have : LocallyCompactSpace (GA).group := emb.locallyCompactSpace
  obtain ⟨U,cp,_⟩ := ClassSet.compact_level (show Set.univ ∈ 𝓝 (1 : (GA).group) from Filter.univ_mem)
  exact ⟨U,cp⟩

end Affine
end
end ACSP.Arithmetic.FiniteIsometries
