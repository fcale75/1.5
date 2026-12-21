import ACSP.AffineArithmeticLattice

/-! # Centrality stated entirely on the rational group

Invert v in addition to the archimedean places. The arithmetic topology
has as a basis the finite index subgroups of an S-arithmetic subgroup.
The congruence kernel consists of elements in the closure of the principal
congruence set for every positive integer modulus. -/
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

def arithmeticCentrality (σ : F →+* ℝ) : Prop :=
  2 ≤ Fintype.card I → ScalarPoints.AffineForm a b d → ScalarPoints.GeometricTypeC a b d →
  Nonempty (ScalarPoints.SplitLine (σ a) (σ b) (localDiagonal d σ)) →
  ∀ v : Pl, let s := algebraMap F (v.adicCompletion F)
    Nonempty (ScalarPoints.SplitLine (s a) (s b) (localDiagonal d s)) →
    ∀ Γ : Subgroup (QF).group,
      (∃ n, rationalLevel d a b v n ⊆ (Γ : Set (QF).group)) →
      (Γ : Set (QF).group) ⊆ rationalLevel d a b v 1 →
      ∀ {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
        [T2Space E] [LocallyCompactSpace E] (i : (QF).group →* E),
        DenseRange i → ArithmeticBasis Γ i →
        ∀ x : E, (∀ n, x ∈ closure (i '' rationalLevel d a b v n)) → x ∈ Subgroup.center E

theorem arithmeticCentrality.central {σ : F →+* ℝ} (h : arithmeticCentrality d a b σ) :
    centrality d a b σ := by
  intro size aff typ real v s fin
  let _ := TopologicalSpace.induced (coord) inferInstance
  intro _
  let H := supported d a b v
  have hn : H.Normal := supported_normal d a b v
  have : IsClosed (H : Set (GA).group) := supported_closed d a b v
  obtain ⟨U,cp,sub⟩ := integral_open_exists d a b v
  have : TotallyDisconnectedSpace (GA).group := by
    have emb : IsClosedEmbedding (coord) := coordinates_closed d a b
    constructor
    exact isTotallyDisconnected_of_image emb.continuous.continuousOn emb.injective
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  have := away_disconnected U H cp
  let W := awayLevel U H
  let f := (QuotientGroup.mk' H).comp (mapToAdeles d a b)
  have cw : IsCompact (W : Set ((GA).group ⧸ H)) :=
    cp.image (show Continuous (QuotientGroup.mk' H) from QuotientGroup.continuous_mk)
  have := arithmetic_locally_compact f W cw
  obtain ⟨lo,hi⟩ := away_lattice_bounds d a b v U sub
  refine ⟨hn,U,cp,?_⟩
  intro x hx
  exact h size aff typ real v fin (lattice f W) lo hi (j f W)
    (rational_dense _ _) (arithmetic_basis f W cw) x ((away_kernel_levels d a b v U x).mp hx)

end Affine
end
end ACSP.Arithmetic.FiniteIsometries
