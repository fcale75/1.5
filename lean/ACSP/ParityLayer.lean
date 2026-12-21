import ACSP.ParityPrincipal
import ACSP.ParityScalar
import ACSP.BoxNormalizer

/-! # The first congruence layer above the chosen principal subgroup -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel Picard Depth ClassSet
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
open Module SplitUnitary Sp.Line HamiltonSplit
open scoped Quaternion NumberField.AdeleRing
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {P : LocalGroups.LocalNorms (F := F) L} {J : LocalAlgebras B P}
    {r v : HeightOneSpectrum (𝓞 F)}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
local notation "Dᵥ" => B.completed v
local notation "Kᵣ" => r.adicCompletion F
local notation "Dᵣ" => B.completed r
namespace FiniteIsometries
open AmbientPlane.LocalActions

open TwoLines FiniteIdeles

open IsLocalRing
local notation "κᵥ" => ResidueField (v.adicCompletionIntegers F)
namespace AtOdd
variable (J : LocalAlgebras B P) (d : Fin 3 → Fˣ) (c : Integral B v)
    (odd : (2 : 𝓞 F) ∉ v.asIdeal)


variable (m : ℕ)

theorem normalized (h : GL (Fin 2) Kᵥ) (X : GLTwo.Bin (Oᵥ))
    (eq : h.val = Picard.entry (power v (2*m+1)) X) :
    (secondGL c d J).chart h ∈ Subgroup.normalizer
      ((localLevel J d c m).toSubgroup : Set (L.G v)) := by
  let e : GL (Fin 2) Kᵥ ≃ₜ* L.G v := (secondGL c d J).chart
  apply (Subgroup.mem_normalizer_iff (G := L.G v) (g := e h)).mpr
  intro y
  change e.symm y ∈ principal v m ↔ e.symm (e h * y * (e h)⁻¹) ∈ principal v m
  rw [map_mul,map_mul,map_inv,ContinuousMulEquiv.symm_apply_apply]
  exact Subgroup.mem_normalizer_iff.mp (principal_normalized v m h X eq) _

theorem local_mem (h : GL (Fin 2) Kᵥ) :
    (secondGL c d J).chart h ∈ localLevel J d c m ↔
      ∃ Y : GLTwo.Bin (Oᵥ), h.val = Picard.entry (power v (2*m+1) * (⟨_,(small v).le⟩ : (Oᵥ).toSubring)) Y := by
  let e : GL (Fin 2) Kᵥ ≃ₜ* L.G v := (secondGL c d J).chart
  change e.symm (e h) ∈ principal v m ↔ ∃ Y : GLTwo.Bin (Oᵥ), h.val =
    Picard.entry (power v (2*m+1) * (⟨_,(small v).le⟩ : (Oᵥ).toSubring)) Y
  rw [ContinuousMulEquiv.symm_apply_apply]
  change (∃ Y : GLTwo.Bin (Oᵥ), h.val = Picard.entry (power v (2*m+1+1)) Y) ↔ _
  exact (congrArg (fun b => ∃ Y : GLTwo.Bin (Oᵥ), h.val = Picard.entry b Y)
    (pow_succ (⟨_,(small v).le⟩ : (Oᵥ).toSubring) (2*m+1))).to_iff

theorem at_level (X : L.Box) (eq : X.U v = localLevel J d c m) :
    Balls.PrincipalAt P.norms.ν.ker.subtype J.points.scalar X.level.toSubgroup
      (place J d c odd) m (secondGL c d J).factor.incl where
  onSL h g e := by
    have eh : h = SpecialLinearGroup.toGL g := Units.ext e
    rw [eh]
    exact second_SL c d J g
  norm h Y e := by
    apply X.incl_normalizes (v := v)
    rw [eq]
    exact normalized J d c m h Y e
  next h Y e := by
    apply (X.incl_mem (v := v) _).mpr
    rw [eq]
    exact (local_mem J d c m h).mpr ⟨Y,e⟩
  scalar := scalar_range J d c

end AtOdd

end FiniteIsometries
end
end ACSP.Arithmetic

