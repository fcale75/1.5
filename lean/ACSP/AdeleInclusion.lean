import ACSP.ReadAdeleFrame

/-!
# The inclusion outside t for a rational unitary frame

Both groups are closures of rational points. Write the quaternionic
entries in the unitary frame and conversely in the standard basis.
These operations are continuous in the adelic topology.
-/
namespace ACSP.Arithmetic.AmbientPlane.LocalActions
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter
open scoped NumberField.AdeleRing Quaternion
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ} {M : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {Y : AmbientPlane B d M} (Q : Y.LocalActions)
local notation "Pl" => HeightOneSpectrum (𝓞 F)

open Detection Auxiliary Picard.Sim
variable {t : ℕ} [Fact t.Prime] (s : SplitAt F t)
    (v : (F →ₐ[ℚ] ℚ_[t]) → Place B ℚ_[t]) (hv : ∀ i, (v i).σ = i.toRingHom)
local notation "I" => F →ₐ[ℚ] ℚ_[t]
local notation "Λ" => Q.aboveSplit s v hv

attribute [local instance] Away.hausdorff

set_option maxHeartbeats 1200000 in
theorem away_inclusion (std : Q.standard) (z : B.PlaneFrame d) :
    Away.Inclusion z t (Arithmetic.diagonal
      ((Λ).family.bundle.outside.comp Y.diagonal) (specialGroup z)) := by
  let ρ := (Λ).family.bundle.outside.comp Y.diagonal
  let L := adelic ρ (specialGroup z)
  let i : L → Entry → 𝔸ᶠ[F] := fun x => Q.adelicEntries std x.val
  have ci : IsClosedEmbedding i := (Q.adelicEntries_closed std).comp
    (IsClosedEmbedding.subtypeVal (p := fun x => x ∈ L) (Subgroup.isClosed_topologicalClosure _))
  have eq (y : specialGroup z) :
      i (Arithmetic.diagonal ρ (specialGroup z) y) = Away.rowValues z t y :=
    funext fun p => Q.entries_outside s v hv std y.val p.1 p.2
  apply Away.inclusion_of_coordinates z _ (diagonal_dense _ _) ci Away.record_closed
    ((Away.readFrame_ct z).comp ci.continuous) (Away.recoverFrame_ct z)
  · intro y
    rw [Function.comp_apply,eq]
    exact Away.readFrame_rows z t y
  intro y
  rw [eq]
  exact Away.recoverFrame_rows z t y

end
end ACSP.Arithmetic.AmbientPlane.LocalActions
