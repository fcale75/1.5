import ACSP.ParitySatake
import ACSP.TheoremBSpectral
import ACSP.BinaryStabilizerCentrality
import ACSP.FrameStrong
import ACSP.DiagonalSignature
import ACSP.OddTowerPlaneEntire

/-! # The Picard surface and the two arithmetic groups over a totally real field -/
namespace ACSP.Arithmetic.FiniteIsometries
open Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain HeightOneSpectrum
open Topology Filter OddDivision
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F D : Type} [Field F] [NumberField F] [IsTotallyReal F] [DivisionRing D]
    [StarRing D] [Algebra F D] {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    {σ : F →+* ℝ} {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {P : LocalGroups.LocalNorms (F := F) L} {J : LocalAlgebras B P}
local notation "Q₀" => IsometryFactors.actions (factors B d) (standard B d)
local notation "δ₀" => diagonal B d

structure PlaneInputs (d : Fin 3 → Fˣ) (J : LocalAlgebras B P) : Prop where
  data : SplitConductors d J
  strong : ((factors B d).actions (standard B d)).SplitStrong
  surf : ((factors B d).actions (standard B d)).Surfaces
  plane : ∀ w, CentralAway (diagonal B d) w
  smaller : ∀ w, CentralInSubgroup (diagonal B d) (B.stabilizer d) w
  pair : DenseRange (diagonal B (firstTwo d))
  dense : DenseRange (diagonal B d)

set_option maxHeartbeats 5500000 in
theorem plane_inputs (hd : B.definite) (law : B.NormTheorem)
    (neg : σ (d 0).val < 0) (pos : ∀ ν : F →+* ℝ, ν ≠ σ → 0 < ν (d 0).val)
    (h₁ : d 1 = 1) (h₂ : d 2 = 1)
    (central : TheoremB.arithmeticC F) (spectral : TheoremB.spectralInputs F)
    (data : SplitConductors d J) : PlaneInputs d J := by
  let _ := B.field_condition
  have : CharZero D := (RingHom.charZero_iff (algebraMap F D).injective).mp inferInstance
  have rest (ν : F →+* ℝ) (i : Fin 3) (ne : i ≠ 0) : 0 < ν (d i).val := by
    fin_cases i
    · exact (ne rfl).elim
    · simp [h₁]
    · simp [h₂]
  have sig := diagonal_signature (B := B) (d := d) hd 0 neg (rest σ)
    (fun ν ne i => by
      by_cases e : i = 0
      · subst i; exact pos ν ne
      exact rest ν i e)
  have plane := strong_indefinite (d := d) (i := 0) (j := 1) law neg (rest σ 1 (by decide))
  have pair := strong_indefinite (d := firstTwo d) (i := 0) (j := 1) law neg (rest σ 1 (by decide))
  have c := (from_affine B d (central.central _ _ _ σ)).rank hd
  have b := (from_affine B (firstTwo d) (central.central _ _ _ σ)).rank hd
  refine ⟨data,⟨(factors B d).strong_stabilizer_of_dense (standard B d) pair.dense,
    frame_approximation hd sig⟩,?_,
    central_at_finite_place B d σ law (i := 0) (j := 1) neg (rest σ 1 (by decide)) c,
    binary_centrality law neg (rest σ 1 (by decide)) b.pairs,pair.dense,plane.dense⟩
  obtain ⟨spec,art,surf⟩ := spectral.geometric.picard.surfaces
  obtain ⟨ball⟩ := Picard.BallCoordinates.exists_of_signs
    (a := B.a) (c := d 0) (fun ν => (hd ν).1) neg
  obtain ⟨tower,van⟩ := surf σ (d 0) ⟨neg,pos⟩ _ ball
  have sep := (ball.surface (tower.compared art van)).infinite.analytic.separation neg pos
  have unit := (sep.fixed neg pos).unitary (fun ν => (hd ν).1)
  exact AmbientPlane.LocalActions.surfaces ((factors B d).plane_standard (standard B d))
    (unit.surface hd sig)

end
end ACSP.Arithmetic.FiniteIsometries
