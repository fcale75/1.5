import ACSP.TheoremBOddPlace
import ACSP.DihedralSignatureArithmetic

/-! # The odd-place argument of Theorem B at the chosen arithmetic level -/
namespace ACSP.Arithmetic.Dihedral
open Hermitian Hermitian.QuaternionModel Module Kernel Topology Sp
open NumberField IsDedekindDomain
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
noncomputable section
variable {F D V : Type} [Field F] [NumberField F] [IsTotallyReal F]
    [DivisionRing D] [StarRing D] [Algebra F D] [CharZero D]
    [AddCommGroup V] [Module D V] [FiniteDimensional D V]
    {B : QuaternionModel F D} {H : Form D V} {σ : F →+* ℝ} {u : V} {a : F}
    (sig : Signature H σ u a) (hd : B.definite) {m : ℕ} (dim : 3 + m = finrank D V)
local notation "L" => FiniteIsometries.groups B (sig.diagonal m)
local notation "δ" => FiniteIsometries.diagonal B (sig.diagonal m)
local notation "law" => PositiveNorms.model (QuadraticForms.reduced_norm F) hd σ
local notation "ρ" => isometryDiagonal sig law dim
set_option maxHeartbeats 4600000
open FiniteIsometries QuadraticForms
local instance : Fact (∀ r : F, r ^ 2 ≠ B.a + 0*r) := B.field_condition

theorem odd_invariance (w : RamifiedPrime B)
    (central : TheoremB.arithmeticC F) (surface : TheoremB.spectralInputs F)
    (transfer : TheoremB.oddPlaceInputs F)
    (U : OpenSubgroup (L).H) (cp : IsCompact (U : Set (L).H)) :
    PrimeInvariance (ρ) U := by
  let c := Units.mk0 a sig.nonzero
  have sign : singleNegative σ c := ⟨sig.2.1,sig.other⟩
  obtain ⟨_,art,surf⟩ := surface.geometric.picard.surfaces
  obtain ⟨ball⟩ := Picard.BallCoordinates.exists_of_signs
    (a := B.a) (c := c) (fun ν => (hd ν).1) sign.1
  obtain ⟨tower,van⟩ := surf σ c sign _ ball
  have sep := (ball.surface (tower.compared art van)).infinite.analytic.separation sig.2.1 sig.other
  have tests := (transfer B hd w law).hilbert.transfer.inertial.translations hd
  have h := odd_translation_invariance sig dim hd w
    ((from_affine B _ (central.central _ _ _ _)).rank hd)
    ((from_affine B _ (central.central _ _ _ _)).rank hd) sep tests U cp
  obtain ⟨full,perf⟩ := signature_arithmetic sig law dim hd
  exact ⟨perf,full,fun ℓ _ =>
    invariant_in_coordinates (δ) U cp (sig.coordinates law dim).symm (h.prime ℓ)⟩

end
end ACSP.Arithmetic.Dihedral
