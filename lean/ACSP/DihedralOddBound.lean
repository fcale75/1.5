import ACSP.DihedralOddInvariance
import ACSP.DihedralMetaplecticOrder

/-! # Theorem B bounds the abelianization at the auxiliary level -/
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

theorem odd_bound (w : RamifiedPrime B)
    (central : TheoremB.arithmeticC F) (surface : TheoremB.spectralInputs F)
    (transfer : TheoremB.oddPlaceInputs F) (mp : TheoremB.allPlacesC F)
    (U : OpenSubgroup (L).H) (cp : IsCompact (U : Set (L).H)) :
    Nat.card (Ab (congruence (ρ) U cp).ker) ∣ 2 := by
  have : SecondCountableTopology (L).H := FiniteIsometries.second B (sig.diagonal m) U cp
  obtain ⟨⟨i⟩,_⟩ := (odd_invariance sig hd dim w central surface transfer U cp).order_two
    cp (metaplectic_order sig hd dim U cp mp)
  rw [Nat.card_congr i.toEquiv, Nat.card_zmod]

end
end ACSP.Arithmetic.Dihedral
