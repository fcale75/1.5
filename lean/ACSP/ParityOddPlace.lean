import ACSP.ParityResidue

/-! # The odd local factor for prescribed characters on the congruence subgroup -/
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


def place (odd : (2 : 𝓞 F) ∉ v.asIdeal) : Balls.OddPlace P.norms.ν.ker (Coeff 2) J.points.normOne.range where
  P := Kᵥ
  O := (Oᵥ).toSubring
  π := uniformizer v
  int := (small v).le
  val := (Oᵥ).mem_or_inv_mem
  large := large v
  F := κᵥ
  finite := residueFinite v
  red := residue (Oᵥ)
  onto := residue_surjective (R := Oᵥ)
  ker x := (LocalGroups.Norms.uniformizer_residue v _ (value v) x).mpr
  ψ x := ((character v odd).choose x).toMul
  add x y := congrArg Additive.toMul ((character v odd).choose.map_add x y)
  nt := ⟨1,(character v odd).choose_spec.1⟩
  card := by
    let _ := residueFinite v
    rw [← Nat.card_eq_fintype_card]
    exact (character v odd).choose_spec.2
  i := secondLine c d J
  strong := strong_second J d c

theorem prime (hp : v.asIdeal.absNorm.Prime) :
    (Fintype.card (place J d c odd).F).Prime := by
  rw [← Nat.card_eq_fintype_card]
  change (Nat.card κᵥ).Prime
  rwa [LocalHamilton.residue_card]

theorem rational_uniformizer (e : v.asIdeal.ramificationIdx ℤ = 1)
    (f : v.asIdeal.inertiaDeg ℤ = 1) :
    (place J d c odd).π.val = (Fintype.card (place J d c odd).F : (place J d c odd).P) := by
  rw [← Nat.card_eq_fintype_card]
  change (uniformizer v).val = (Nat.card κᵥ : Kᵥ)
  rw [LocalHamilton.residue_card,norm_prime,f,pow_one]
  exact (prime_generator v).choose_spec.2 e

theorem zero : (place J d c odd).red ⟨_,(place J d c odd).int⟩ = 0 :=
  (LocalHamilton.small v ⟨_,(small v).le⟩).mpr (small v)

theorem units (x : (place J d c odd).O) : (place J d c odd).red x ≠ 0 → IsUnit x :=
  (residue_ne_zero_iff_isUnit (R := Oᵥ) x).mp

variable (β : Dˣ) (h : integralGL (Oᵥ).toSubring (twistMatrix J c d β))

def determinant (β : Dˣ) (h : integralGL (Oᵥ).toSubring (twistMatrix J c d β)) :
    (Oᵥ)ˣ := by
  let a := GeneralLinearGroup.det (twistMatrix J c d β)
  exact ⟨⟨a.val,h.det.1⟩,⟨a.inv,h.det.2⟩,Subtype.ext a.val_inv,Subtype.ext a.inv_val⟩

def matrix (h : integralGL (Oᵥ).toSubring (twistMatrix J c d β)) : (place J d c odd).MatrixAt (twistBy J β) where
  B := twistMatrix J c d β
  p := conjugateSL (twistMatrix J c d β)
  comm := twistBy_second J c d β
  conj := conjugateSL_matrix _
  integral := h.1
  a := determinant J d c β h
  det := rfl

end AtOdd

end FiniteIsometries
end
end ACSP.Arithmetic

