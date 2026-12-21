import ACSP.ParityOddPlace
import ACSP.PrincipalTwoOpen

/-! # Depth 2m+2 in the local group of quaternion units -/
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


variable (v)

def power (n : ℕ) : (v.adicCompletionIntegers F).toSubring :=
  (⟨_,(small v).le⟩ : (v.adicCompletionIntegers F).toSubring)^n

private theorem unit_of_zero {K k : Type} [Field K] [Field k] {O : Subring K}
    (ρ : O →+* k) (units : ∀ a, ρ a ≠ 0 → IsUnit a) (b : O) (z : ρ b = 0) (n : ℕ) :
    GLTwo.InvertibleLevel (b^(n+1)) := by
  intro X
  have sm : ρ.mapMatrix (b^(n+1) • X) = 0 := by
    ext i j
    change ρ (b^(n+1) * X i j) = 0
    rw [map_mul,map_pow,z,zero_pow (Nat.succ_ne_zero _),zero_mul]
  apply (isUnit_iff_isUnit_det _).mpr
  apply units
  rw [RingHom.map_det,map_add,map_one,sm,add_zero,det_one]
  exact one_ne_zero

theorem power_unit (n : ℕ) : GLTwo.InvertibleLevel (power v (n+1)) :=
  unit_of_zero (O := (Oᵥ).toSubring) (residue (Oᵥ))
    (fun a => (residue_ne_zero_iff_isUnit (R := Oᵥ) a).mp)
    ⟨_,(small v).le⟩ ((LocalHamilton.small v _).mpr (small v)) n

variable (m : ℕ)

def principal : OpenSubgroup (GL (Fin 2) Kᵥ) where
  toSubgroup := GLTwo.principal (power v (2*m+1+1)) (power_unit v _)
  isOpen' := GLTwo.opened _ (Valued.isOpen_integer _) (pow_ne_zero _ (uniformizer v).ne_zero)

theorem principal_compact : IsCompact (principal v m : Set (GL (Fin 2) Kᵥ)) := by
  have : CompactSpace (Oᵥ).toSubring := FiniteIdeles.local_compact v
  exact isCompact_iff_compactSpace.mpr (GLTwo.compact (power_unit v _))

theorem principal_normalized (h : GL (Fin 2) Kᵥ) (X : GLTwo.Bin (Oᵥ))
    (eq : h.val = entry (power v (2*m+1)) X) :
    h ∈ Subgroup.normalizer (principal v m : Set (GL (Fin 2) Kᵥ)) := by
  let g := (power_unit v (2*m) X).unit
  have hg : h = GLTwo.integral (Oᵥ).toSubring g := Units.ext eq
  rw [hg]
  exact GLTwo.normalize (power_unit v _) _

variable {v}

def localLevel (m : ℕ) : OpenSubgroup (L.G v) where
  toSubgroup := (principal v m).toSubgroup.comap (secondGL c d J).chart.symm.toMonoidHom
  isOpen' := (principal v m).isOpen.preimage (secondGL c d J).chart.symm.continuous

theorem compact_local : IsCompact (localLevel J d c m : Set (L.G v)) :=
  (secondGL c d J).chart.symm.toHomeomorph.isCompact_preimage.mpr (principal_compact v m)

end AtOdd

end FiniteIsometries
end
end ACSP.Arithmetic

