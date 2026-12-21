import ACSP.HamiltonOddPoints

/-! # Removing the odd primes from the denominator of an isometry -/
namespace ACSP.Arithmetic.HamiltonSplit
open Hermitian Hermitian.QuaternionModel Hermitian.QuaternionModel.Hamilton Module Topology
open NumberField IsDedekindDomain Filter Inversion.Integrality
open scoped Quaternion Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper

variable {F D I J : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {B : QuaternionModel F D} {d : I → Fˣ}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "L" => FiniteIsometries.groups B d
local notation "δ" => FiniteIsometries.diagonal B d
local notation "Mat" => Matrix (I × J) (I × J) Rational
local notation "G" => Form.group (hermitian d B)
open Inversion Sp Sp.Parameter Matrix
variable {W : Type} [Ring W]

variable {S : Choices B d} {ρ : (B.hermitian d).group →* W} {O : Subring W}
    {k Z X : Type} [Field k] [AddCommGroup Z] [Module k Z] [AddCommGroup X]
    {T : TateLevels F I k Z X}


namespace PointAction
variable (D₀ : PointAction T S ρ O) (coords : TorsionCoordinates T)

include D₀ coords in
theorem kills (g : G) (a : OddIndex) (clear : S.Clears ((δ) g) a)
    {p : ℕ} (hp : p.Prime) (odd : Odd p) (m : ℕ) (h : (p*m*a.n) • ρ g ∈ O)
    (x : X) (hx : p • x = 0) : D₀.ev ⟨_,h⟩ x = 0 := by
  obtain ⟨s,y,hy,rfl⟩ := coords p hp odd x hx
  rw [map_sum]
  exact Finset.sum_eq_zero fun v hv => D₀.kills_local g a clear p m h v _ (hy v hv)

variable [Module ℚ W] (full : Submodule.span ℚ (O : Set W) = ⊤)

include D₀ coords full in
theorem clears (g : G) (a : OddIndex) (clear : S.Clears ((δ) g) a)
    (p : ℕ) (hp : p.Prime) (odd : Odd p) :
    a.n • ρ g ∈ atPrime O.toAddSubgroup p := by
  apply test_denominator O.toAddSubgroup hp _ (denominator O.toAddSubgroup full _)
  intro m h
  rw [← mul_smul] at h
  obtain ⟨z,hz⟩ := D₀.divide p hp odd ⟨_,h⟩ (D₀.kills coords g a clear hp odd m h)
  change (p*m*a.n) • ρ g = p • z.val at hz
  rw [mul_smul,mul_smul] at hz
  rw [← Nat.cast_smul_eq_nsmul ℚ,← Nat.cast_smul_eq_nsmul ℚ p z.val] at hz
  rw [smul_right_injective W (Nat.cast_ne_zero.mpr hp.ne_zero : (p : ℚ) ≠ 0) hz]
  exact z.property

def tests (D₀ : PointAction T S ρ O) (coords : TorsionCoordinates T)
    (full : Submodule.span ℚ (O : Set W) = ⊤) : OddTateTests S ρ O where
  toOddTests := primeTests O
  tate := D₀.clears coords full

end PointAction


end
end ACSP.Arithmetic.HamiltonSplit

