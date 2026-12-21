import ACSP.PrimeDenominator
import ACSP.HamiltonOrderAction
import ACSP.HamiltonTateLevels

/-! # Testing rational endomorphisms on the odd torsion points -/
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


def TorsionCoordinates (T : TateLevels F I k Z X) : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → ∀ x : X, p • x = 0 →
    ∃ (s : Finset (OddPlace F)) (y : ∀ v : OddPlace F, Vec I (FieldAt v)),
      (∀ v ∈ s, p • y v ∈ Sp.Parameter.lattice (ringAt v)) ∧ x = ∑ v ∈ s, T.q v (y v)

/-- Integral endomorphisms act on the points. For an integral multiple
of a rational isometry the action on odd torsion is read in Tate
coordinates. The divisibility condition is the quotient property of [p]. -/
structure PointAction (T : TateLevels F I k Z X) (S : Choices B d) (ρ : G →* W) (O : Subring W) where
  ev : O →+* AddMonoid.End X
  tate : ∀ g : G, ∀ (n : ℕ) (h : n • ρ g ∈ O) v y,
    ev ⟨_,h⟩ (T.q v y) =
      T.q v (n • Sp.act ((S.place v).factor.proj ((δ) g)) y)
  divide : ∀ p : ℕ, p.Prime → Odd p → ∀ u : O, (∀ x : X, p • x = 0 → ev u x = 0) →
    ∃ z : O, u.val = p • z.val

namespace PointAction
variable (D₀ : PointAction T S ρ O)

include D₀ in
theorem kills_local (g : G) (a : OddIndex) (clear : S.Clears ((δ) g) a)
    (p m : ℕ) (h : (p*m*a.n) • ρ g ∈ O)
    (v : OddPlace F) (y : Vec I (FieldAt v))
    (hy : p • y ∈ Sp.Parameter.lattice (ringAt v)) :
    D₀.ev ⟨_,h⟩ (T.q v y) = 0 := by
  rw [D₀.tate]
  apply T.van
  let M := ((S.place v).factor.proj ((δ) g)).val
  change (p*m*a.n) • (M *ᵥ y) ∈ Sp.Parameter.lattice (ringAt v)
  rw [Nat.mul_comm p m,mul_smul,mul_smul,smul_comm p a.n,← mulVec_smul,← smul_mulVec]
  intro i
  apply (ringAt v).nsmul_mem _ m
  exact (ringAt v).sum_mem fun j _ => (ringAt v).mul_mem (clear v i j) (hy j)

end PointAction


end
end ACSP.Arithmetic.HamiltonSplit

