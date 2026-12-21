import ACSP.CurveLineHamilton

/-! # Testing the two explicit automorphisms of the cubic -/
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
local notation "δ" => FiniteIsometries.diagonal B d
local notation "Mat" => Matrix (I × J) (I × J) Rational
local notation "G" => Form.group (hermitian d B)
open SplitUnitary Inversion HamiltonCurve Sp Sp.Parameter Matrix
open scoped Classical
variable {k X : Type} [Field k] [CharP k 2] [AddCommGroup X]
    {S : Choices B d} {T₀ : TatePower F I k J} {w : Omega k}
    {ρ : (B.hermitian d).group →* Matrix J J Rational}

variable (S : Choices B d) (v : OddPlace F)
local notation "Kᵥ" => FieldAt v
local notation "σᵥ" => algebraMap F (FieldAt v)
local notation "Cᵥ" => B.localModel (algebraMap F (FieldAt v))
local notation "Dᵥ" => B.completed v.val
local notation "dᵥ" => localDiagonal d (algebraMap F (FieldAt v))

variable {T : TatePower F I k (I × J)} (b : Basis J ℚ F)

namespace LineTate
variable (ha : B.a = -1) (hb : B.b = -1)

variable (B) (w : Omega k)
    (L : ∀ v : OddPlace F, B.completed v.val →+ (J → Points k))
variable {B b w L} {s t : D}


def qi : ℍ[ℤ] := ⟨0,1,0,0⟩
def qj : ℍ[ℤ] := ⟨0,0,1,0⟩

theorem integral_i (w : Omega k) : w.integral qi = w.left.endomorphism := by
  change w.basis.lift qi = _
  simp [QuaternionAlgebra.Basis.lift,qi,Omega.basis]

theorem integral_j (w : Omega k) : w.integral qj = w.right.endomorphism := by
  change w.basis.lift qj = _
  simp [QuaternionAlgebra.Basis.lift,qj,Omega.basis]

theorem generated (M : Subring ℍ[ℤ]) (hi : qi ∈ M) (hj : qj ∈ M) (r : ℍ[ℤ]) : r ∈ M := by
  have e : r = r.re • (1 : ℍ[ℤ]) + r.imI • qi + r.imJ • qj + r.imK • (qi * qj) := by
    ext <;> simp [qi,qj]
  rw [e]
  exact M.add_mem (M.add_mem (M.add_mem (M.zsmul_mem M.one_mem _) (M.zsmul_mem hi _))
    (M.zsmul_mem hj _)) (M.zsmul_mem (M.mul_mem hi hj) _)

variable (w L)
def acts : Subring ℍ[ℤ] where
  carrier := {u | ∀ (v : OddPlace F) (y : B.completed v.val) (i : J),
    w.integral u (L v y i) = L v
      (y * B.toLocal (algebraMap F (FieldAt v)) (Hamilton.extend ha hb (star (integerQuaternion u)))) i}
  one_mem' := by
    intro v y i
    simp
  zero_mem' := by
    intro v y i
    simp
  neg_mem' := by
    intro a ha' v y i
    rw [map_neg,map_neg,star_neg,map_neg,map_neg,mul_neg,map_neg]
    exact congrArg Neg.neg (ha' v y i)
  add_mem' := by
    intro a c h₁ h₂ v y i
    rw [map_add,map_add,star_add,map_add,map_add,mul_add,map_add]
    exact congrArg₂ (· + ·) (h₁ v y i) (h₂ v y i)
  mul_mem' := by
    intro a c h₁ h₂ v y i
    rw [map_mul,map_mul integerQuaternion,star_mul,map_mul (Hamilton.extend ha hb),
      map_mul (B.toLocal (algebraMap F (FieldAt v))),← mul_assoc]
    change w.integral a (w.integral c (L v y i)) = _
    rw [h₂ v y i,h₁ v _ i]

end LineTate

end
end ACSP.Arithmetic.HamiltonSplit

