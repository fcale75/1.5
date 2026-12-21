import ACSP.QuotientOtherFactors

/-! # The subgroup defining the quotient projects onto the subgroup for the other factors -/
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
open Inversion HamiltonCurve Sp Sp.Parameter Matrix
open scoped Classical
variable {k X : Type} [Field k] [CharP k 2] [AddCommGroup X]
    {S : Choices B d} {T : TatePower F I k (I × J)} {w : Omega k}
    (q : TateQuotient T X)

namespace TateQuotient
variable [CharZero D] [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]
    (ha : B.a = -1) (hb : B.b = -1) (b : Basis J ℚ F)
    (h : PowerTate T w S (Hamilton.action b ha hb d)) (i : I) (v : OddPlace F)
local notation "pr" => q.action w (q.projector ha hb b h i)
local notation "Other" => J × {j : I // j ≠ i}
local notation "ins" => insertOther (J := J) (k := k) i
local notation "rest" => q.otherMap ha hb b h i

def dropFactor {I J k : Type} [Field k] [CharP k 2] (i : I) :
    (I × J → Points k) →+ (J × {j : I // j ≠ i} → Points k) where
  toFun x p := x (p.2.val,p.1)
  map_zero' := rfl
  map_add' _ _ := rfl

local notation "dropAt" => dropFactor (J := J) (k := k) i

omit [Fintype I] [Fintype J] [DecidableEq J] [Algebra (ZMod 2) k]
    [Algebra.IsAlgebraic (ZMod 2) k] in
theorem drop_insert (x : Other → Points k) : dropAt (ins x) = x := by
  funext ⟨u,j⟩
  simp [dropFactor,insertOther,j.property]

include q h in
theorem projected_kernel (z : I × J → Points k) (hz : z ∈ T.subgroup) :
    dropAt z ∈ T.subgroup.comap ins := by
  rw [← q.ker] at hz ⊢
  change q.φ (ins (fun p => z (p.2.val,p.1))) = 0
  rw [insertOther_sub,map_sub,← q.projector_quotient ha hb b h i,
    show q.φ z = 0 from hz,map_zero,sub_zero]

include q h in
theorem projected_subgroup : T.subgroup.map dropAt = T.subgroup.comap ins := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact q.projected_kernel ha hb b h i x hx
  · intro hz
    exact ⟨ins z,hz,drop_insert i z⟩

end TateQuotient
end
end ACSP.Arithmetic.HamiltonSplit
