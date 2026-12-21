import ACSP.CurvePowerTate

/-! # An integral isometry preserving the odd lattices respects the quotient kernel -/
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
    {S : Choices B d} {T₀ : TatePower F I k J} {w : Omega k}
    {ρ : (B.hermitian d).group →* Matrix J J Rational}


namespace TateQuotient
variable (D₀ : TateQuotient T₀ X) (h : PowerTate T₀ w S ρ)

include h in
theorem preserves {g : G} {u : Matrix J J ℍ[ℤ]} (lift : integerMatrix J u = ρ g)
    (int : ∀ (v : OddPlace F) i j, ((S.place v).factor.proj ((δ) g)).val i j ∈ ringAt v)
    (x : J → Points k) (hx : D₀.φ x = 0) : D₀.φ (w.powerAction J u x) = 0 := by
  have hx' : x ∈ T₀.subgroup := D₀.ker ▸ (show x ∈ D₀.φ.ker from hx)
  obtain ⟨z,hz,rfl⟩ := hx'
  have mem : ∀ v, T₀.index • z v ∈ standardGroup v := hz
  have sum : ∑ v ∈ z.support, DFinsupp.single v (z v) = z := DFinsupp.sum_single
  conv_lhs => rw [← sum]
  rw [map_sum,map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro v _
  rw [h g 1 u (by rw [one_smul,lift]),one_smul,D₀.old_point,D₀.component_zero]
  unfold Sp.act
  rw [← mulVec_smul]
  intro i
  exact (ringAt v).sum_mem fun j _ => (ringAt v).mul_mem (int v i j) (mem v j)

end TateQuotient

def projectionLift (J : Type) [DecidableEq J] (i : I) : Matrix (I × J) (I × J) ℍ[ℤ] :=
  Matrix.diagonal (fun p => if p.1 = i then 1 else 0)

theorem lift_projection (i : I) :
    integerMatrix (I × J) (projectionLift J i) = factorProjection J i := by
  apply Matrix.ext
  intro a b
  by_cases h : a = b
  · subst b
    simp [integerMatrix,RingHom.mapMatrix_apply,projectionLift,factorProjection]
  simp [integerMatrix,RingHom.mapMatrix_apply,projectionLift,factorProjection,h]


variable [CharZero D] [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]
    (ha : B.a = -1) (hb : B.b = -1) (b : Basis J ℚ F)
    {T : TatePower F I k (I × J)} (D₀ : TateQuotient T X)

theorem TateQuotient.projection (h : PowerTate T w S (Hamilton.action b ha hb d)) (i : I) :
    factorProjection J i ∈ D₀.integralRing w := by
  let p := projectionLift J i
  apply descend_criterion D₀.onto_odd odd_one p (by rw [one_smul]; exact lift_projection i)
  intro x hx
  rw [one_smul] at hx
  have lift : integerMatrix (I × J) (p+p-1) = Hamilton.action b ha hb d (B.pointAt d i) := by
    rw [map_sub,map_add,map_one,point_matrix]
    unfold p
    rw [lift_projection]
  have int (v : OddPlace F) (i' j') :
      ((S.place v).factor.proj (reflection B d i)).val i' j' ∈ ringAt v :=
    S.integral i v _ (S.reflection_mem i) i' j'
  have e := D₀.preserves h lift int x hx
  rw [map_sub,map_add,map_one] at e
  change D₀.φ (w.powerAction _ p x + w.powerAction _ p x - x) = 0 at e
  rw [map_sub,map_add,hx,sub_zero] at e
  exact D₀.isogeny.no_two _ e

end
end ACSP.Arithmetic.HamiltonSplit

