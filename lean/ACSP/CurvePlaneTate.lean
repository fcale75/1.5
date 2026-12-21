import ACSP.CurvePlaneCoordinates

/-! # Construction of the original Tate coordinates from one elliptic curve -/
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
local notation "Rᵥ" => standardRows (Cᵥ) (dᵥ) (Integral.δ (S.split v)) (Integral.adj (S.split v))
local notation "cᵥ" => S.scale v.val



namespace CurvePlane

open LineTate
variable (ha : B.a = -1) (hb : B.b = -1) (b : Basis J ℚ F)
    (e : ∀ v : OddPlace F, (Fin 2 → FieldAt v) →+ Points k)


end CurvePlane

open CurvePlane
structure PlaneTate {B : QuaternionModel F D} (ha : B.a = -1) (hb : B.b = -1)
    (b : Basis J ℚ F) (w : Omega k) where
  stable : StableBasis b
  bound : TorsionBound k
  eval : ∀ v : OddPlace F, (Fin 2 → FieldAt v) →+ Points k
  kernel : IntegralKernel b eval
  left : CurvePlane.action ha hb eval LineTate.qi w.left.endomorphism
  right : CurvePlane.action ha hb eval LineTate.qj w.right.endomorphism

namespace PlaneTate
variable {ha : B.a = -1} {hb : B.b = -1} {b : Basis J ℚ F} {S} (P : PlaneTate ha hb b w)

def power (d : I → Fˣ) : TatePower F I k (I × J) :=
  OddFamily.power (weights d) (family I P.stable P.kernel) b P.bound (almost_units d)

theorem row (norm : S.scale = OddPlace.idele F) (same : S.split = CurvePlane.splitting ha hb)
    (x : I → Dᵥ) (i : I) (j : J) :
    (P.power d).q (DFinsupp.single v (S.readRow v x)) (i,j) =
      LineTate.dualLine b (point ha hb P.eval) v (x i) j := by
  rw [power,OddFamily.evaluate,dual_point]
  change values b P.eval v (entries v i (OddFamily.unscale (weights d) v (S.readRow v x))) j = _
  rw [first_row S v norm,same]

def factors (d : I → Fˣ)
    (O : Subring (Matrix (I × J) (I × J) Rational))
    (full : Submodule.span ℚ (O : Set (Matrix (I × J) (I × J) Rational)) = ⊤)
    (c : ℕ) : TateFactors ha hb b w (orderLevel ha hb b d O full c) (P.power d) where
  point := point ha hb P.eval
  row v := P.row v rfl rfl
  left := moves ha hb P.eval _ _ P.left
  right := moves ha hb P.eval _ _ P.right

end PlaneTate


end
end ACSP.Arithmetic.HamiltonSplit

