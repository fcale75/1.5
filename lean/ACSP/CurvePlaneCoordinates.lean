import ACSP.CurveRowUnits

/-! # One local plane suffices for all coordinates of the power -/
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


def splitting (ha : B.a = -1) (hb : B.b = -1) (v : OddPlace F) : Integral B v.val :=
  (exists_integral B v.val ha hb v.property).some

def point (t : OddPlace F) : B.completed t.val →+ Points k where
  toFun y := e t ((splitting ha hb t).δ y 0)
  map_zero' := by rw [map_zero]; exact map_zero _
  map_add' := by intro y z; rw [map_add]; exact map_add _ _ _

omit [CharP k 2] in
theorem dual_point (y : Dᵥ) :
    dualLine b (point ha hb e) v y = values b e v ((splitting ha hb v).δ y 0) := by
  funext j
  let r := σᵥ (b.traceDual j)
  let d₀ := (splitting ha hb v).δ
  change e v (d₀ (y * B.toLocal σᵥ (algebraMap F D (b.traceDual j))) 0) =
    e v (r • d₀ y 0)
  rw [local_scalar,← Algebra.commutes,← Algebra.smul_def,map_smul]
  rfl

def matrix (t : OddPlace F) (u : ℍ[ℤ]) : Two (FieldAt t) :=
  (splitting ha hb t).δ (B.toLocal (algebraMap F (FieldAt t))
    (Hamilton.extend ha hb (star (integerQuaternion u))))

def action (u : ℍ[ℤ]) (g : AddMonoid.End (Points k)) : Prop :=
  ∀ (t : OddPlace F) (y : Fin 2 → FieldAt t),
    g (e t y) = e t (y ᵥ* matrix ha hb t u)

omit [CharP k 2] in
theorem moves (u : ℍ[ℤ]) (g : AddMonoid.End (Points k)) (h : action ha hb e u g) :
    Moves ha hb (point ha hb e) u g := by
  intro t y
  let d₀ := (splitting ha hb t).δ
  change g (e t (d₀ y 0)) =
    e t (d₀ (y * B.toLocal (algebraMap F (FieldAt t))
      (Hamilton.extend ha hb (star (integerQuaternion u)))) 0)
  rw [h,map_mul d₀]
  rfl

end CurvePlane

end
end ACSP.Arithmetic.HamiltonSplit

