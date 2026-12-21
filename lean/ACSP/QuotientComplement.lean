import ACSP.CurveFirstFactor
import ACSP.SchemeComplement

/-! # Splitting off one Hermitian coordinate on the quotient -/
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

open AlgebraicGeometry CategoryTheory MonObj ProjectivePair.Cech
variable {Z : Over (Spec (CommRingCat.of k))} [GrpObj Z] [IsProper Z.hom]
    [AlgebraicGeometry.IsIntegral Z.left] [IsAlgClosed k]
    (u : Multiplicative X ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Z))
    (f : q.integralRing w → (Z ⟶ Z))
    (act : ∀ t x, u (.ofAdd x) ≫ f t = u (.ofAdd (q.action w t x)))
local notation "pr" => q.projector ha hb b h i
set_option maxHeartbeats 2600000

include act in
theorem projector_retraction :
    ∃ (Y : Over (Spec (CommRingCat.of k))) (_ : GrpObj Y) (j : Y ⟶ Z) (r : Z ⟶ Y),
      IsMonHom j ∧ IsMonHom r ∧ j ≫ r = 𝟙 Y ∧
      (∀ z, u (.ofAdd z) ≫ r ≫ j = u (.ofAdd (z - q.action w pr z))) ∧
      IsProper Y.hom ∧ AlgebraicGeometry.IsIntegral Y.left := by
  have := SquareZero.comm_of_points u
  have := SquareZero.hom_of_labels u u (f pr) (q.action w pr) (act pr)
  have sq : f pr ≫ f pr = f pr := by
    apply LocalFrameMap.proper_ext
    intro x
    obtain ⟨y,rfl⟩ := u.surjective x
    change u (.ofAdd y.toAdd) ≫ f pr ≫ f pr = u (.ofAdd y.toAdd) ≫ f pr
    rw [← Category.assoc,act,act,projector_square]
  obtain ⟨Y,g,j,r,jm,rm,s,out,prop,integr⟩ := complement_of_projector (f pr) sq
  refine ⟨Y,g,j,r,jm,rm,s,?_,prop,integr⟩
  intro z
  rw [out,GrpObj.comp_div,Category.comp_id,act,ofAdd_sub,map_div]

end TateQuotient
end
end ACSP.Arithmetic.HamiltonSplit
