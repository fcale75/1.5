import ACSP.CurvePowerComplement
import ACSP.QuotientComplement

/-! # Maps between the full and complementary powers and their quotients -/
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

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj ProjectivePair.Cech
variable {E P Y Z : Over (Spec (CommRingCat.of k))} [GrpObj E] [GrpObj P] [GrpObj Y] [GrpObj Z]
    (u : Multiplicative (J × {j : I // j ≠ i} → Points k) ≃*
      (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Y))
    (U : Multiplicative (I × J → Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ P))
    (V₀ : Multiplicative X ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Z))

structure FactorMaps (e : AddMonoid.End X) where
  part : Over (Spec (CommRingCat.of k))
  [group : GrpObj part]
  [proper : IsProper part.hom]
  [integral : AlgebraicGeometry.IsIntegral part.left]
  inc : Y ⟶ P
  back : P ⟶ Y
  j : part ⟶ Z
  r : Z ⟶ part
  [im : IsMonHom inc]
  [bm : IsMonHom back]
  [jm : IsMonHom j]
  [rm : IsMonHom r]
  split : j ≫ r = 𝟙 part
  pos : ∀ x, u (.ofAdd x) ≫ inc = U (.ofAdd (insertOther i x))
  dropEq : ∀ x, U (.ofAdd x) ≫ back = u (.ofAdd (dropFactor i x))
  proj : ∀ x, V₀ (.ofAdd x) ≫ r ≫ j = V₀ (.ofAdd (x - e x))

variable [IsAlgClosed k] [IsProper P.hom] [IsProper Y.hom] [IsProper Z.hom]
    [IsReduced P.left] [IsReduced Y.left] [AlgebraicGeometry.IsIntegral Z.left]
    (f : q.integralRing w → (Z ⟶ Z))
    (act : ∀ t x, V₀ (.ofAdd x) ≫ f t = V₀ (.ofAdd (q.action w t x)))
    (c : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E))
    (p : I × J → (P ⟶ E)) [∀ j, IsMonHom (p j)]
    (full : IsLimit (Fan.mk (f := fun _ : I × J => E) P p))
    (y : J × {j : I // j ≠ i} → (Y ⟶ E)) [∀ j, IsMonHom (y j)]
    (part : IsLimit (Fan.mk (f := fun _ : J × {j : I // j ≠ i} => E) Y y))

open CurveMap
set_option maxHeartbeats 3600000
include act in
theorem factor_maps :
    Nonempty (FactorMaps i (labels c y part) (labels c p full) V₀
      (q.action w (q.projector ha hb b h i))) := by
  obtain ⟨inc,back,im,bm,pos,dropEq,_⟩ := blocks i c p full y part
  obtain ⟨A,g,incA,r,jm,rm,split,proj,proper,integral⟩ :=
    q.projector_retraction ha hb b h i V₀ f act
  exact ⟨⟨A,inc,back,incA,r,split,pos,dropEq,proj⟩⟩

end TateQuotient
end
end ACSP.Arithmetic.HamiltonSplit
