import ACSP.AxisPowerCoordinates
import ACSP.CurveFactorAxes

/-! # Matrix comparison for the three maps from powers of the elliptic curve -/
namespace ACSP.Arithmetic.HamiltonSplit.TateQuotient
open Hermitian Module Topology NumberField IsDedekindDomain Filter Inversion Sp Sp.Parameter
open HamiltonCurve Pole PrimeTate
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
  OddPlace.prime_fact OddPlace.padicAlgebra OddPlace.scalar_continuous OddPlace.finite
open scoped Classical
variable {F I J k X : Type} [Field F] [NumberField F] [Fintype I]
    [Field k] [CharP k 2] [AddCommGroup X] {B : TatePower F I k (I × J)}
    (q : TateQuotient B X)

open Inversion.Integrality Hermitian.QuaternionModel.Hamilton Matrix
open scoped Quaternion
variable [Fintype J] [IsAlgClosed k]

variable [DecidableEq I] [DecidableEq J] (w : Omega k)
variable [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]


open AlgebraicGeometry CategoryTheory MonObj ProjectivePair.Cech
open ProjectivePair.Cech.PicardSystem ProjectivePair.Cech.LocalFrameMap Index
variable {A C D L : Type} [AddCommGroup A] [AddCommGroup C] [AddCommGroup D]
    {E Z Y : Over (Spec (CommRingCat.of k))} [GrpObj E] [GrpObj Z] [GrpObj Y]
    {v : Multiplicative X ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Z)}
    {P : PicardSystem Z.left A} {embed : q.Dual →+ A}
    {u : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E)}
    {R : PicardSystem E.left C} {O : OriginClass u R}
    {q w} (axes : CurveAxes q w v P embed O)
    (S : AddSubgroup (q.HomDual w)) (half : X →+ X)
    (twice : ∀ h, h + h ∈ S) (law : ∀ x, half x + half x = x)
local notation "dual" => DualMaps.halves (TateQuotient.dualMaps q w) S half twice law
set_option maxHeartbeats 3900000


variable [IsProper E.hom] [IsReduced E.left] [IsProper Z.hom]

open CategoryTheory.Limits CurveMap
variable (hom : A →+ S) {invC : A →+ A}
    (reps : PicardRepresentatives v P.rep invC
      (fun a => embed.comp (((q.dualMaps w).halves S half twice law).ev (hom a))))
    {T : Over (Spec (CommRingCat.of k))} [GrpObj T]
    (p : I × J → (T ⟶ E)) [∀ j, IsMonHom (p j)]
    (prod : IsLimit (Fan.mk (f := fun _ : I × J => E) T p))
    (π₀ : T ⟶ Z) [IsMonHom π₀]
    (full : ∀ x, labels u p prod (.ofAdd x) ≫ π₀ = v (.ofAdd (q.φ x)))
local notation "U" => labels u p prod
include axes reps full

theorem CurveAxes.full_columns (Q : PicardSystem T.left D)
    (M : D → Matrix (J × I) (J × I) Rational)
    (norm : ∀ b, polarMatrix O Q w (fun l : J × I => CurveMap.axis p prod l.swap) b (M b)) (a : A) :
    let g := factorColumns (Prod.swap (α := J) (β := I)) B.index
    M (P.pullClass Q π₀.left a) = gᴴ * (dual).matrix (hom a) * g := by
  refine axes.columns_of_points S half twice law hom reps Q
    (fun l : J × I => CurveMap.axis p prod l.swap) π₀ Prod.swap ?_ M norm a
  intro j x
  rw [← Category.assoc,on_axis,full]

variable (i : I) (inc : Y ⟶ T) [IsMonHom inc] (Q : PicardSystem Y.left D)

theorem CurveAxes.selected_columns
    (y : J → (Y ⟶ E)) [∀ j, IsMonHom (y j)]
    (part : IsLimit (Fan.mk (f := fun _ : J => E) Y y))
    (ins : ∀ x, labels u y part (.ofAdd x) ≫ inc = U (.ofAdd (insertSelected i x)))
    (M : D → Matrix J J Rational)
    (norm : ∀ b, polarMatrix O Q w (CurveMap.axis y part) b (M b)) (a : A) :
    let g := factorColumns (fun j : J => (i,j)) B.index
    M (P.pullClass Q (inc ≫ π₀).left a) = gᴴ * (dual).matrix (hom a) * g := by
  refine axes.columns_of_points S half twice law hom reps Q (CurveMap.axis y part) (inc ≫ π₀)
    (fun j => (i,j)) ?_ M norm a
  intro j x
  rw [← Category.assoc,on_axis,← Category.assoc,ins,selected_single,full]

local notation "Other" => J × {j : I // j ≠ i}

theorem CurveAxes.other_columns
    (y : Other → (Y ⟶ E)) [∀ j, IsMonHom (y j)]
    (part : IsLimit (Fan.mk (f := fun _ : Other => E) Y y))
    (ins : ∀ x, labels u y part (.ofAdd x) ≫ inc = U (.ofAdd (insertOther i x)))
    (M : D → Matrix Other Other Rational)
    (norm : ∀ b, polarMatrix O Q w (CurveMap.axis y part) b (M b)) (a : A) :
    let g := factorColumns (fun j : Other => (j.2.val,j.1)) B.index
    M (P.pullClass Q (inc ≫ π₀).left a) = gᴴ * (dual).matrix (hom a) * g := by
  refine axes.columns_of_points S half twice law hom reps Q (CurveMap.axis y part) (inc ≫ π₀)
    (fun j => (j.2.val,j.1)) ?_ M norm a
  intro j x
  rw [← Category.assoc,on_axis,← Category.assoc,ins,other_single,full]

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
