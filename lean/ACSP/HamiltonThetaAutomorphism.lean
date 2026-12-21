import ACSP.HamiltonIntegralInverse
import ACSP.HamiltonInitialMap
import ACSP.ThetaBundleConjugation

/-! # Automorphisms preserving the line bundle

The inverse enters the pullback on sections. The resulting conjugation
of translations covers the original automorphism. -/
namespace ACSP.Arithmetic.HamiltonSplit
open AlgebraicGeometry CategoryTheory MonObj Inversion Inversion.ProjectivePair
open Inversion.ProjectivePair.Cech Inversion.ProjectivePair.Cech.OddCohomology
open NumberField Hermitian Hermitian.QuaternionModel Hermitian.QuaternionModel.Hamilton
open scoped Quaternion Matrix
noncomputable section
open scoped Classical


variable {F I J k X₀ : Type} [Field F] [NumberField F] [Fintype I] [Field k] [CharP k 2]
    [AddCommGroup X₀] {W : TatePower F I k J} (q : TateQuotient W X₀)
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X]
    {L : X.left.Modules}
    [IsCommMonObj X] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left] [IsAlgClosed k]

set_option maxHeartbeats 3800000
variable {J' A : Type} [Fintype J'] [DecidableEq I] [DecidableEq J'] [AddCommGroup A]
    {O : Subring (Matrix (I × J') (I × J') Rational)} {C : SquareClass O A}
    {ev : O →+* AddMonoid.End X₀} 
open Inversion.Integrality Module
namespace CechData
variable (G : CechData X L) (M : PicardModel C ev L)
    {D : Type} [DivisionRing D] [StarRing D] [Algebra F D]
    {B₀ : QuaternionModel F D} {d : I → Fˣ}
    (ha : B₀.a = -1) (hb : B₀.b = -1) (b : Basis J' ℚ F)
    {S : Choices B₀ d} (tests : OddTateTests S (Hamilton.action b ha hb d) O)
    (e : ℕ) (pol : C.polar C.L = (2^e : ℕ) • polarization b d)
local notation "α" => Hamilton.action b ha hb d
local notation "Δ" => domain O α
local notation "P₀" => SquareClass.evaluation ha hb b tests C e pol (G.pulls q M)
local notation "U" => evaluationTower G.cover rfl G.line G.hzero G.affine

local notation "δ" => FiniteIsometries.diagonal B₀ d
open Scheme.Modules
variable {Y : Over (Spec (CommRingCat.of k))} [GrpObj Y]
    {φ : X ⟶ Y} [IsMonHom φ] (coord : KernelCoordinates φ) [IsLocalRing coord.R]
    (H : ThetaScheme φ)
    (R : ThetaScheme.BundleRealization coord H (G.initialIdentification q M))

def liftsAutomorphisms : Prop :=
  ∀ f : X ≅ X, IsMonHom f.hom → IsMonHom f.inv →
    ∀ i : (pullback f.inv.left).obj L ≅ L,
      ∃ l : H.LiftOver f.hom, R.conjugatesMap l (G.initialMap f.inv i)

omit [CharP k 2] [IsCommMonObj X] in
theorem inverse_over (u : Oˣ) :
    M.f u.val ≫ M.f (u⁻¹).val = 𝟙 X := by
  ext1
  exact inverse_map M u

def unitIso (u : Oˣ) : X ≅ X where
  hom := M.f u.val
  inv := M.f (u⁻¹).val
  hom_inv_id := inverse_over M u
  inv_hom_id := by simpa only [inv_inv] using inverse_over M u⁻¹

theorem lift_unit (h : G.liftsAutomorphisms q M coord H R)
    (u : Oˣ) (i : (pullback (M.f (u⁻¹).val).left).obj L ≅ L) :
    ∃ l : H.LiftOver (M.f u.val), R.conjugatesMap l (G.initialMap (M.f (u⁻¹).val) i) :=
  h (unitIso M u)
    (SquareZero.hom_of_labels M.points M.points (M.f u.val) (ev u.val) (M.realizes u.val))
    (SquareZero.hom_of_labels M.points M.points (M.f (u⁻¹).val)
      (ev (u⁻¹).val) (M.realizes (u⁻¹).val)) i

end CechData
end
end ACSP.Arithmetic.HamiltonSplit
