import ACSP.FirstSpaceExtend
import ACSP.ThetaFixedPoints
import ACSP.ThetaBundleInvertible
import ACSP.FactorProjectiveMaps
import ACSP.HamiltonThetaAutomorphism

/-! # Translation by a kernel point commutes with the arithmetic pullback

At the chosen level the congruence subgroup fixes even the points over
the local coordinate algebra. It is enough to identify the underlying
map of the universal lift as translation by a point in the kernel. -/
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


open ACSP.TwoLines.FiniteKernel Inversion.KernelCoordinates
variable (P : R.single.ProductData)

abbrev firstProjection : R.single.space.overSpace ⟶ X :=
  R.single.π.underlying

def translates : Prop :=
  ∃ x : kernelPoints φ coord.R,
    R.translation.m.underlying ≫ G.firstProjection q M coord H R =
      (G.firstProjection q M coord H R) * (P.ρ ≫ x.val)

include P in
theorem line_after_extension : LineBundle R.single.space.L := by
  apply line_of_free
  intro z
  obtain ⟨V,hv,t,ht⟩ := G.line (R.single.π.f z)
  exact ⟨_,hv,_,alongSection_frame P.line ht⟩

theorem commutes_at_level (only : Subsingleton (coord.R →ₐ[k] k))
    (tr : G.translates q M coord H R P) (u : Oˣ)
    (level : ∃ a : O, (u⁻¹).val = 1 + (2^FiniteKernel.exponent k coord.R : ℕ) • a)
    (i : (pullback (M.f (u⁻¹).val).left).obj L ≅ L) :
    R.commutesAbove (G.initialMap (M.f (u⁻¹).val) i) := by
  let v := M.f (u⁻¹).val
  let a := G.initialMap v i
  have mon : IsMonHom v :=
    SquareZero.hom_of_labels M.points M.points v (ev (u⁻¹).val) (M.realizes _)
  have iso : IsIso a.f := by
    refine ⟨(M.f u.val).left,?_,inverse_map M u⟩
    change (M.f (u⁻¹).val).left ≫ (M.f u.val).left = 𝟙 X.left
    simpa only [inv_inv] using inverse_map M u⁻¹
  obtain ⟨r,sq,hr⟩ := P.extend a i rfl
  refine ⟨r,sq,hr,?_⟩
  obtain ⟨x,hx⟩ := tr
  have act : r.m.underlying ≫ G.firstProjection q M coord H R = G.firstProjection q M coord H R ≫ v := by
    ext1
    obtain ⟨e,_⟩ := sq
    exact e.symm
  exact r.commute_translation R.translation P.bijective.2 (G.firstProjection q M coord H R) P.ρ P.joint
    x.val hx v act (coord.fixes_points M.realizes only level x)

end CechData
end
end ACSP.Arithmetic.HamiltonSplit
