import ACSP.UniversalShiftCommutation
import ACSP.HamiltonThetaTranslation

/-! # The congruence action from a single translation isomorphism -/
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

set_option maxHeartbeats 5500000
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
    {φ : X ⟶ Y} [IsMonHom φ] (coord : KernelCoordinates φ)

open Inversion.KernelCoordinates Inversion.ThetaScheme
local instance : GrpObj G.initialSpace.overSpace := inferInstanceAs (GrpObj X)
local instance : IsCommMonObj G.initialSpace.overSpace := inferInstanceAs (IsCommMonObj X)
local instance : AlgebraicGeometry.IsIntegral G.initialSpace.X :=
  inferInstanceAs (AlgebraicGeometry.IsIntegral X.left)
local instance : IsProper G.initialSpace.p := inferInstanceAs (IsProper X.hom)

abbrev universalLift := @UniversalShift.Lift k _ G.initialSpace _ Y _ φ (inferInstanceAs (IsMonHom φ)) coord G.line

abbrev perfectLift (t : G.universalLift coord) :=
  @UniversalShift.Perfect k _ G.initialSpace _ Y _ φ (inferInstanceAs (IsMonHom φ)) coord G.line t (inferInstanceAs (IsCommMonObj X))

variable (small : SmallLevel S (Hamilton.action b ha hb d) O (FiniteKernel.exponent k coord.R))

theorem theta_from_one_lift (ranks : FinitePolarizationRanks φ G)
    (only : Subsingleton (coord.R →ₐ[k] k))
    (t : G.universalLift coord) (perfect : G.perfectLift coord t) :
    ∃ n : ℕ, Nonempty (Fin n) ∧
      ∃ matrix : FactorProjectiveMatrix ha hb b coord tests small (P₀) (Fin n),
        ThetaScheme.MatrixTest coord matrix.theta.M.val := by
  have pos : 0 < finrank k ((G.levels q M).level 1).space :=
    (ranks.positive 1).trans_eq (G.toLevel q M 1).finrank_eq
  let V := ((G.levels q M).level 1).space
  have : FiniteDimensional k V := Module.finite_of_finrank_pos pos
  let n := finrank k V
  have ne : Nonempty (Fin n) := ⟨⟨0,pos⟩⟩
  let basis : Basis (Fin n) k V := Module.finBasis k V
  let j := G.initialIdentification q M
  have rat : OddCohomology.identityPoint X ≫ G.initialSpace.p = 𝟙 _ :=
    OddCohomology.identity_rat (X := X)
  let θ := @UniversalShift.projective k _ G.initialSpace _ Y _ φ (inferInstanceAs (IsMonHom φ)) coord G.line t _ _ _ _ j _ _ _ basis _ _ _ rat
  refine ⟨n,ne,⟨basis,θ,?_⟩,@UniversalShift.test k _ G.initialSpace _ Y _ φ (inferInstanceAs (IsMonHom φ)) coord G.line t _ _ _ _ j _ _ _ basis _ _ _ rat _ _ perfect⟩
  intro g hg stable
  let y : Arithmetic.lattice (δ) S.box.level := ⟨g.val,hg⟩
  let u := tests.units small y
  have eq : (u⁻¹).val.val = (α) g.val⁻¹ := inverse_value ha hb b tests small y
  have sc : C.scales (u⁻¹).val 1 := inverse_scales ha hb b tests e pol small y
  let i := M.isometryIso _ sc
  have level : ∃ a : O, (u⁻¹).val = 1 + (2^FiniteKernel.exponent k coord.R : ℕ) • a := by
    unfold u
    rw [← map_inv]
    exact tests.level small y⁻¹
  let v := M.f (u⁻¹).val
  let a := G.initialMap v i
  have mon : IsMonHom a.underlying :=
    SquareZero.hom_of_labels M.points M.points v (ev (u⁻¹).val) (M.realizes _)
  have iso : IsIso a.f := by
    refine ⟨(M.f u.val).left,?_,inverse_map M u⟩
    change (M.f (u⁻¹).val).left ≫ (M.f u.val).left = 𝟙 X.left
    simpa only [inv_inv] using inverse_map M u⁻¹
  obtain ⟨c,hc⟩ := G.initial_action q M ha hb b tests e pol g (integral_valid ha hb b g hg)
    (u⁻¹).val eq sc i
  apply @UniversalShift.scalar_commutation k _ G.initialSpace _ Y _ φ (inferInstanceAs (IsMonHom φ)) coord G.line t _ _ _ _ j _ _ _ basis _ _ _ rat a mon iso i rfl
    (coord.fixes_points M.realizes only level (universal coord)) _ c
  intro x
  have act : ((P₀).action.classes g).toLinearMap.restrict stable x =
      j.symm (c • a.pull (j x)) := Subtype.ext (hc x)
  rw [act,j.apply_symm_apply]

end CechData
end
end ACSP.Arithmetic.HamiltonSplit
