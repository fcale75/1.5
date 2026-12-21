import ACSP.HamiltonCechData
import ACSP.ThetaFiberSquare
import ACSP.DualThetaPairing

/-! # Weil evaluation and the fiber at the identity -/
namespace ACSP.Arithmetic.HamiltonSplit
open AlgebraicGeometry CategoryTheory MonObj Inversion Inversion.ProjectivePair
open Inversion.ProjectivePair.Cech Inversion.ProjectivePair.Cech.OddCohomology
open NumberField Hermitian Hermitian.QuaternionModel Hermitian.QuaternionModel.Hamilton
open scoped Quaternion Matrix
noncomputable section
open scoped Classical
open Sp Sp.Parameter IsDedekindDomain
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper

variable {F I J k X₀ : Type} [Field F] [NumberField F] [Fintype I] [Field k] [CharP k 2]
    [AddCommGroup X₀] {W : TatePower F I k J} (q : TateQuotient W X₀)
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X] {L : X.left.Modules}
    [IsCommMonObj X] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left] [IsAlgClosed k]
    {J' A : Type} [Fintype J'] [DecidableEq I] [DecidableEq J'] [AddCommGroup A]
    {O : Subring (Matrix (I × J') (I × J') Rational)} {C : SquareClass O A}
    {ev : O →+* AddMonoid.End X₀}
    (G : CechData X L) (M : PicardModel C ev L)
set_option maxHeartbeats 2400000


variable {Y H₀ V : Type} [AddCommGroup Y] [AddCommGroup H₀] [AddCommGroup V]
    (D : DualMaps F I k X₀ Y H₀ V) (f : H₀)

/-- Only one pair of lifts is needed at each pair of points. The equation is
on the fiber over the identity, before taking cohomology. -/
def DualMaps.fiberTest (L : X.left.Modules)
    (u : Multiplicative X₀ ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)) : Prop :=
  ∀ (j : OddIndex) (v : OddPlace F) (x y : PointGroup X₀ j) (n : Vec I (FieldAt v)),
    y.toAdd.val = q.component v n → ∀ hn : (j.n^2 : ℕ) • n ∈ standardGroup v,
    ∃ g h : (motions u j).Pair (OddCohomology.bundle L j),
      g.x = x ∧ h.x = y ∧ Motions.Pair.fiberSquare (OddCohomology.identityPoint X) g h
        (D.test v ⟨_,hn⟩ (D.ev f x.toAdd.val)).toMul

theorem CechData.pairing_of_fiber (test : D.fiberTest (X := X) q f L M.points) :
    D.ThetaPairing (G.levels q M) f := by
  intro j v x y n hy hn
  obtain ⟨g,h,hg,hh,e⟩ := test j v x.toMul y.toMul n hy hn
  intro a b ha hb
  exact Motions.Pair.all_lifts_of_fiber (g := g) (h := h) (OddCohomology.identity_rat (X := X)) (free_bundle L G.line j) e a b
    (ha.trans hg.symm) (hb.trans hh.symm)

end
end ACSP.Arithmetic.HamiltonSplit
