import SplitIndex

/-! # Induction on the dimension for the index theorem -/
namespace ACSP.Polarization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj Snapper
open Inversion Inversion.Index Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem Euler
open FiniteDegree Arithmetic.HamiltonSplit TateQuotient CurveMap HamiltonCurve
noncomputable section
open scoped Classical
set_option maxHeartbeats 3600000
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
local notation "Var" => Over (Spec (CommRingCat.of k))
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

def UnsplitIndexOnPowers (E : Var) : Prop :=
  ∀ (Y : Var) [GrpObj Y] [IsProper Y.hom] [AlgebraicGeometry.IsIntegral Y.left],
    isPower E Y → HasAmple Y → 2 ≤ numericalDimension Y →
    ∀ {B : Type} [AddCommGroup B] (Q : PicardSystem Y.left B) (h : B),
    ample (Q.rep h) → Q.pullClass Q (inverseMap Y) h = h → generated Q h →
    ∀ a : B, Q.pullClass Q (inverseMap Y) a = a → ¬ ample (Q.rep a) →
    ¬ SplitPair E Y Q a h → ∀ p : Polynomial ℝ,
    (∀ n : ℕ, p.eval (n:ℝ) = (chi Q (n • h + a) : ℝ)) →
    p.eval 0 ≠ 0 → ∀ i : ℕ, 0 < i → i ≤ numericalDimension Y →
      i ≠ positiveRoots p → Subsingleton (sheafCohomology (Q.rep a) i)

theorem UnsplitIndexOnPowers.pair {E : Var} [GrpObj E] [IsProper E.hom]
    [AlgebraicGeometry.IsIntegral E.left] (r : UnsplitIndexOnPowers E)
    {u : Multiplicative (Points k) ≃* (pt ⟶ E)} {C : Type} [AddCommGroup C]
    {R : PicardSystem E.left C} (O : OriginClass u R)
    (pol : (invariants k).principal (X := E) (R.rep O.base))
    (rank : Module.rank ℤ (curveEnd u) ≤ 4)
    (deg : dilation E) (Y : Var) [GrpObj Y] [IsProper Y.hom]
    [AlgebraicGeometry.IsIntegral Y.left] (pow : isPower E Y) (amp : HasAmple Y) :
    PairIndex Y := by
  generalize eq : numericalDimension Y = n
  induction n using Nat.strong_induction_on generalizing Y with
  | h n ih =>
    have := PrimeProduct.commutes E 2
    have := PrimeProduct.commutes Y 2
    have pd : ∀ {B : Type} [AddCommGroup B] (Q : PicardSystem Y.left B),
        ∃ T : PicardProducts Y, Nonempty (DualVariety Q T) := by
      intro B _ Q
      obtain ⟨_,_,_,⟨T⟩⟩ := LineHom.picardGroupFunctor.varieties (poincare_proved k) Y
      exact ⟨T,PicardDual.hasDual_proved Q T⟩
    have geo : dilation Y ∧ hasComplements Y := by
      obtain ⟨J,_,p,⟨pr⟩⟩ := pow
      obtain ⟨q,_,⟨lim⟩⟩ := translate_projections p pr
      exact ⟨fan_dilation q lim deg,power_complements u q lim rank⟩
    refine NonampleIndex.pair (of_higher_index ?_ geo.1 pd) geo.1 pd
    intro big
    refine ⟨?_⟩
    intro B _ Q h ah sh gh a sa na p hp nz i pos le ne
    by_cases sp : SplitPair E Y Q a h
    · obtain ⟨T,⟨D⟩⟩ := pd Q
      apply sp.index amp (scale_self D amp geo.1 geo.2) (tower_power O pol pow D) _ p hp nz i ne
      intro X _ _ _ px ax small
      exact ih _ (small.trans_eq eq) X px ax rfl
    exact r Y pow amp big Q h ah sh gh a sa na sp p hp nz i pos le ne

end
end ACSP.Polarization
#print axioms ACSP.Polarization.UnsplitIndexOnPowers.pair
