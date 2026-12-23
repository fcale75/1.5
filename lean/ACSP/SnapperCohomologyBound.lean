import ACSP.SnapperAffineCover
import ACSP.SnapperMayerVietoris
import ACSP.SnapperWhole
import ACSP.LineAffineVanishing

namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory TopologicalSpace Order
open Inversion.ProjectivePair Cech Cech.LocalFrameMap
noncomputable section
set_option maxHeartbeats 2200000

open CategoryTheory.Limits Inversion
attribute [local instance] hasExtForEuler
variable {Z : Scheme.{0}} {M : Z.Modules} {d : ℕ} {U : Z.Opens}
    [IsAffineHom (pullback.diagonal (terminal.from Z))]

theorem Covered.vanish (h : Covered U d) (a : affineAcyclic M) (n : ℕ) (le : d < n) :
    vanishes ((additiveSheaf Z).obj M) U n := by
  induction d generalizing U n with
  | zero =>
    cases h with
    | single aff =>
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt le)
      exact a _ aff n
  | succ d ih =>
    cases h with
    | more aff hv =>
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      exact vanish_union ((additiveSheaf Z).obj M) (a _ aff n)
        (ih hv _ (by omega)) (ih (hv.inf aff) _ (by omega))

theorem Covered.whole (h : Covered (⊤ : Z.Opens) d) (a : affineAcyclic M) (n : ℕ) (le : d < n) :
    Subsingleton (sheafCohomology M n) :=
  section_vanish (openObject (X := Z) ⊤) (wholeObject Z) ((additiveSheaf Z).obj M) n
    (h.vanish a n le)

open FiniteDegree
variable {k : Type} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
    [GrpObj X] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]

theorem above_dimension {L : X.left.Modules} (h : locallyFreeOne L)
    (n : ℕ) (le : numericalDimension X < n) : Subsingleton (sheafCohomology L n) := by
  have : X.left.IsSeparated := by
    rw [Scheme.isSeparated_iff,← terminal.comp_from X.hom]
    infer_instance
  exact (dimension_cover X).whole h.acyclic n le

end
end ACSP.Polarization.Snapper
