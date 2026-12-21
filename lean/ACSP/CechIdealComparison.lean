import ACSP.CechIdealCycles
import ACSP.OppositePoints

/-! # Comparison of the two Čech descriptions of the ideal of the origin -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory
noncomputable section
variable {X : Scheme.{0}} {o : X} {s : X ⟶ X} {k : Type} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {D : Atlas X s o} {S : ShortComplex X.Modules}

set_option maxHeartbeats 800000

namespace PointSequence
variable (A : PointSequence p D S)

variable [CharP k 2]


variable [IsAffineHom (Limits.pullback.diagonal (Limits.terminal.from X))]
    [IsAlgClosed k] [LocallyOfFiniteType p]
    {M : X.Modules} {inv : s ≫ s = 𝟙 X} (R : Symmetry p M D inv)
    (van : indexOne p M D) (only : OnlyOrigin p s o)
    (a : M ⟶ S.X₂)
local notation "V" => Cochains.cover (complex R van) only

def Matches : Prop :=
  ∀ b : group p M D 0, globalMap p D S.X₃ (A.trivialize (evaluation R b)) =
    onTerms p D S.g 0 (onTerms p D a 0 b)

variable (matchEv : A.Matches R a)

include matchEv in
omit [IsAlgClosed k] [LocallyOfFiniteType p] in
theorem boundary_value (b : group p M D 0) :
    (delta p D S.X₁).range.mkQ (A.unforget (onCycles p D a (delta p D M b))) =
      A.connect (evaluation R b) := by
  rw [map_delta]
  exact A.unforget_boundary _ _ (matchEv b)

def compareIdeal (matchEv : A.Matches R a) :
    (V).idealH →ₗ[k] firstCohomology p D S.X₁ :=
  (V).B₀.liftQ ((delta p D S.X₁).range.mkQ.comp
    (A.unforget.toLinearMap.comp (onCycles p D a))) (by
      rintro _ ⟨b,hb,rfl⟩
      change (delta p D S.X₁).range.mkQ
        (A.unforget (onCycles p D a (delta p D M b))) = 0
      have e : evaluation R b = 0 := hb
      exact (A.boundary_value R a matchEv b).trans ((congrArg A.connect e).trans (map_zero _)))

theorem compare_base (Q : (V).Square) (c : k) :
    A.compareIdeal R van only a matchEv (Q.seq.ι c) = A.connect c := by
  let b : group p M D 0 := Q.localSection
  change (delta p D S.X₁).range.mkQ
    (A.unforget (onCycles p D a (c • delta p D M b))) = _
  have e : evaluation R b = 1 := Q.unit
  rw [← map_smul,A.boundary_value R a matchEv,map_smul,e,smul_eq_mul,mul_one]

theorem compare_over (x : (V).idealH) :
    A.extension.π (A.compareIdeal R van only a matchEv x) =
      firstMap p D a ((V).forget x) := by
  obtain ⟨z,rfl⟩ := (V).B₀.mkQ_surjective x
  exact congrArg (delta p D S.X₂).range.mkQ
    (A.unforget.symm_apply_apply (onCycles p D a z))

end PointSequence
end
end ACSP.Inversion.ProjectivePair.Cech

