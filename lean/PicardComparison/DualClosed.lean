import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Fam
import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli.IdentityComponent
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-! # Closedness of the map from the dual into the Picard scheme

Normalizing at x removes the ambiguity of twisting by a line from the
base. This proves injectivity over every test scheme, hence a monomorphism.
-/
namespace ACSP.PicardDual
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli
open OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore
noncomputable section
set_option maxHeartbeats 1600000
variable {k : Type} [Field k] {X : SchFT k} {D : AGp (Sp k)}
    {x : OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore.star k ⟶ X}
    {p : Lines X (over D.alg)} (S : ModuliSpace X)

def classify (p : Lines X (over D.alg)) : over D.alg ⟶ S.P :=
  S.classify.symm (toFam X p)

theorem classify_pull {T : Over (Sp k)} (f : T ⟶ over D.alg) :
    S.classify (f ≫ classify S p) = toFam X (specializeLine X f p) := by
  rw [S.classify_comp,classify,Equiv.apply_symm_apply,toFam_specialize]

theorem classify_mono (r : RepresentsZero X x D p) : Mono (classify S p) := by
  constructor
  intro T f g h
  have e := congrArg S.classify h
  rw [classify_pull,classify_pull] at e
  have eq := (r.based.specialize f).toFam_ext (r.based.specialize g) e
  have n : Neutral X (specializeLine X g p) := by
    intro K _ _ i t
    rw [specializeLine_specializeLine]
    exact r.neutral i _
  exact (r.universal _ n (r.based.specialize g)).unique eq rfl

theorem classify_closed [IsProper D.alg.π] (r : RepresentsZero X x D p) :
    IsClosedImmersion (classify S p).left := by
  have := classify_mono S r
  have := S.separated
  have : IsProper ((classify S p).left ≫ S.P.hom) := by
    rw [Over.w]
    exact inferInstanceAs (IsProper D.alg.π)
  exact (IsClosedImmersion.iff_isProper_and_mono _).mpr
    ⟨IsProper.of_comp _ S.P.hom,inferInstance⟩

end
end ACSP.PicardDual
#print axioms ACSP.PicardDual.classify_closed
