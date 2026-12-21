import ACSP.CechIdealComparison
import ACSP.CechPointMap
import ACSP.CechStablePull

/-! # Functorial comparison with inversion on the ideal sheaf -/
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

variable {η : M ⟶ (Scheme.Modules.pushforward s).obj M}
    {b : S.X₂ ⟶ (Scheme.Modules.pushforward s).obj S.X₂}
    (r : A.Rigid A b) (inter : a ≫ b = η ≫ (Scheme.Modules.pushforward s).map a)
    (over : s ≫ p = p) (ac : affineAcyclic S.X₁)

include inter in
omit [CharP k 2] [IsAlgClosed k] [LocallyOfFiniteType p]
    [IsAffineHom (Limits.pullback.diagonal (Limits.terminal.from X))] in
theorem compare_action (z y : cycles p D M)
    (e : Stable.terms p D M 1 (onTerms p D η 1 z.val) = y.val) :
    Stable.terms p D S.X₁ 1 (onTerms p D r.ideal 1 (A.unforget (onCycles p D a z)).val) =
      (A.unforget (onCycles p D a y)).val := by
  have : Mono S.f := A.ex.mono_f
  apply terms_inj p D S 1
  rw [A.unforget_val,← Stable.natural]
  let w := A.unforget (onCycles p D a z)
  change Stable.terms p D S.X₂ 1 (onTerms p D (r.ideal ≫ _) 1 w.val) = onTerms p D a 1 y.val
  rw [r.square]
  change Stable.terms p D S.X₂ 1 (onTerms p D b 1 (onTerms p D S.f 1
    (A.unforget (onCycles p D a z)).val)) = _
  rw [A.unforget_val]
  change Stable.terms p D S.X₂ 1 (onTerms p D (a ≫ b) 1 z.val) = _
  rw [inter]
  exact (Stable.natural p D M a 1 (onTerms p D η 1 z.val)).trans
    (congrArg (onTerms p D a 1) e)

variable (matchEv : A.Matches R a)
    (act : ∀ z, Stable.terms p D M 1 (onTerms p D η 1 z) = action R 1 z)

include inter act in
def comparePull (Q : (V).Square) : Pull Q.seq A.extension (V).onIdeal
    (pullFirstOver over D D ac r.ideal) where
  middle := A.compareIdeal R van only a matchEv
  classes := firstMap p D a
  base := A.compare_base R van only a matchEv Q
  over := A.compare_over R van only a matchEv
  comm x := by
    obtain ⟨z,rfl⟩ := (V).B₀.mkQ_surjective x
    exact (Stable.pull_class p D _ over ac r.ideal _ _
      (A.compare_action a r inter z ((V).onZ z) (act z.val))).symm

end PointSequence
end
end ACSP.Inversion.ProjectivePair.Cech

