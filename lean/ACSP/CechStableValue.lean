import ACSP.CechIdealInversion
import ACSP.PointImageNormalize

/-! # The value at zero detects the scalar comparing two lifts of inversion -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules
noncomputable section
variable {X : Scheme.{0}} {o : X} {s : X ⟶ X} {k : Type} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {D : Atlas X s o} {S : ShortComplex X.Modules}

set_option maxHeartbeats 800000

namespace PointSequence
variable (A : PointSequence p D S)




variable [IsAffineHom (Limits.pullback.diagonal (Limits.terminal.from X))]
    {M : X.Modules} {inv : s ≫ s = 𝟙 X} (R : Symmetry p M D inv)
    (a : M ⟶ S.X₂)


variable {η : M ⟶ (Scheme.Modules.pushforward s).obj M}
    {b : S.X₂ ⟶ (Scheme.Modules.pushforward s).obj S.X₂}
    (r : A.Rigid A b) (inter : a ≫ b = η ≫ (Scheme.Modules.pushforward s).map a)
    (over : s ≫ p = p) (ac : affineAcyclic S.X₁)

variable (matchEv : A.Matches R a)
local notation "P" => Scheme.Modules.pushforward s

include r matchEv in
theorem stable_value (x : group p M D 0) (one : evaluation R x = 1) :
    onTerms p D S.g 0 (Stable.terms p D S.X₂ 0 (onTerms p D (a ≫ b) 0 x)) =
      globalMap p D S.X₃ (A.trivialize 1) := by
  obtain ⟨u,hu,eu⟩ := r
  rw [← Stable.natural]
  change Stable.terms p D S.X₃ 0 (onTerms p D (a ≫ b ≫ (P).map S.g) 0 x) = _
  rw [hu,← Category.assoc]
  have h := matchEv x
  rw [one] at h
  change Stable.terms p D S.X₃ 0 (onTerms p D u 0
    (onTerms p D S.g 0 (onTerms p D a 0 x))) = _
  rw [← h]
  have nat : onTerms p D u 0 (globalMap p D S.X₃ (A.trivialize 1)) =
      globalMap p D ((P).obj S.X₃) (u.app ⊤ (A.trivialize 1)) :=
    funext fun J => onSections_restrict p u (show region D J.val ≤ ⊤ from le_top) _
  rw [nat,eu]
  exact Stable.global p D _ _

omit [IsAffineHom (Limits.pullback.diagonal (Limits.terminal.from X))] in
theorem stable_scalar (c : k) (x : group p ((P).obj S.X₂) D 0) :
    Stable.terms p D S.X₂ 0 (onTerms p D ((P).map (scalarMap p S.X₂ c)) 0 x) =
      c • Stable.terms p D S.X₂ 0 x := by
  rw [Stable.natural]
  exact funext fun _ => scalarMap_apply _ _ _ _ _

end PointSequence
end
end ACSP.Inversion.ProjectivePair.Cech

