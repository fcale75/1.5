import ACSP.CechStableValue

/-! # Normalization forces equivariance of the identification of bundles -/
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

variable [AlgebraicGeometry.IsIntegral X] [UniversallyClosed p]
    {z : Spec (CommRingCat.of k) ⟶ X} (rat : z ≫ p = 𝟙 _)
    (free : LocalFrameMap.locallyFreeOne S.X₂)

include r matchEv rat free in
theorem match_intertwines [IsIso a] (i : (pullback s).obj S.X₂ ≅ S.X₂)
    (hi : b = alongSection i)
    (x : group p M D 0) (one : evaluation R x = 1)
    (fix : Stable.terms p D M 0 (onTerms p D η 0 x) = x) :
    a ≫ b = η ≫ (P).map a := by
  obtain ⟨c,hc⟩ := along_constant rat free i (CategoryTheory.inv a ≫ η ≫ (P).map a)
  have aux : η ≫ (P).map a = (a ≫ b) ≫ (P).map (scalarMap p S.X₂ c) := by
    rw [hi,Category.assoc,← hc,IsIso.hom_inv_id_assoc]
  have eq := congrArg (fun m => onTerms p D S.g 0
    (Stable.terms p D S.X₂ 0 (onTerms p D m 0 x))) aux
  change onTerms p D S.g 0 (Stable.terms p D S.X₂ 0
    (onTerms p D ((P).map a) 0 (onTerms p D η 0 x))) =
    onTerms p D S.g 0 (Stable.terms p D S.X₂ 0
      (onTerms p D ((P).map (scalarMap p S.X₂ c)) 0 (onTerms p D (a ≫ b) 0 x))) at eq
  rw [Stable.natural,fix,← matchEv,one,stable_scalar (S := S),_root_.map_smul,
    A.stable_value R a r matchEv x one,← _root_.map_smul,← _root_.map_smul,smul_eq_mul,mul_one] at eq
  have hc1 := A.trivialize.injective (globalMap_inj p D _ eq)
  have h1 : scalarMap p S.X₂ 1 = 𝟙 S.X₂ := by
    ext U y
    change scalars p U 1 • y = y
    rw [map_one,one_smul]
  rw [aux,← hc1,h1,CategoryTheory.Functor.map_id,Category.comp_id]

end PointSequence
end
end ACSP.Inversion.ProjectivePair.Cech

