import ACSP.CechNormalizeFrame

/-! # Normalized bundle isomorphisms preserve evaluation on all zero-cochains -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules
noncomputable section
variable {X : Scheme.{0}} {o : X} {s : X ⟶ X} {k : Type} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {D : Atlas X s o}
    {M L : X.Modules} {z : Spec (CommRingCat.of k) ⟶ X}
    {N : (Spec (CommRingCat.of k)).Modules}
set_option maxHeartbeats 1200000


namespace PointSequence
variable [IsAffineHom (Limits.pullback.diagonal (Limits.terminal.from X))]
    {η : M ⟶ (pushforward s).obj M} {over : s ≫ p = p} {inv : s ≫ s = 𝟙 X}
    (C : SquareChart η D over) (lin : Linearized η inv)
    [AlgebraicGeometry.IsIntegral X] (free : LocalFrameMap.locallyFreeOne M)
    (atPt : C.point ≫ (D.affine o).fromSpec = z)
    {g : L ⟶ (pushforward z).obj N} (A : PointSequence p D (PointImage.sequence g))

include free atPt in
theorem match_frame (i : M ≅ L) :
    ∃ c : kˣ, A.Matches (C.symmetry lin) ((PointImage.scalarIso p M c ≪≫ i).hom) := by
  have : Epi g := A.ex.epi_g
  obtain ⟨c,h⟩ := C.toBasisAtZero.normalize free atPt (i.hom ≫ g) A.trivialize
  refine ⟨c,fun b => ?_⟩
  funext J
  by_cases mem : o ∈ region D J.val
  · have e : J = originIndex D := Subtype.ext (origin_only J mem)
    subst J
    exact (h (b (originIndex D))).symm
  exact (A.away _ mem).elim _ _

end PointSequence
end
end ACSP.Inversion.ProjectivePair.Cech

