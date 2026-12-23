import ACSP.ThetaSeparatingFamily

namespace ACSP.Inversion.ProjectivePair.Cech.Fiber
open AlgebraicGeometry CategoryTheory Scheme.Modules BundleChain
noncomputable section
set_option maxHeartbeats 2400000
variable {X Y Z T : Scheme.{0}} {L : X.Modules} {M : Y.Modules}
    {N : Z.Modules} {P : T.Modules} {f : Y ⟶ X} {g : Z ⟶ Y} {h : Z ⟶ X}
    {x : T ⟶ X} {y : T ⟶ Y} {z : T ⟶ Z}

variable {a b : Y ⟶ X} {i : Z ⟶ X} {v : T ⟶ X}

/-- The comparison over a composite, expressed in the two fibers. -/
theorem reindex_restrict (L : X.Modules) (a b : Y ⟶ X)
    (e : z ≫ g = y) (ga : g ≫ a = h) (gb : g ≫ b = i)
    (ya : y ≫ a = x) (yb : y ≫ b = v) (zh : z ≫ h = x) (zi : z ≫ i = v)
    (j : (pullback h).obj L ≅ (pullback i).obj L) :
    LocalFrameMap.restrictIso e ((identify L ga).symm ≪≫ j ≪≫ identify L gb) =
      (identify L ya).symm ≪≫ reindex zh zi j ≪≫ identify L yb := by
  change reindex e e ((identify L ga).symm ≪≫ j ≪≫ identify L gb) = _
  rw [reindex_comp e zh e,reindex_comp zh zi e,reindex_symm,
    reindex_identify L ga ya,reindex_identify L gb yb]

/-- A fiber isomorphism descends if its two evaluations agree. -/
theorem descend_fibers (L : X.Modules) (free : LocalFrameMap.locallyFreeOne L)
    [IsAffineHom g] [Flat g] [Surjective g] {w : T ⟶ Z}
    (sq : IsPullback z w g g) (a b : Y ⟶ X) (ga : g ≫ a = h) (gb : g ≫ b = i)
    (zh : z ≫ h = x) (zi : z ≫ i = v) (wh : w ≫ h = x) (wi : w ≫ i = v)
    (j : (pullback h).obj L ≅ (pullback i).obj L)
    (eq : reindex zh zi j = reindex wh wi j) :
    Nonempty ((pullback a).obj L ≅ (pullback b).obj L) := by
  have ya : (z ≫ g) ≫ a = x := by rw [Category.assoc,ga,zh]
  have yb : (z ≫ g) ≫ b = v := by rw [Category.assoc,gb,zi]
  let l := (identify L ga).symm ≪≫ j ≪≫ identify L gb
  have cond : LocalFrameMap.restrictIso (rfl : z ≫ g = z ≫ g) l =
      LocalFrameMap.restrictIso sq.w.symm l := by
    unfold l
    rw [reindex_restrict L a b rfl ga gb ya yb zh zi,
      reindex_restrict L a b sq.w.symm ga gb ya yb wh wi,eq]
  exact ⟨(LocalFrameMap.flat_descend_iso sq (pullback_line_class a free)
    (pullback_line_class b free) l cond).exists.choose⟩

end
end ACSP.Inversion.ProjectivePair.Cech.Fiber
