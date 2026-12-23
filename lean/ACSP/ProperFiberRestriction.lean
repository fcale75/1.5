import ACSP.ProperFrameRestriction
import ACSP.ProperProductOpens
import ACSP.FiberIsoDescent

namespace ACSP.Inversion.ProjectivePair.Cech.Fiber
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits LocalFrameMap
noncomputable section
set_option maxHeartbeats 3000000

theorem reindex_eq_of_functions {A B C T : Scheme.{0}} {L : A.Modules}
    {a b : B ⟶ A} {g : C ⟶ B} {s t : T ⟶ C} {y : T ⟶ B}
    {h i : C ⟶ A} {x v : T ⟶ A}
    (func : ∀ V, IsAffineOpen V → IsIso (g.app V))
    (free : locallyFreeOne L) (hs : s ≫ g = y) (ht : t ≫ g = y)
    (ga : g ≫ a = h) (gb : g ≫ b = i) (ya : y ≫ a = x) (yb : y ≫ b = v)
    (sh : s ≫ h = x) (si : s ≫ i = v) (th : t ≫ h = x) (ti : t ≫ i = v)
    (j : (Scheme.Modules.pullback h).obj L ≅ (Scheme.Modules.pullback i).obj L) :
    reindex sh si j = reindex th ti j := by
  have e := restrictIso_eq_of_functions func (pullback_line_class b free) hs ht
    ((identify L ga).symm ≪≫ j ≪≫ identify L gb)
  rw [reindex_restrict L a b hs ga gb ya yb sh si,
      reindex_restrict L a b ht ga gb ya yb th ti] at e
  ext1
  apply (cancel_mono (identify L yb).hom).mp
  apply (cancel_epi (identify L ya).inv).mp
  exact congrArg Iso.hom e

/-- The same map between lines pulled back from W is obtained on every
section of X × W → W, even when W is nonreduced. -/
theorem proper_reindex {k : Type} [Field k] {X W : Over (Spec (CommRingCat.of k))}
    [GrpObj X] [AlgebraicGeometry.IsIntegral X.left] [IsProper X.hom]
    {M : X.left.Modules} (free : locallyFreeOne M)
    {a b : W ⟶ X} {s t : W ⟶ X ⨯ W}
    (hs : s ≫ prod.snd = 𝟙 W) (ht : t ≫ prod.snd = 𝟙 W)
    (j : (Scheme.Modules.pullback ((prod.snd : X ⨯ W ⟶ W) ≫ a).left).obj M ≅
      (Scheme.Modules.pullback ((prod.snd : X ⨯ W ⟶ W) ≫ b).left).obj M) :
    reindex (congrArg Over.Hom.left (show s ≫ prod.snd ≫ a = a by rw [← Category.assoc,hs,Category.id_comp]))
      (congrArg Over.Hom.left (show s ≫ prod.snd ≫ b = b by rw [← Category.assoc,hs,Category.id_comp])) j =
    reindex (congrArg Over.Hom.left (show t ≫ prod.snd ≫ a = a by rw [← Category.assoc,ht,Category.id_comp]))
      (congrArg Over.Hom.left (show t ≫ prod.snd ≫ b = b by rw [← Category.assoc,ht,Category.id_comp])) j :=
  reindex_eq_of_functions (a := a.left) (b := b.left) (s := s.left) (t := t.left)
    (y := 𝟙 W.left) (proper_projection_functions X W) free
    (congrArg Over.Hom.left hs) (congrArg Over.Hom.left ht)
    rfl rfl (Category.id_comp _) (Category.id_comp _)
    (congrArg Over.Hom.left (show s ≫ prod.snd ≫ a = a by rw [← Category.assoc,hs,Category.id_comp]))
    (congrArg Over.Hom.left (show s ≫ prod.snd ≫ b = b by rw [← Category.assoc,hs,Category.id_comp]))
    (congrArg Over.Hom.left (show t ≫ prod.snd ≫ a = a by rw [← Category.assoc,ht,Category.id_comp]))
    (congrArg Over.Hom.left (show t ≫ prod.snd ≫ b = b by rw [← Category.assoc,ht,Category.id_comp])) j

end
end ACSP.Inversion.ProjectivePair.Cech.Fiber
