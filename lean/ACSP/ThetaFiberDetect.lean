import ACSP.ThetaBundleExtension
import ACSP.ThetaCommutator

/-! # Comparing maps of a line bundle on one rational fiber -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules
noncomputable section
variable {X : Scheme.{0}} {k : Type} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {z : Spec (CommRingCat.of k) ⟶ X}
    {L P : X.Modules} (rat : z ≫ p = 𝟙 _) (free : LocalFrameMap.locallyFreeOne L)

namespace PointImage
set_option maxHeartbeats 800000

include rat in
theorem pull_scalar (L : X.Modules) (a : k) :
    (pullback z).map (scalarMap p L a) = scalarMap (𝟙 _) ((pullback z).obj L) a := by
  let A := pullbackPushforwardAdjunction z
  apply (A.homEquiv L ((pullback z).obj L)).injective
  rw [Adjunction.homEquiv_unit,Adjunction.homEquiv_unit]
  exact (A.unit.naturality (scalarMap p L a)).symm.trans
    (scalar_across rat (A.unit.app L) a)

include rat free in
theorem scalar_detect {a b : k} (e : scalarMap p L a = scalarMap p L b) : a = b := by
  obtain ⟨U,mem,t,gen,_⟩ := line_of_free free (z (IsLocalRing.closedPoint k))
  have eq : scalars p U a = scalars p U b :=
    gen.1 (congrArg (fun f : L ⟶ L => f.app U t) e)
  exact (scalar_bijective rat mem).1 (congrArg (z.app U) eq)

variable [AlgebraicGeometry.IsIntegral X] [UniversallyClosed p]

include rat free in
theorem compare_at_point (f g : L ⟶ P) [IsIso g] (a : k)
    (h : (pullback z).map f = scalarMap (𝟙 _) ((pullback z).obj L) a ≫
      (pullback z).map g) : f = scalarMap p L a ≫ g := by
  obtain ⟨b,hb⟩ := constant_endomorphism rat free (f ≫ inv g)
  have eq : f = scalarMap p L b ≫ g := by rw [← hb,Category.assoc,IsIso.inv_hom_id,Category.comp_id]
  rw [eq,Functor.map_comp,pull_scalar rat,cancel_mono] at h
  have line : LocalFrameMap.locallyFreeOne ((pullback z).obj L) := by
    intro x
    obtain ⟨U,hx,t,ht⟩ := free (z x)
    exact ⟨z ⁻¹ᵁ U,hx,_,LocalFrameMap.inverseImage_frame z ht⟩
  have e := scalar_detect (z := 𝟙 _) (Category.id_comp _) line h
  exact e ▸ eq

end PointImage
end
end ACSP.Inversion.ProjectivePair.Cech
