import ACSP.ProperFrameSections
import ACSP.FlatFrameDescent

namespace ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
open AlgebraicGeometry CategoryTheory Scheme.Modules
noncomputable section
set_option maxHeartbeats 2200000
variable {X Y Z : Scheme.{0}} {f : Y ⟶ X} {p q : Z ⟶ Y} {g : Z ⟶ X}
    {M N : X.Modules}

theorem restrictIso_map_hom (h : p ≫ f = g) (i : (pullback f).obj N ≅ (pullback f).obj M)
    (j : N ⟶ M) (hj : (pullback f).map j = i.hom) :
    (restrictIso h i).hom = (pullback g).map j := by
  have a : (pullback p).map ((pullback f).map j) ≫ (compositePull M h).hom =
      (compositePull N h).hom ≫ (pullback g).map j :=
    ((conjugateIsoEquiv
      ((pullbackPushforwardAdjunction f).comp (pullbackPushforwardAdjunction p))
      (pullbackPushforwardAdjunction g)).symm (combineImages f h)).symm.hom.naturality j
  simp only [restrictIso,compositeIso,Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom,
    ← hj,a,Iso.inv_hom_id_assoc]

theorem restrictIso_eq_of_functions (func : ∀ V, IsAffineOpen V → IsIso (f.app V))
    (free : locallyFreeOne M) (h : p ≫ f = g) (k : q ≫ f = g)
    (i : (pullback f).obj N ≅ (pullback f).obj M) :
    restrictIso h i = restrictIso k i := by
  have := pull_iso_of_functions f func free
  let j := alongSection i ≫ inv (pull f M)
  have hj : (pullback f).map j = i.hom := by
    apply ((pullbackPushforwardAdjunction f).homEquiv N _).injective
    rw [Adjunction.homEquiv_unit]
    have eq : j ≫ pull f M = alongSection i := by simp [j]
    exact ((pullbackPushforwardAdjunction f).unit.naturality j).symm.trans eq
  ext1
  rw [restrictIso_map_hom h i j hj,restrictIso_map_hom k i j hj]

end
end ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
