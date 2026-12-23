import ACSP.FiberIsoTransport

namespace ACSP.Inversion.ProjectivePair.Cech.Fiber
open AlgebraicGeometry CategoryTheory Scheme.Modules BundleChain
noncomputable section
set_option maxHeartbeats 2400000
variable {X Y Z T : Scheme.{0}} {L : X.Modules} {M : Y.Modules}
    {N : Z.Modules} {P : T.Modules} {f : Y ⟶ X} {g : Z ⟶ Y} {h : Z ⟶ X}
    {x : T ⟶ X} {y : T ⟶ Y} {z : T ⟶ Z}

variable {W : Scheme.{0}} {u : W ⟶ T} {x' : W ⟶ X} {y' : W ⟶ Y} {z' : W ⟶ Z}

def reindex (a : u ≫ x = x') (b : u ≫ y = y')
    (j : (pullback x).obj L ≅ (pullback y).obj M) :
    (pullback x').obj L ≅ (pullback y').obj M :=
  (compositePull L a).symm ≪≫ (pullback u).mapIso j ≪≫ compositePull M b

theorem reindex_comp (a : u ≫ x = x') (b : u ≫ y = y') (c : u ≫ z = z')
    (i : (pullback x).obj L ≅ (pullback y).obj M)
    (j : (pullback y).obj M ≅ (pullback z).obj N) :
    reindex a c (i ≪≫ j) = reindex a b i ≪≫ reindex b c j := by
  ext1
  simp [reindex]

theorem reindex_symm (a : u ≫ x = x') (b : u ≫ y = y')
    (j : (pullback x).obj L ≅ (pullback y).obj M) :
    reindex b a j.symm = (reindex a b j).symm := by
  ext1
  simp [reindex]

theorem reindex_atPoint (e : y ≫ f = x) (e' : y' ≫ f = x')
    (a : u ≫ x = x') (b : u ≫ y = y') (i : (pullback f).obj L ≅ M) :
    reindex a b (atPoint e i) = atPoint e' i := by
  have h : atPoint a (atPoint e i) = atPoint e' i ≪≫ identify M b :=
    atPoint_comp e b a e' i (Iso.refl _)
  have t : reindex a b (atPoint e i) = atPoint a (atPoint e i) ≪≫ compositePull M b := by
    ext1
    simp [reindex,atPoint,compositeIso]
  rw [t,h]
  ext1
  simp [identify,atPoint,compositeIso]

theorem reindex_identify (L : X.Modules) (e : y ≫ f = x) (e' : y' ≫ f = x')
    (a : u ≫ x = x') (b : u ≫ y = y') :
    reindex a b (identify L e) = identify L e' :=
  reindex_atPoint e e' a b (Iso.refl _)

end
end ACSP.Inversion.ProjectivePair.Cech.Fiber
