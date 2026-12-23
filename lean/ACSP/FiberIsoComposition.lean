import ACSP.ThetaCentralTangent
import ACSP.KernelCoverDescent

/-! # Pullback of isomorphisms to variable points -/
namespace ACSP.Inversion.ProjectivePair.Cech.Fiber
open AlgebraicGeometry CategoryTheory Scheme.Modules BundleChain
noncomputable section
set_option maxHeartbeats 2400000
variable {X Y Z T : Scheme.{0}} {L : X.Modules} {M : Y.Modules}
    {N : Z.Modules} {P : T.Modules} {f : Y ⟶ X} {g : Z ⟶ Y} {h : Z ⟶ X}
    {x : T ⟶ X} {y : T ⟶ Y} {z : T ⟶ Z}

theorem along_injective :
    Function.Injective (fun i : (pullback x).obj L ≅ P => alongSection i) := by
  intro i j h
  ext1
  exact ((pullbackPushforwardAdjunction x).homEquiv L P).injective h

theorem compose_assoc (a : g ≫ f = h) (b : z ≫ g = y) (c : z ≫ h = x)
    (d : y ≫ f = x) (i : (pullback f).obj L ≅ M) (j : (pullback g).obj M ≅ N)
    (l : (pullback z).obj N ≅ P) :
    compositeIso c (compositeIso a i j) l = compositeIso d i (compositeIso b j l) := by
  apply along_injective
  change alongSection _ = alongSection _
  rw [← composite_along,← composite_along,← composite_along,← composite_along]
  exact chain_assoc a b c d (alongSection i) (alongSection j) (alongSection l)

/-- For a T-point y over x, the induced isomorphism L(x) ≅ M(y). -/
def atPoint (e : y ≫ f = x) (i : (pullback f).obj L ≅ M) :
    (pullback x).obj L ≅ (pullback y).obj M :=
  compositeIso e i (Iso.refl _)

theorem atPoint_post (e : y ≫ f = x) (i : (pullback f).obj L ≅ M)
    (j : (pullback y).obj M ≅ P) :
    compositeIso e i j = atPoint e i ≪≫ j := by
  ext1
  simp [atPoint,compositeIso]

theorem atPoint_comp (a : g ≫ f = h) (b : z ≫ g = y) (c : z ≫ h = x)
    (d : y ≫ f = x) (i : (pullback f).obj L ≅ M) (j : (pullback g).obj M ≅ N) :
    atPoint c (compositeIso a i j) = atPoint d i ≪≫ atPoint b j := by
  unfold atPoint
  rw [compose_assoc a b c d]
  exact atPoint_post d i _

end
end ACSP.Inversion.ProjectivePair.Cech.Fiber
