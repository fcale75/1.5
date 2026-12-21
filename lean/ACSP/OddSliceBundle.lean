import ACSP.OddFiberMaps

/-! # Restriction at level j on the image of the initial cohomology -/
namespace ACSP.Inversion.ProjectivePair.Cech.OddCohomology
open AlgebraicGeometry CategoryTheory MonObj LocalFrameMap
noncomputable section
variable {k P G : Type} [Field k] [AddCommGroup P] [AddCommGroup G]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    (u : Multiplicative G ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X))
    (inc₁ : P →+ G) (i : Y ⟶ X)
    {L : X.left.Modules} {N : Y.left.Modules}

set_option maxHeartbeats 800000
structure SliceBundle (L : X.left.Modules) (N : Y.left.Modules) where
  iso : ∀ x, (Scheme.Modules.pullback (sliceAt u inc₁ i x).left).obj L ≅ N
  line : locallyFreeOne N
  affine : affineAcyclic N
  levels : ∀ j, affineAcyclic (bundle N j)

namespace SliceBundle
variable {u inc₁ i} (S : SliceBundle u inc₁ i L N)
    {o : X.left} {s : X.left ⟶ X.left} (D : Atlas X.left s o)
    {w : Y.left} {v : Y.left ⟶ Y.left} (E : Atlas Y.left v w)
    (van : ∀ j, affineAcyclic (bundle L j))
    [CharP k 2] [IsCommMonObj X] [IsMonHom i]

def atLevel (x : P) (j : OddIndex) :
    (Scheme.Modules.pullback (sliceAt u inc₁ i x).left).obj (bundle L j) ≅ bundle N j :=
  squareIso (slice_times u inc₁ i x j) (S.iso (j.n • x))

def base (x : P) : firstCohomology X.hom D L →ₗ[k] firstCohomology Y.hom E N :=
  pullFirstOver (Over.w (sliceAt u inc₁ i x)) D E S.affine (alongSection (S.iso x))

def restrict (j : OddIndex) (x : P) : H D L j →ₗ[k] H E N j :=
  pullFirstOver (Over.w (sliceAt u inc₁ i x)) D E (S.levels j) (alongSection (S.atLevel x j))

theorem restrict_base (x : P) (j : OddIndex) (b : firstCohomology X.hom D L) :
    S.restrict D E j x (fromBase D L van j b) =
    fromBase E N S.levels j (S.base D E (j.n • x) b) :=
  square_first D E S.affine (slice_times u inc₁ i x j) (S.iso (j.n • x))
    (Over.w _) (Over.w _) (Over.w ((𝟙 X)^j.n)) (Over.w ((𝟙 Y)^j.n))
    (van j) (S.levels j) b

end SliceBundle

end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology
