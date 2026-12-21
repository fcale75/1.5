import ACSP.CurveChartParameter

/-! # The two affine charts and the transition function for the divisor at infinity

The chart Z ≠ 0 has coordinates x,y. The chart Y ≠ 0 has coordinates
t,w and contains the origin. The frames for the degree-one line agree
up to t on the overlap with the neighbourhood where 1+w is a unit. -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ACSP.Arithmetic.HamiltonSplit LocalFrameMap RationalValue
noncomputable section
variable {k P : Type} [Field k] [Zero P] {X : Scheme.{0}} {U V : X.Opens}
    {p : X ⟶ Spec (CommRingCat.of k)} {r : P → (Spec (CommRingCat.of k) ⟶ X)}
    {M N L : X.Modules}
set_option maxHeartbeats 1800000

open scoped Classical
open HamiltonCurve

structure OriginChart (p : X ⟶ Spec (CommRingCat.of k)) [CharP k 2]
    (c : Points k → (Spec (CommRingCat.of k) ⟶ X)) (L : X.Modules) where
  A : X.Opens
  off : origin (c 0) ∉ A
  on : ∀ x y h, origin (c (.some x y h)) ∈ A
  xCoord : Γ(X,A)
  yCoord : Γ(X,A)
  affine : ∀ x y h, value (c (.some x y h)) (on x y h) xCoord = x ∧
    value (c (.some x y h)) (on x y h) yCoord = y
  W : X.Opens
  aff : IsAffineOpen W
  mem : origin (c 0) ∈ W
  t : Γ(X,W)
  w : Γ(X,W)
  gen : Subring.closure (insert t (insert w (Set.range (scalars p W)))) = ⊤
  cubic : w * (1+w) = t^3
  zeroT : value (c 0) mem t = 0
  zeroW : value (c 0) mem w = 0
  change : ∀ x y h, ∀ hy : origin (c (.some x y h)) ∈ W,
    y * value (c (.some x y h)) hy w = 1 ∧
    x * value (c (.some x y h)) hy w = value (c (.some x y h)) hy t
  a : Γ(L,A)
  frameA : LocalFrameMap.FrameOn L A a
  B : X.Opens
  near : origin (c 0) ∈ B
  small : B ≤ X.basicOpen (1+w)
  e : Γ(L,B)
  frameB : LocalFrameMap.FrameOn L B e
  transition : LocalFrameMap.res L (inf_le_left : A ⊓ B ≤ A) a =
    X.presheaf.map (homOfLE ((inf_le_right : A ⊓ B ≤ B).trans (small.trans (X.basicOpen_le (1+w))))).op t •
      LocalFrameMap.res L (inf_le_right : A ⊓ B ≤ B) e

namespace OriginChart
variable [CharP k 2] {c : Points k → (Spec (CommRingCat.of k) ⟶ X)}
    (H : OriginChart p c L)

abbrev inside : H.B ≤ H.W := H.small.trans (X.basicOpen_le _)

def localSection : Γ(L,H.B) :=
  X.presheaf.map (homOfLE H.inside).op H.t • H.e

theorem overlap :
    LocalFrameMap.res L (inf_le_left : H.A ⊓ H.B ≤ H.A) H.a =
    LocalFrameMap.res L inf_le_right H.localSection := by
  unfold localSection LocalFrameMap.res
  rw [L.map_smul,← Functor.map_comp_apply]
  exact H.transition

end OriginChart
end
end ACSP.Inversion.ProjectivePair.Cech
