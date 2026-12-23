import ACSP.DihedralDivisorDetection

/-! # The divisor sequence from the kernel of restriction to a proper integral subscheme -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules LocalFrameMap BundleChain FirstPull
noncomputable section
set_option maxHeartbeats 1900000
variable {k : Type} [Field k] {X Y : Scheme.{0}}
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k)}
    {x : Spec (CommRingCat.of k) ⟶ X} {y : Spec (CommRingCat.of k) ⟶ Y}
    {d : Y ⟶ X} {f : X ⟶ X} {g : Y ⟶ Y}
    {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (P : PicardSystem X A) (Q : PicardSystem Y B)
    (rx : x ≫ p = 𝟙 _) (ry : y ≫ q = 𝟙 _)
    {a : A} {b : B} (h : y ≫ d = x)
    (i : (pullback d).obj (P.rep a) ≅ Q.rep b)
namespace DivisorSequence

def ofRestriction [AlgebraicGeometry.IsIntegral Y] [UniversallyClosed q]
    {w : Γ(Q.rep b,⊤)} (frame : LocalFrameMap.FrameOn (Q.rep b) ⊤ w)
    (u : functions X ≅ CategoryTheory.Limits.kernel (alongSection i)) :
    DivisorSequence P rx a := by
  let v := (pushforward d).map (Q.evaluate ry b) ≫ (P.fiberMap Q rx ry h i).inv
  have e : alongSection i ≫ v = P.evaluate rx a := by
    unfold v
    rw [← Category.assoc,P.fiber_square Q rx ry h i,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  refine ofKernel P rx a (alongSection i) u v e ?_
  exact (top_injective (P.fiberMap Q rx ry h i).inv).comp (Q.evaluation_injective ry frame)

end DivisorSequence
end
end ACSP.Inversion.ProjectivePair.Cech
