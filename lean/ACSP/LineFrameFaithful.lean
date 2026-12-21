import ACSP.LineFrameChangeMap

/-! # The coordinate description detects isomorphisms of line bundles -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ACSP.Arithmetic.HamiltonSplit
noncomputable section
variable {k P : Type} [Field k] {X : Scheme.{0}} {U V : X.Opens}
    {p : X ⟶ Spec (CommRingCat.of k)} {r : P → (Spec (CommRingCat.of k) ⟶ X)}
    {M N L : X.Modules}
set_option maxHeartbeats 1200000
open LocalFrameMap RationalValue

namespace PointFrames
variable (B : PointFrames p r L)
variable (A : PointFrames p r M) [AddCommGroup P] {R : LocalFunctions k P}
    {c : P → kˣ} (g : Germs r R)
    (hc : R.RegularChange A.coordinates B.coordinates c)
variable [AlgebraicGeometry.IsReduced X] [JacobsonSpace X]

def changeIso : M ≅ L where
  hom := B.changeMap A g hc
  inv := A.changeMap B g hc.inverse
  hom_inv_id := by
    ext U s
    change A.changeSection B g hc.inverse (B.changeSection A g hc s) = s
    apply A.eq_of_ev
    intro x hx
    rw [A.ev_change,B.ev_change,Pi.inv_apply,← mul_assoc,Units.inv_mul,one_mul]
  inv_hom_id := by
    ext U s
    change B.changeSection A g hc (A.changeSection B g hc.inverse s) = s
    apply B.eq_of_ev
    intro x hx
    rw [B.ev_change,A.ev_change,Pi.inv_apply,← mul_assoc,Units.mul_inv,one_mul]

include g in
theorem same_iff_iso : R.Same A.coordinates B.coordinates ↔ Nonempty (M ≅ L) := by
  constructor
  · rintro ⟨c,h⟩
    exact ⟨B.changeIso A g (c := c) h⟩
  · rintro ⟨e⟩
    exact B.same_iso A e g

include g in
theorem same_pull_iff (f : X ⟶ X) (σ : P → P) (h : ∀ x, r x ≫ f = r (σ x)) :
    R.Same (LocalFunctions.pullFrame A.coordinates σ) B.coordinates ↔
      Nonempty ((Scheme.Modules.pullback f).obj M ≅ L) := by
  constructor
  · intro hs
    have e := A.pull_class f σ h g (A.pulled f σ h) (Iso.refl _)
    exact (B.same_iff_iso (A.pulled f σ h) g).mp (e.reverse.chain hs)
  · rintro ⟨e⟩
    exact A.pull_class f σ h g B e

end PointFrames
end
end ACSP.Inversion.ProjectivePair.Cech
