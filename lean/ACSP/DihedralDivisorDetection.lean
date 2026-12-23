import ACSP.DihedralDivisorKernel
import ACSP.DihedralFiberTransport
import ACSP.DeckClassCharacter

/-! # On a proper integral curve evaluation detects sections of the trivial bundle -/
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
namespace PicardSystem

theorem evaluation_injective [AlgebraicGeometry.IsIntegral Y] [UniversallyClosed q]
    {w : Γ(Q.rep b,⊤)} (frame : LocalFrameMap.FrameOn (Q.rep b) ⊤ w) :
    Function.Injective ((Q.evaluate ry b).app ⊤) := by
  have nz := PointImage.nonzero (Q.evaluate ry b) (Q.atPoint ry)
    (t := w) ⟨⊤,le_rfl,trivial,frame⟩
  apply (injective_iff_map_eq_zero (onSections q (Q.evaluate ry b) ⊤)).mpr
  intro u hu
  obtain ⟨r,hr⟩ := (DeckValue.gen frame).2 u
  obtain ⟨c,hc⟩ := global_constant ry r
  have eq := hc ⊤
  change Y.presheaf.map (𝟙 (.op ⊤)) r = _ at eq
  rw [Y.presheaf.map_id] at eq
  change r = scalars q ⊤ c at eq
  have t : c • (show Sections q (Q.rep b) ⊤ from w) = u := by
    rw [eq] at hr
    exact hr
  rw [← t,_root_.map_smul] at hu
  rw [← t,(smul_eq_zero.mp hu).resolve_right nz,zero_smul]

end PicardSystem
end
end ACSP.Inversion.ProjectivePair.Cech
