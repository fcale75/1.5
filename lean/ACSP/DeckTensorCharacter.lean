import ACSP.DeckRatioAction
import ACSP.LinePicardRepresentatives

/-! # The character of a tensor product

The two tensor product maps need not be chosen compatibly. Multiplying
by a frame gives an isomorphism after pullback. Its scalar is determined
by cancelling the first factor using the product on the base. -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules LocalFrameMap BundleChain
noncomputable section
variable {X : Scheme.{0}} {f y : X ⟶ X} {L M P : X.Modules}
    {k : Type} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
    {e : y ≫ f = f} {a b : kˣ}
namespace DeckValue
set_option maxHeartbeats 1200000

theorem top_iso (M : X.Modules) : IsIso (toOpen M ⊤) := by
  apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
  intro U
  rw [ConcreteCategory.isIso_iff_bijective]
  exact toOpen_bijective M le_top

theorem onLine.tensor [AlgebraicGeometry.IsIntegral X] [UniversallyClosed p]
    {z : Spec (CommRingCat.of k) ⟶ X} (rat : z ≫ p = 𝟙 _) (over : f ≫ p = p)
    (left : locallyFreeOne L) (right : locallyFreeOne P)
    (T : TensorPairing L P M)
    (U : TensorPairing ((pullback f).obj L) ((pullback f).obj P) ((pullback f).obj M))
    (s : onLine p f L e a) (t : onLine p f P e b) : onLine p f M e (a*b) := by
  have ex : Nonempty ((pullback f).obj M ≅ (pullback f).obj L) := by
    obtain ⟨v,fr,_⟩ := t
    have hi := top_iso ((pullback f).obj M)
    have hj := top_iso ((pullback f).obj L)
    have fr' : LocalFrameMap.FrameOn ((pullback f).obj P) ⊤ v := fr
    exact ⟨asIso (toOpen _ ⊤) ≪≫ (U.atFrame fr').iso.symm ≪≫ (asIso (toOpen _ ⊤)).symm⟩
  have free : locallyFreeOne ((pullback f).obj L) := by
    intro x
    obtain ⟨V,hv,l,hl⟩ := left (f x)
    exact ⟨f ⁻¹ᵁ V,hv,_,inverseImage_frame f hl⟩
  obtain ⟨c,hc⟩ := exists_value rat over free ex.some e
  have eq := (cancel T left right hc).unique rat over t
  rw [← eq]
  exact multiply over hc s

open MonObj OddCohomology
variable {G H : Type} [AddCommGroup G] [AddCommGroup H]
    {A : Over (Spec (CommRingCat.of k))} [GrpObj A] [IsProper A.hom]
    [AlgebraicGeometry.IsIntegral A.left]
    {u : Multiplicative G ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ A)}
    {E : H → A.left.Modules} {invC : H →+ H} {δ : H → (G →+ H)}
    (reps : PicardRepresentatives u E invC δ)

include reps in
theorem onLine.add {j : OddIndex} {x : A.left ⟶ A.left}
    {d : x ≫ times A j = times A j} {r s : H}
    (h : onLine A.hom (times A j) (E r) d a) (g : onLine A.hom (times A j) (E s) d b) :
    onLine A.hom (times A j) (E (r+s)) d (a*b) := by
  let I := Scheme.Modules.pullbackId A.left
  obtain ⟨t⟩ := reps.add (𝟙 A.left) r s
  let T := t.transport (I.app _).symm (I.app _).symm (I.app _)
  exact onLine.tensor (OddCohomology.identity_rat (X := A)) (Over.w ((𝟙 A)^j.n))
    (reps.line _) (reps.line _) T (reps.add _ r s).some h g

end DeckValue
end
end ACSP.Inversion.ProjectivePair.Cech
