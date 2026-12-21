import ACSP.CurveEndAction
import ACSP.ProductPolarMatrix

/-! # Pullback of a polarization as a composite of morphisms -/
namespace ACSP.Arithmetic.HamiltonSplit.TateQuotient
open Inversion HamiltonCurve ProjectivePair CurveMap Hermitian.QuaternionModel.Hamilton
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj Inversion.ProjectivePair.Cech
open LocalFrameMap PicardSystem
noncomputable section
open scoped Classical Quaternion
variable {k J A B C X V : Type} [Field k] [CharP k 2] [DecidableEq J]
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup X] [AddCommGroup V]
    {E Z Y L : Over (Spec (CommRingCat.of k))} [GrpObj E] [GrpObj Z] [GrpObj Y] [GrpObj L]
    {c : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E)}
    {v : Multiplicative V ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Y)}
    {u : Multiplicative X ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Z)}
    {R : PicardSystem E.left C} {O : OriginClass c R}
    {P : PicardSystem Z.left A} {Q : PicardSystem L.left B} {embed : V →+ A}
    {p : J → (L ⟶ E)} [∀ i, IsMonHom (p i)]
    {prod : IsLimit (Fan.mk (f := fun _ : J => E) L p)}
    {w : Omega k} {M : Matrix J J Rational}
set_option maxHeartbeats 4300000

theorem polarMatrix.composite {π₀ : L ⟶ Z} [IsMonHom π₀] {a : A}
    (mat : polarMatrix O Q w (axis p prod) (P.pullClass Q π₀.left a) M)
    {d : V →+ (J → Points k)}
    (restrict : ∀ i y, P.pullClass R (axis p prod i ≫ π₀).left (embed y) = O.delta (d y i))
    {δ : X →+ V}
    (tr : ∀ x, P.pullClass P (rightTranslate (u (.ofAdd x))).left a - a = embed (δ x))
    (f : Z ⟶ Y) [IsMonHom f] (act : ∀ x, u (.ofAdd x) ≫ f = v (.ofAdd (δ x)))
    (g : Y ⟶ L) [IsMonHom g]
    (dual : ∀ y, v (.ofAdd y) ≫ g = labels c p prod (.ofAdd (d y))) :
    actsBy c p prod w (π₀ ≫ f ≫ g) M := by
  intro i j
  obtain ⟨r,hr,entry⟩ := mat i j
  suffices e : (fun x => endAction c p prod (π₀ ≫ f ≫ g) (Pi.single j x) i) = r by
    rw [e]
    exact entry
  funext x
  obtain ⟨z,hz⟩ := u.surjective (c (.ofAdd x) ≫ axis p prod j ≫ π₀)
  have ad := hr x
  rw [axisDifference_pull,axisDifference,← hz,show u z = u (.ofAdd z.toAdd) from rfl,
    tr,restrict] at ad
  have e := endAction_apply c p prod (π₀ ≫ f ≫ g) (Pi.single j x)
  rw [← on_axis,Category.assoc,← Category.assoc (axis p prod j),
    ← Category.assoc,← hz,
    show u z = u (.ofAdd z.toAdd) from rfl,← Category.assoc,act,dual] at e
  have eq := Multiplicative.ofAdd.injective ((labels c p prod).injective e)
  exact (congrFun eq i).symm.trans (O.injective ad)

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
