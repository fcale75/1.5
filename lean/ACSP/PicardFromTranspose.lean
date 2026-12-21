import ACSP.PicardFromFamilies
import ACSP.DualTwistCompatibility

/-! # Constructing the Picard operations from the two restrictions -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap OddCohomology
open PicardSystem
noncomputable section
variable {k A G Y H : Type} [Field k] [AddCommGroup A] [AddCommGroup G]
    [AddCommGroup Y] [AddCommGroup H]
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
set_option maxHeartbeats 1500000
attribute [local instance] PicardProducts.c PicardProducts.a
variable {v : Multiplicative G ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)} {ev : H →+ (G →+ Y)}
    {t : H →+ H} {embed : Y →+ A} {P : PicardSystem X.left A} {S : PicardProducts X}

namespace DualFamilies
variable (D : DualFamilies v ev t embed P S) (faith : Function.Injective ev)

open Arithmetic.HamiltonSplit Hermitian.QuaternionModel.Hamilton
open scoped Quaternion Matrix
variable [IsAlgClosed k] [CharP k 2] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
    {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {O : Subring (Matrix (I × J) (I × J) Rational)}
    {mat : H →+ Matrix (I × J) (I × J) Rational}
    (g : X ⟶ X) (u : G →+ G)
    (act : ∀ x, v (.ofAdd x) ≫ g = v (.ofAdd (u x)))

include act in
theorem pull_hom (d : Y →+ Y) (m : H →+ H)
    (dual : ∀ y, P.pullClass P g.left (embed y) = embed (d y))
    (formula : ∀ h x, ev (m h) x = d (ev h (u x))) (a : A) :
    D.hom faith (P.pullClass P g.left a) = m (D.hom faith a) := by
  have : IsMonHom g := SquareZero.hom_of_labels v v g u act
  refine faith (AddMonoidHom.ext fun x => D.inj ?_)
  have eq := (D.representatives faith).translation_pull P.onto g a x (u x) (act x)
  simp only [AddMonoidHom.comp_apply] at eq
  rw [formula,← dual]
  exact eq

include act in
theorem pull_inverse (a : A) :
    P.pullClass P (inverseMap X) (P.pullClass P g.left a) =
      P.pullClass P g.left (P.pullClass P (inverseMap X) a) := by
  have : IsMonHom g := SquareZero.hom_of_labels v v g u act
  have e : (𝟙 X)⁻¹ ≫ g = g ≫ (𝟙 X)⁻¹ := by
    rw [GrpObj.comp_inv,Category.comp_id,GrpObj.inv_comp,Category.id_comp]
  rw [← P.pull_comp P P,← P.pull_comp P P,show inverseMap X ≫ g.left = g.left ≫ inverseMap X from
    congrArg Over.Hom.left e]

def picard (faith : Function.Injective ev) (inj : Function.Injective mat)
    (dag : ∀ f, mat (t f) = (mat f)ᴴ)
    (g : O → (X ⟶ X)) (u : O → G →+ G)
    (act : ∀ r x, v (.ofAdd x) ≫ g r = v (.ofAdd (u r x)))
    (d : O → Y →+ Y) (m : O → H →+ H)
    (dual : ∀ r y, P.pullClass P (g r).left (embed y) = embed (d r y))
    (formula : ∀ r h x, ev (m r h) x = d r (ev h (u r x)))
    (adj : ∀ r h, mat (m r h) = r.valᴴ * mat h * r.val) :
    Picard O A mat where
  faithful := inj
  inv := P.pullClass P (inverseMap X)
  hom := D.hom faith
  negate := D.negate faith
  pull r := P.pullClass P (g r).left
  comm r := pull_inverse (P := P) (g r) (u r) (act r)
  adjoint r a := by
    rw [D.pull_hom faith (g r) (u r) (act r) (d r) (m r) (dual r) (formula r),adj]
  poincare := D.graph
  fixed := D.symmetric
  associated f := by rw [D.associated,map_add,dag]

end DualFamilies
end
end ACSP.Inversion.ProjectivePair.Cech
