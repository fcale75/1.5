import ACSP.CurveEntryAction
import ACSP.DualCurveProduct

/-! # Detecting an endomorphism of an elliptic power by its matrix -/
namespace ACSP.Arithmetic.HamiltonSplit.TateQuotient.CurveMap
open Inversion HamiltonCurve ProjectivePair Hermitian.QuaternionModel.Hamilton
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj Inversion.ProjectivePair.Cech
open LocalFrameMap PicardSystem
noncomputable section
open scoped Classical Quaternion
variable {k J : Type} [Field k] [IsAlgClosed k] [CharP k 2] [DecidableEq J]
    {E P : Over (Spec (CommRingCat.of k))} [GrpObj E] [GrpObj P]
    (c : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E))
    (p : J → (P ⟶ E)) [∀ i, IsMonHom (p i)]
    (prod : IsLimit (Fan.mk (f := fun _ : J => E) P p))
set_option maxHeartbeats 3400000

def endAction (f : P ⟶ P) [IsMonHom f] : (J → Points k) →+ (J → Points k) :=
  let u := labels c p prod
  AddMonoidHom.mk' (fun x => (u.symm (u (.ofAdd x) ≫ f)).toAdd) (by
    intro x y
    rw [ofAdd_add,map_mul,mul_comp,map_mul]
    rfl)

omit [IsAlgClosed k] [CharP k 2] [DecidableEq J] in
theorem endAction_apply (f : P ⟶ P) [IsMonHom f] (x : J → Points k) :
    labels c p prod (.ofAdd x) ≫ f = labels c p prod (.ofAdd (endAction c p prod f x)) :=
  ((labels c p prod).apply_symm_apply _).symm

def actsBy (w : Omega k) (f : P ⟶ P) [IsMonHom f] (M : Matrix J J Rational) : Prop :=
  ∀ i j, curveEntry w (fun x => endAction c p prod f (Pi.single j x) i) (M i j)

variable [Fintype J] [IsProper P.hom] [IsReduced P.left]
    [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]
    {c p prod} {w : Omega k} {f g : P ⟶ P} [IsMonHom f] [IsMonHom g]
    {M : Matrix J J Rational}

theorem actsBy.unique (hf : actsBy c p prod w f M) (hg : actsBy c p prod w g M) :
    f = g := by
  apply proper_ext
  intro x
  obtain ⟨y,rfl⟩ := (labels c p prod).surjective x
  change labels c p prod (.ofAdd y.toAdd) ≫ f = labels c p prod (.ofAdd y.toAdd) ≫ g
  rw [endAction_apply,endAction_apply]
  congr 2
  have h : ∑ j, Pi.single j (y.toAdd j) = y.toAdd := by
    funext i
    rw [Finset.sum_apply,Finset.sum_eq_single i,Pi.single_eq_same]
    · exact fun j _ ne => Pi.single_eq_of_ne ne.symm _
    simp
  rw [← h,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  funext i
  exact congrFun ((hf i j).action (hg i j)) _

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient.CurveMap
