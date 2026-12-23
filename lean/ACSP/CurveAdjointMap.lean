import ACSP.CurvePolarMap
import ACSP.DihedralRowDifference
import ACSP.PicardPrimitive

/-! # Computing the adjoint on the curve by polarizing the pullback

Write Q(b) for the relative polarization of the pullback of H by b.
The mixed term of Q(b+1) gives b plus its adjoint.
-/
namespace ACSP.Arithmetic.Dihedral
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open Hermitian Hermitian.Orders
open ACSP.Arithmetic.HamiltonSplit TateQuotient CurveMap
noncomputable section
set_option maxHeartbeats 2400000
variable {k : Type} [Field k] {d : AbelianInvariants k}
    {E : Over (Spec (CommRingCat.of k))} [GrpObj E]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

namespace CurveOrderMap
variable [IsAlgClosed k] [IsProper E.hom] [AlgebraicGeometry.IsIntegral E.left]
    [GeometricallyIntegral E.hom] {A : Type} [AddCommGroup A]
    (P : PicardSystem E.left A) (T : PicardProducts E) (a : A)
    (sep : Function.Injective fun x => P.pullClass P (rightTranslate x).left a)
attribute [local instance] PicardProducts.c PicardProducts.a PrincipalRR.hom

variable {O : Type} [Ring O] (u : CurveOrderMap O E)

include T in
theorem pull_add (b c : O) (x : pt ⟶ E) :
    P.pullClass P (u.endo (b+c)).left (changeAt P x a) =
    P.pullClass P (u.endo b).left (changeAt P x a) +
    P.pullClass P (u.endo c).left (changeAt P x a) := by
  rw [u.add]
  apply T.universal.additive P T.double P
  intro y
  have e := change_translate P T a x y
  rw [change_value,change_value] at e
  rw [change_value,map_sub]
  rw [sub_eq_iff_eq_add.mp e]
  abel

include T sep in
theorem adjoint_map (p : A →+ O)
    (rel : ∀ b (x : pt ⟶ E), changeAt P x b = changeAt P (x ≫ u.endo (p b)) a) :
    ∃ t : O →+ O, t 1 = 1 ∧ (∀ b, t b * b = p (P.pullClass P (u.endo b).left a)) ∧
      ∀ b (x : pt ⟶ E), P.pullClass P (u.endo b).left (changeAt P x a) =
        changeAt P (x ≫ u.endo (t b)) a := by
  let Q := fun b => p (P.pullClass P (u.endo b).left a)
  let t := fun b => Q (b+1) - Q b - b - 1
  have diag (b : O) (x : pt ⟶ E) : P.pullClass P (u.endo b).left
      (changeAt P (x ≫ u.endo b) a) = changeAt P (x ≫ u.endo (Q b)) a := by
    rw [← pull_change]
    exact rel _ _
  have eq (b : O) (x : pt ⟶ E) : P.pullClass P (u.endo b).left (changeAt P x a) =
      changeAt P (x ≫ u.endo (t b)) a := by
    let ev : O →+ A := AddMonoidHom.mk' (fun c => changeAt P (x ≫ u.endo c) a)
      (fun c e => by rw [u.add,comp_mul,change_mul P T])
    have h := diag (b+1) x
    have id (z : A) : P.pullClass P (u.endo 1).left z = z := by
      rw [u.one]
      exact P.pull_id z
    rw [pull_add P T a u,u.add b 1,comp_mul,change_mul P T,id,map_add,diag,
      u.one,Category.comp_id] at h
    change _ = ev (t b)
    unfold t
    rw [map_sub,map_sub,map_sub]
    change _ = changeAt P (x ≫ u.endo (Q (b+1))) a - changeAt P (x ≫ u.endo (Q b)) a -
      changeAt P (x ≫ u.endo b) a - changeAt P (x ≫ u.endo 1) a
    rw [u.one,Category.comp_id,← h]
    abel
  have add (b c : O) : t (b+c) = t b + t c := by
    apply ext_change P a sep u
    intro x
    rw [u.add (t b),comp_mul,change_mul P T,← eq,← eq,← eq,pull_add P T a u]
  refine ⟨AddMonoidHom.mk' t add,?_,?_,eq⟩
  · apply ext_change P a sep u
    intro x
    change changeAt P (x ≫ u.endo (t 1)) a = _
    rw [← eq,u.one,Category.comp_id]
    exact P.pull_id _
  · intro b
    apply ext_change P a sep u
    intro x
    rw [u.mul,← Category.assoc]
    exact (eq b (x ≫ u.endo b)).symm.trans (diag b x)

end CurveOrderMap

end
end ACSP.Arithmetic.Dihedral
