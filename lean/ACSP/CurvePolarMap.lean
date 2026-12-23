import ACSP.CurveOrderMap

/-! # A polarization endomorphism of the elliptic curve is scalar -/
namespace ACSP.Arithmetic.Dihedral
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open Hermitian Hermitian.Orders
open ACSP.Arithmetic.HamiltonSplit TateQuotient CurveMap
noncomputable section
set_option maxHeartbeats 2400000
variable {k : Type} [Field k] {d : AbelianInvariants k}
    {E : Over (Spec (CommRingCat.of k))} [GrpObj E] [IsCommMonObj E]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

namespace CurveOrderMap
variable [IsAlgClosed k] [IsProper E.hom] [AlgebraicGeometry.IsIntegral E.left]
    [GeometricallyIntegral E.hom] {A : Type} [AddCommGroup A]
    (P : PicardSystem E.left A) (T : PicardProducts E) (a : A)
    (sep : Function.Injective fun x => P.pullClass P (rightTranslate x).left a)
attribute [local instance] PicardProducts.c PicardProducts.a PrincipalRR.hom

omit [IsCommMonObj E] [IsAlgClosed k] [IsProper E.hom] [AlgebraicGeometry.IsIntegral E.left]
    [GeometricallyIntegral E.hom] in
include sep in
theorem injective_change : Function.Injective fun x => changeAt P x a :=
  fun _ _ h => sep (sub_left_injective h)

variable {O : Type} [Ring O] (u : CurveOrderMap O E)
include sep in
omit [IsCommMonObj E] [GeometricallyIntegral E.hom] in
theorem ext_change {x y : O}
    (h : ∀ z : pt ⟶ E, changeAt P (z ≫ u.endo x) a = changeAt P (z ≫ u.endo y) a) :
    x = y := by
  apply u.faith
  apply proper_ext
  exact fun z => injective_change P a sep (h z)

omit [IsCommMonObj E] in
include sep T in
theorem polar_map (law : AbelianLaws d) (pr : d.principal (X := E) (P.rep a)) :
    ∃ p : A →+ O, p a = 1 ∧ (∀ b, ∃ m : ℤ, m^2 = u.degree d (p b)) ∧
      ∀ b (x : pt ⟶ E), changeAt P x b = changeAt P (x ≫ u.endo (p b)) a := by
  obtain ⟨V⟩ := (law.index E).rr P a pr
  choose f hf using fun b => u.full (V.polar b) inferInstance
  have rel (b : A) (x : pt ⟶ E) : changeAt P x b = changeAt P (x ≫ u.endo (f b)) a := by
    rw [hf]
    exact V.translation b x
  have add (b c : A) : f (b+c) = f b + f c := by
    apply ext_change P a sep u
    intro z
    rw [u.add,comp_mul,change_mul P T,← rel,← rel,← rel,map_add]
  refine ⟨AddMonoidHom.mk' f add,?_,?_,rel⟩
  · apply ext_change P a sep u
    intro z
    rw [u.one,Category.comp_id]
    exact (rel a z).symm
  · intro b
    refine ⟨coherentEuler E.hom (d.dim E) (P.rep b),?_⟩
    change _ = (d.degree (u.endo (f b)) : ℤ)
    rw [hf]
    exact V.rr b

end CurveOrderMap

end
end ACSP.Arithmetic.Dihedral
