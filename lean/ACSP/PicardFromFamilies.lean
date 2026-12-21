import ACSP.PicardDualFamilies

/-! # The homomorphism associated to a class and the class of a graph -/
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

def hom (faith : Function.Injective ev) : A →+ H :=
  AddMonoidHom.mk' (fun a => (D.polar a).choose) (by
    intro a b
    refine faith (AddMonoidHom.ext fun x => D.inj ?_)
    rw [map_add,AddMonoidHom.add_apply,map_add,← (D.polar (a+b)).choose_spec,
      ← (D.polar a).choose_spec,← (D.polar b).choose_spec,map_add]
    abel)

theorem translate (a : A) (x : G) :
    P.pullClass P (rightTranslate (v (.ofAdd x))).left a - a = embed (ev (D.hom faith a) x) :=
  (D.polar a).choose_spec x

theorem representatives : PicardRepresentatives v P.rep (P.pullClass P (inverseMap X))
    (fun a => embed.comp (ev (D.hom faith a))) where
  line := P.line
  faithful := P.faithful
  add := P.add
  inverse a := ⟨P.comparison P _ a⟩
  translate a x := by
    apply (P.pull_iff P _ _ _).mp
    rw [AddMonoidHom.comp_apply,← D.translate faith a x]
    abel

variable [IsAlgClosed k] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
theorem negate (a : A) (zero : D.hom faith a = 0) :
    P.pullClass P (inverseMap X) a = -a := by
  apply S.universal.negate P S.double a
  intro y
  obtain ⟨x,rfl⟩ := v.surjective y
  apply sub_eq_zero.mp
  have eq := D.translate faith a x.toAdd
  rw [zero,map_zero,AddMonoidHom.zero_apply,map_zero] at eq
  exact eq

def graph (f : H) : A := diagonalClass P S.double (D.family f)

variable [CharP k 2]
theorem symmetric (f : H) :
    P.pullClass P (inverseMap X) (D.graph f) = D.graph f :=
  (D.axes f).symmetric S.triple (S.universal.faces P S.double S.triple)

theorem associated (f : H) : D.hom faith (D.graph f) = f + t f := by
  refine faith (AddMonoidHom.ext fun x => D.inj ?_)
  rw [← D.translate,graph,(D.axes f).polarization S.triple (S.universal.faces P S.double S.triple),
    D.first,D.second,map_add,AddMonoidHom.add_apply,map_add]

end DualFamilies
end
end ACSP.Inversion.ProjectivePair.Cech
