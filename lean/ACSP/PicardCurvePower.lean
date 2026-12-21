import ACSP.PicardOriginDegree
import ACSP.RestrictTranslations

/-! # Pullback of degree zero classes by multiplication on the elliptic curve -/
namespace ACSP.Inversion.ProjectivePair.Cech.PicardSystem
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap OddCohomology
noncomputable section
variable {k G A : Type} [Field k] [AddCommGroup G] [AddCommGroup A]
    {E : Over (Spec (CommRingCat.of k))} [GrpObj E]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
set_option maxHeartbeats 1800000
attribute [local instance] PicardProducts.c PicardProducts.a
variable (v : Multiplicative G ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E))
    (P : PicardSystem E.left A)

variable {v P} (O : OriginClass v P)
    [CharP k 2] [IsAlgClosed k] [IsProper E.hom] [AlgebraicGeometry.IsIntegral E.left]
    (S : PicardProducts E)

include S in
theorem OriginClass.power (n : ℕ) (x : G) :
    P.pullClass P ((𝟙 E)^n).left (O.delta x) = O.delta (n • x) := by
  induction n with
  | zero =>
    rw [pow_zero,P.at_one,zero_smul,delta,ofAdd_zero,map_one,translate_one]
    rw [show P.pullClass P (Over.Hom.left (𝟙 E)) O.base = O.base from P.pull_id _,sub_self]
  | succ n ih =>
    rw [pow_succ,S.universal.additive P S.double P (O.delta x) (P.difference_fixed S O.base (v (.ofAdd x))),
      ih,show P.pullClass P (Over.Hom.left (𝟙 E)) (O.delta x) = O.delta x from P.pull_id _,
      succ_nsmul,O.add S]

end
end ACSP.Inversion.ProjectivePair.Cech.PicardSystem
