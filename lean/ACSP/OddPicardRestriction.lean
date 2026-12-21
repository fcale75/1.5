import ACSP.LinePicardRepresentatives

/-! # The restricted family of representatives on the kernel -/
namespace ACSP.Inversion.ProjectivePair.Cech.OddCohomology
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
noncomputable section
variable {k : Type} [Field k]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    (p : X ⟶ Y) [IsMonHom p] (i : Y ⟶ X) [IsMonHom i] (split : i ≫ p = 𝟙 Y)
set_option maxHeartbeats 1200000

namespace Projection
local notation "K₀" => equalizer p (1 : X ⟶ Y)

variable {G : Type} [AddCommGroup G] (u : Multiplicative G ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X))
    (e : AddMonoid.End G) (kill : ∀ x : e.range, u (.ofAdd x.val) ≫ p = 1)
    (proj : ∀ z : G, u (.ofAdd z) ≫ p ≫ i = u (.ofAdd (z - e z)))

open ACSP.Arithmetic.HamiltonSplit LocalFrameMap
variable {L : X.left.Modules} {N : Y.left.Modules} {D₁ : LocalFunctions.FirstBundle k e.range}


variable {H : Type} [AddCommGroup H] {E : H → X.left.Modules}
    {invC : H →+ H} {δ : H → (G →+ H)}
    (D : PicardRepresentatives u E invC δ) (a : H)

theorem negation_inclusion :
    negation p i split ≫ inclusion p = inclusion p ≫ (𝟙 X)⁻¹ := by
  let v := inclusion p ≫ (𝟙 X)⁻¹
  have h : v ≫ p = 1 := by
    unfold v
    rw [GrpObj.comp_inv,Category.comp_id,GrpObj.inv_comp,inclusion_p,inv_one]
  rw [negation,Category.assoc,Category.assoc,first_inclusion,← Category.assoc (inclusion p)]
  change v ≫ ((𝟙 X) / (p ≫ i)) = v
  rw [GrpObj.comp_div,Category.comp_id,← Category.assoc,h,one_comp,div_one]

abbrev onKernel (E : H → X.left.Modules) (a : H) :=
  (Scheme.Modules.pullback (inclusion p).left).obj (E a)

include D in
theorem restricted_negative (symm : invC a = a) :
    Nonempty ((Scheme.Modules.pullback (negation p i split).left).obj (onKernel p E a) ≅
      onKernel p E a) := by
  obtain ⟨h⟩ := D.inverse a
  rw [symm] at h
  exact ⟨compositePull (E a) (g := (negation p i split).left) (f := (inclusion p).left)
      (congrArg (fun t : K₀ ⟶ X => t.left) (negation_inclusion p i split)) ≪≫
    (compositePull (E a) (g := (inclusion p).left) (f := inverseMap X) rfl).symm ≪≫
    (Scheme.Modules.pullback (inclusion p).left).mapIso h⟩

include D kill in
theorem restricted_translation (x : e.range) :
    Nonempty ((Scheme.Modules.pullback (shift p i u e split x).left).obj (onKernel p E a) ≅
      onKernel p E (a + δ a x.val)) :=
  ⟨(restrictShift p i u e split kill x (E a)).symm ≪≫
    (compositePull (E a) (g := (inclusion p).left)
      (f := (rightTranslate (u (.ofAdd x.val))).left) rfl).symm ≪≫
    (Scheme.Modules.pullback (inclusion p).left).mapIso (D.translate a x.val).some⟩

end Projection
end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology
