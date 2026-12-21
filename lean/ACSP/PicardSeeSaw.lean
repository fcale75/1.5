import ACSP.PicardCubeRigidity

/-! # The see-saw principle for the square of a proper group

Base change by the constant endomorphism with value y tests the
restriction to X times y. This avoids choosing representatives for
line bundles on the point or the product with the point. -/
namespace ACSP.Inversion.ProjectivePair.Cech.PicardSystem
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap OddCohomology
noncomputable section
variable {k A B C : Type} [Field k] [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X]
    (H : Poincare X) (P : PicardSystem X.left A) (S : PicardSystem (X ⨯ X).left B)
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
local notation "p" => (prod.fst : X ⨯ X ⟶ X)
local notation "q" => (prod.snd : X ⨯ X ⟶ X)
set_option maxHeartbeats 1700000

variable [IsAlgClosed k] [IsProper X.hom] [AlgebraicGeometry.IsReduced X.left]

include H P in
theorem Poincare.seesaw (b : B)
    (fibers : ∀ y : pt ⟶ X, S.pullClass P (prod.lift (𝟙 X) (toBase X ≫ y)).left b = 0)
    (axis : S.pullClass P (prod.lift (1 : X ⟶ X) (𝟙 X)).left b = 0) :
    b = 0 := by
  obtain ⟨f,h,_⟩ := H.universal P S b
  obtain ⟨z,hz,unique⟩ := H.universal P S 0
  have := H.sep
  have := H.lft
  have eq : f = z := by
    apply Rigidity.ext_on_points isOpen_univ dense_univ
    intro y _
    let g := toBase X ≫ y
    have e : prod.map (𝟙 X) g = p ≫ prod.lift (𝟙 X) g := by
      apply prod.hom_ext
      · simp
      simp [g,← Category.assoc,comp_toBase]
    have kill : S.pullClass S (prod.map (𝟙 X) g).left b = 0 := by
      rw [e,Over.comp_left,S.pull_comp P S]
      unfold g
      rw [fibers,map_zero]
    have eq₁ := h.change_base P S g
    have eq₂ := hz.change_base P S g
    rw [kill] at eq₁
    rw [map_zero] at eq₂
    have same := (unique _ eq₁).trans (unique _ eq₂).symm
    have ptid : y ≫ toBase X = 𝟙 pt := (comp_toBase y).trans (by ext1; rfl)
    simpa only [g,← Category.assoc,ptid,Category.id_comp] using congrArg (fun m => y ≫ m) same
  rw [eq] at h
  obtain ⟨a,rfl⟩ := h.vertical hz
  let j := prod.lift (1 : X ⟶ X) (𝟙 X)
  have e : j.left ≫ (q).left = 𝟙 X.left := congrArg Over.Hom.left (show j ≫ q = 𝟙 X from prod.lift_snd _ _)
  rw [← P.pull_comp S P,e,P.pull_id] at axis
  rw [axis,map_zero]

end
end ACSP.Inversion.ProjectivePair.Cech.PicardSystem
