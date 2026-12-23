import StalkProducts
import ACSP.LineBundleSections

/-! # Detecting the trivial line bundle by a global frame -/
namespace ACSP.Inversion.ProjectivePair.Cech.StalkLines
open AlgebraicGeometry CategoryTheory TopologicalSpace LocalFrameMap
open OAI.NumberTheory.Transcendence
noncomputable section
set_option maxHeartbeats 1100000
variable {X : Scheme.{0}} (L : X.Line) {U V : X.Opens}
attribute [local instance] sectionsModule LineClassGroup.group

theorem principal_of_frame (s : Sec L ⊤) (hs : LocalFrameMap.FrameOn (bundle L) ⊤ s) :
    X.pic L = 0 := by
  let t : X.Raw := s.extend
  have reg : L.Reg t := fun x => regular L s (show x ∈ (⊤ : X.Opens) from trivial)
  have unit : IsUnit t := by
    apply Pi.isUnit_iff.mpr
    intro x
    obtain ⟨u,hu⟩ := L.exists_frame' x
    obtain ⟨V,hx,h⟩ := LineBundle.RegAt.exists_regOn hu
    obtain ⟨a,ha⟩ := (hs V le_top).2 (make L h)
    have e : X.germOs V x hx a * t x = u.val x := by
      unfold t
      rw [s.extend_of_mem (show x ∈ (⊤ : X.Opens) from trivial)]
      exact congrArg (fun b : Sec L V => val L b x hx) ha
    exact isUnit_of_mul_isUnit_right (e.symm ▸ (u.isUnit.map (Pi.evalRingHom X.Os x)) :
      IsUnit (X.germOs V x hx a * t x))
  obtain ⟨u,hu⟩ := unit
  have h : L.Reg u.val := hu.symm ▸ reg
  rw [LineBundle.Reg.eq_principalLine h,X.pic_principalLine]

theorem toClasses_injective (P : PicardFunctor) (X : Scheme.{0}) :
    Function.Injective (toClasses P X) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro c hc
  obtain ⟨A,rfl⟩ := X.pic_surjective c
  rw [toClasses_pic] at hc
  have eq : send P (1 : X.Line) = send P A := by
    rw [hc,← toClasses_pic, X.pic_one, map_zero]
  obtain ⟨e⟩ := ((P.pic X).iso _ _ (line 1) (line A)).mp eq
  let i := (trivial_bundle (1 : X.Line) 1 (LineBundle.reg_one _)).some.symm ≪≫ e
  exact principal_of_frame A _ (frame_iso i (functions_frame ⊤))

end
end ACSP.Inversion.ProjectivePair.Cech.StalkLines
