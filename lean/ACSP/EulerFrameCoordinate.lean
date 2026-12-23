import ACSP.LineExtensionAffine
import ACSP.FrameInverseImage
import ACSP.DeckLineBundle
namespace ACSP.Polarization.Euler
open AlgebraicGeometry CategoryTheory Inversion Inversion.ProjectivePair.Cech LocalFrameMap
noncomputable section
set_option maxHeartbeats 2400000
variable {X Y : Scheme.{0}} {M N L : X.Modules} {U : X.Opens}

theorem global_res [AlgebraicGeometry.IsIntegral X] (h : locallyFreeOne M)
    (ne : (U : Set X).Nonempty) :
    Function.Injective (LocalFrameMap.res M (show U ≤ ⊤ from le_top)) := by
  intro x y eq
  choose v mem e fr using h
  have cov : (⊤ : X.Opens) ≤ ⨆ i, v i := fun z _ =>
    TopologicalSpace.Opens.mem_iSup.mpr ⟨z,mem z⟩
  let F : TopCat.Sheaf Ab X := ⟨M.presheaf,M.isSheaf⟩
  apply F.eq_of_locally_eq' v ⊤ (fun i => homOfLE le_top) cov
  intro i
  apply LineExtension.determined (fr i) le_rfl ne
  have a := congrArg (LocalFrameMap.res M (inf_le_right : v i ⊓ U ≤ U)) eq
  unfold LocalFrameMap.res at *
  rw [SectionProduct.restrict_twice,SectionProduct.restrict_twice] at a ⊢
  exact a

variable {e : Γ(M,U)} (h : TensorFrame.Generator Γ(X,U) e)

def coord : Γ(M,⊤) →+ Γ(X,U) where
  toFun t := (TensorFrame.trivialize e h).symm (LocalFrameMap.res M le_top t)
  map_zero' := by simp [LocalFrameMap.res]
  map_add' := by intros; simp [LocalFrameMap.res]

theorem coord_eq (t : Γ(M,⊤)) : coord h t • e = LocalFrameMap.res M le_top t :=
  (TensorFrame.trivialize e h).apply_symm_apply _

theorem coord_inj [AlgebraicGeometry.IsIntegral X] (line : locallyFreeOne M)
    (ne : (U : Set X).Nonempty) : Function.Injective (coord h) := by
  intro x y eq
  apply global_res line ne
  rw [← coord_eq h,← coord_eq h y,eq]

end
end ACSP.Polarization.Euler
