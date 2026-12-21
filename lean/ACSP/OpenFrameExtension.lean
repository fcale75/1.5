import ACSP.PullSectionUniversal

/-! # Restricting to an open and pushing back to the same scheme -/
namespace ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
open AlgebraicGeometry CategoryTheory
noncomputable section
variable {X : Scheme.{0}} {M P : X.Modules} {U V W : X.Opens}

abbrev onOpen (M : X.Modules) (U : X.Opens) : X.Modules :=
  (Scheme.Modules.pushforward U.ι).obj (M.restrict U.ι)

def toOpen (M : X.Modules) (U : X.Opens) : M ⟶ onOpen M U :=
  (Scheme.Modules.restrictAdjunction U.ι).unit.app M

theorem bijective_res (M : X.Modules) (a : V ≤ U) (eq : V = U) :
    Function.Bijective (res M a) := by
  subst V
  change Function.Bijective (M.presheaf.map (𝟙 (.op U)))
  rw [M.presheaf.map_id]
  exact Function.bijective_id

theorem onOpen_local (M : X.Modules) (U : X.Opens) : FromOpen (onOpen M U) U := by
  intro V
  apply bijective_res (M.restrict U.ι)
    (show U.ι ⁻¹ᵁ (V ⊓ U) ≤ U.ι ⁻¹ᵁ V from fun _ h => h.1)
  ext x
  exact ⟨fun h => h.1,fun h => ⟨h,x.property⟩⟩

theorem toOpen_bijective (M : X.Modules) (h : V ≤ U) :
    Function.Bijective ((toOpen M U).app V) := by
  apply bijective_res M (U.ι.image_preimage_le V)
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf]
  simpa using inf_eq_right.mpr h

theorem toOpen_frame {e : Γ(M,U)} (he : FrameOn M U e) :
    FrameOn (onOpen M U) U ((toOpen M U).app U e) := by
  intro V a
  rw [← naturality]
  have eq : (fun r : Γ(X,V) => r • (toOpen M U).app V (res M a e)) =
      (toOpen M U).app V ∘ (fun r : Γ(X,V) => r • res M a e) :=
    funext fun r => ((toOpen M U).app_smul r _).symm
  unfold TensorFrame.Generator
  rw [eq]
  exact (toOpen_bijective M a).comp (he V a)

abbrev functions (X : Scheme.{0}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

def constantOne (U : X.Opens) : Γ(functions X,U) := (1 : Γ(X,U))

theorem functions_frame (U : X.Opens) : FrameOn (functions X) U (constantOne U) := by
  intro V a
  change Function.Bijective (fun r : Γ(X,V) => r * X.presheaf.map (homOfLE a).op 1)
  simp only [map_one,mul_one]
  exact Function.bijective_id

end
end ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
