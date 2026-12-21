import ACSP.OpenFrameExtension

/-! # The pullback of a local frame generates all sections over the preimage -/
namespace ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
open AlgebraicGeometry CategoryTheory
noncomputable section
variable {X : Scheme.{0}} {M P : X.Modules} {U V W : X.Opens}

theorem generator_of_universal (e : Γ(M,U))
    (h : ∀ P : X.Modules, FromOpen P U → Function.Bijective (fun g : M ⟶ P => g.app U e)) :
    TensorFrame.Generator Γ(X,U) e := by
  let Q := onOpen (functions X) U
  let a := (toOpen (functions X) U).app U (constantOne U)
  have basis : FrameOn Q U a := toOpen_frame (functions_frame U)
  have gen : TensorFrame.Generator Γ(X,U) a := by
    have b := basis U le_rfl
    unfold res at b
    change TensorFrame.Generator Γ(X,U) (Q.presheaf.map (𝟙 (.op U)) a) at b
    rw [Q.presheaf.map_id] at b
    exact b
  obtain ⟨α,hα⟩ := (h Q (onOpen_local _ _)).2 a
  change α.app U e = a at hα
  let i := toOpen M U
  let β := lift basis (i.app U e) (onOpen_local M U)
  have hβ : β.app U a = i.app U e := lift_val basis _ _
  have eq : α ≫ β = i := by
    apply (h _ (onOpen_local M U)).1
    change β.app U (α.app U e) = i.app U e
    rw [hα,hβ]
  constructor
  · intro r s rs
    change r • e = s • e at rs
    apply gen.1
    change r • a = s • a
    rw [← hα,← α.app_smul,← α.app_smul,rs]
  intro x
  obtain ⟨r,hr⟩ := gen.2 (α.app U x)
  change r • a = α.app U x at hr
  refine ⟨r,(toOpen_bijective M (le_refl U)).1 ?_⟩
  change i.app U (r • e) = i.app U x
  rw [i.app_smul,← hβ,← β.app_smul,hr]
  exact congrArg (fun g : M ⟶ onOpen M U => g.app U x) eq

theorem pull_generator {Y : Scheme.{0}} (f : Y ⟶ X)
    {e : Γ(M,U)} (he : FrameOn M U e) :
    TensorFrame.Generator Γ(Y,f ⁻¹ᵁ U) (pullSection f M U e) :=
  generator_of_universal _ (fun _ h => pulled_universal f he h)

end
end ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
