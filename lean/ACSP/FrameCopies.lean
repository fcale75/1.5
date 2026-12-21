import ACSP.AffineFrameIso

/-! # A frame for a direct sum of copies of a line bundle -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Module
noncomputable section
variable {X Y : Scheme.{0}} {k A : Type} [Field k] [CommRing A] [Algebra k A]
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k)}
    {f : Y ⟶ X} {L M N : X.Modules} {P : Y.Modules}
    {I : Type} [Fintype I]
set_option maxHeartbeats 1300000

open CategoryTheory.Limits
attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts
variable {U : X.Opens}

theorem frame_generator {e : Γ(L,U)} (h : LocalFrameMap.FrameOn L U e) :
    TensorFrame.Generator Γ(X,U) e := by
  have t := h U le_rfl
  change TensorFrame.Generator Γ(X,U) (L.presheaf.map (𝟙 (.op U)) e) at t
  rw [L.presheaf.map_id] at t
  exact t

theorem section_sum_bijective (p : X ⟶ Spec (CommRingCat.of k)) (L : X.Modules)
    (I : Type) [Fintype I] (U : X.Opens) :
    Function.Bijective (fun x : I → Γ(L,U) => ∑ i, (copyIn L i).app U (x i)) := by
  classical
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨fun y i => (copyOut L i).app U y,?_,?_⟩
  · intro x
    funext i
    change (copyOut L i).app U (∑ j, (copyIn L j).app U (x j)) = x i
    rw [map_sum,Finset.sum_eq_single i]
    · change (copyIn L i ≫ copyOut L i).app U (x i) = _
      rw [show copyIn L i ≫ copyOut L i = 𝟙 L from biproduct.ι_π_self (fun _ : I => L) i]
      rfl
    · intro j _ ne
      change (copyIn L j ≫ copyOut L i).app U (x j) = _
      rw [show copyIn L j ≫ copyOut L i = 0 from biproduct.ι_π_ne (fun _ : I => L) ne,
        Scheme.Modules.Hom.zero_app]
      rfl
    · simp
  intro y
  have eq : ∑ i : I, copyOut L i ≫ copyIn L i = 𝟙 (copies L I) :=
    biproduct.total (f := fun _ : I => L)
  have h := congrArg (sectionsAt (P := copies L I) p U y) eq
  rw [map_sum] at h
  exact h

theorem copy_basis (p : X ⟶ Spec (CommRingCat.of k)) (I : Type) [Fintype I]
    {e : Γ(L,U)} (frame : LocalFrameMap.FrameOn L U e) :
    Function.Bijective (fun c : I → Γ(X,U) => ∑ i, (copyIn L i).app U (c i • e)) := by
  have h := frame_generator frame
  have bij : Function.Bijective (fun c : I → Γ(X,U) => fun i => c i • e) := by
    constructor
    · intro a b eq
      exact funext fun i => h.1 (congrFun eq i)
    · intro x
      choose a ha using fun i => h.2 (x i)
      exact ⟨a,funext ha⟩
  exact (section_sum_bijective p L I U).comp bij

end
end ACSP.Inversion.ProjectivePair.Cech
