import ACSP.DeckKernel

/-! # An étale scheme over an algebraically closed field is a sum of points -/
namespace ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
noncomputable section

variable {k : Type} [Field k] [IsAlgClosed k] {Z : Scheme.{0}}
    (p : Z ⟶ Spec (CommRingCat.of k)) [Etale p]
local notation "S" => Spec (CommRingCat.of k)

theorem etale_sections_coproduct {I : Type} (s : I → (S ⟶ Z))
    (sec : ∀ i, s i ≫ p = 𝟙 S) (inj : Function.Injective s)
    (all : ∀ x : S ⟶ Z, x ≫ p = 𝟙 S → ∃ i, s i = x) :
    Nonempty (IsColimit (Cofan.mk Z s)) := by
  have : ∀ i, IsOpenImmersion (s i) := fun i => etale_section (sec i)
  apply nonempty_isColimit_cofanMk_of (X := fun _ : I => S) s
  · apply top_unique
    intro z _
    let K := Z.residueField z
    obtain ⟨i,b,h⟩ := open_cover_from_sections p s
      (fun x hx => by
        obtain ⟨i,rfl⟩ := all x hx
        exact ⟨i,𝟙 S,Category.id_comp _⟩)
      (K := K) (Z.fromSpecResidueField z)
    let t := IsLocalRing.closedPoint K
    apply Opens.mem_iSup.mpr
    refine ⟨i,b t,?_⟩
    exact (congrArg (fun a : Spec (CommRingCat.of K) ⟶ Z => a t) h).trans
      (Z.fromSpecResidueField_apply z t)
  · intro i j ne
    apply disjoint_iff_inf_le.mpr
    intro z h
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := h
    exfalso
    apply ne
    apply inj
    apply ext_of_apply_closedPoint_eq p (sec i) (sec j)
    have h₁ : a = IsLocalRing.closedPoint k := Subsingleton.elim _ _
    have h₂ : b = IsLocalRing.closedPoint k := Subsingleton.elim _ _
    rw [h₁] at ha
    rw [h₂] at hb
    exact ha.trans hb.symm

end
end ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
