import ACSP.PointImageSequence

/-! # Constants on an open containing a rational point -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules
noncomputable section
variable {X : Scheme.{0}} {k : Type} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {z : Spec (CommRingCat.of k) ⟶ X}
    {L : X.Modules} {U : X.Opens} {N : (Spec (CommRingCat.of k)).Modules}

set_option maxHeartbeats 800000

namespace PointImage

variable (rat : z ≫ p = 𝟙 _)

theorem preimage_top (mem : z (IsLocalRing.closedPoint k) ∈ U) : z ⁻¹ᵁ U = ⊤ := by
  apply top_unique
  intro x _
  exact (Subsingleton.elim (IsLocalRing.closedPoint k) x ▸ mem : z x ∈ U)

include rat in
theorem scalar_formula (a : k) :
    z.app U (scalars p U a) =
    (Spec (CommRingCat.of k)).presheaf.map
      (homOfLE (show z ⁻¹ᵁ U ≤ ⊤ from le_top)).op
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv a) := by
  let b := (Scheme.ΓSpecIso (CommRingCat.of k)).inv
  let i := (homOfLE (show U ≤ ⊤ from le_top)).op
  have nat : X.presheaf.map i ≫ z.app U =
      z.appTop ≫ (Spec (CommRingCat.of k)).presheaf.map (homOfLE le_top).op :=
    z.naturality i
  have h : (b ≫ p.appTop ≫ X.presheaf.map i) ≫ z.app U =
      b ≫ (Spec (CommRingCat.of k)).presheaf.map (homOfLE le_top).op := by
    rw [Category.assoc,Category.assoc,nat,← Category.assoc p.appTop,
      ← Scheme.Hom.comp_appTop,rat,Scheme.Hom.id_appTop,Category.id_comp]
  exact congrArg (fun f : CommRingCat.of k ⟶ Γ(Spec (CommRingCat.of k),z ⁻¹ᵁ U) => f.hom a) h

include rat in
theorem scalar_bijective (mem : z (IsLocalRing.closedPoint k) ∈ U) :
    Function.Bijective (fun a : k => z.app U (scalars p U a)) := by
  have aux (V : (Spec (CommRingCat.of k)).Opens) (e : V = ⊤) :
      Function.Bijective (fun a : k => (Spec (CommRingCat.of k)).presheaf.map
        (homOfLE (show V ≤ ⊤ from le_top)).op ((Scheme.ΓSpecIso (CommRingCat.of k)).inv a)) := by
    subst V
    let i := Scheme.ΓSpecIso (CommRingCat.of k)
    change Function.Bijective (fun a : k =>
      (Spec (CommRingCat.of k)).presheaf.map (𝟙 _) (i.inv a))
    rw [CategoryTheory.Functor.map_id]
    exact Function.bijective_iff_has_inverse.mpr ⟨i.hom,
      fun a => ConcreteCategory.congr_hom i.inv_hom_id a,
      fun x => ConcreteCategory.congr_hom i.hom_inv_id x⟩
  simp_rw [scalar_formula rat]
  exact aux _ (preimage_top mem)

include rat in
theorem point_basis (mem : z (IsLocalRing.closedPoint k) ∈ U)
    (e : Γ(N,z ⁻¹ᵁ U)) (he : TensorFrame.Generator Γ(Spec (CommRingCat.of k),z ⁻¹ᵁ U) e) :
    Function.Bijective (fun a : k => a • (show Sections p ((pushforward z).obj N) U from e)) :=
  he.comp (scalar_bijective rat mem)

end PointImage

end
end ACSP.Inversion.ProjectivePair.Cech

