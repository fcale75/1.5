import ACSP.SimpleZeroImage

/-! # Testing equality of two maps with image in the same affine open -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace LocalFrameMap RationalValue
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000
variable {k G : Type} [Field k] [Zero G] {X Y : Scheme.{0}} {U V : X.Opens}
    {p : X ⟶ Spec (CommRingCat.of k)} {r : G → (Spec (CommRingCat.of k) ⟶ X)}
    {L : X.Modules} {f : Y ⟶ X}

namespace PointFrames
variable (D : PointFrames p r L) {s : Sections p L ⊤}

theorem affine_lift (aff : IsAffineOpen U) (h : ⊤ ≤ f ⁻¹ᵁ U) :
    ∃ l : Y ⟶ Spec Γ(X,U), l ≫ aff.fromSpec = f ∧
      f.appLE U ⊤ h = (Scheme.ΓSpecIso Γ(X,U)).inv ≫ l.appTop := by
  have inside : Set.range f ⊆ Set.range aff.fromSpec := by
    rw [aff.range_fromSpec]
    rintro _ ⟨y,rfl⟩
    exact h (show y ∈ (⊤ : Y.Opens) from trivial)
  let l := IsOpenImmersion.lift aff.fromSpec f inside
  have sq : l ≫ aff.fromSpec = f := IsOpenImmersion.lift_fac _ _ _
  refine ⟨l,sq,?_⟩
  have eq := Scheme.Hom.appLE_comp_appLE l aff.fromSpec U ⊤ ⊤
    aff.fromSpec_preimage_self.ge (by exact le_rfl)
  have top : l.appLE ⊤ ⊤ (by exact le_rfl) = l.appTop := l.appLE_eq_app (U := ⊤)
  rw [SectionDivisor.fromSpec_top aff,top] at eq
  have aux (t : Y ⟶ X) (ht : l ≫ aff.fromSpec = t) (m : ⊤ ≤ t ⁻¹ᵁ U) :
      t.appLE U ⊤ m = (Scheme.ΓSpecIso Γ(X,U)).inv ≫ l.appTop := by
    subst t
    exact eq.symm
  exact aux _ sq h

theorem affine_equal (aff : IsAffineOpen U) {g : Y ⟶ X}
    (h : ⊤ ≤ f ⁻¹ᵁ U) (i : ⊤ ≤ g ⁻¹ᵁ U)
    (eq : f.appLE U ⊤ h = g.appLE U ⊤ i) : f = g := by
  obtain ⟨a,e,ha⟩ := affine_lift aff h
  obtain ⟨b,t,hb⟩ := affine_lift aff i
  rw [ha,hb] at eq
  have same : a = b := ext_of_isAffine ((cancel_epi _).mp eq)
  rw [← e,← t,same]

theorem scalar_app (p : X ⟶ Spec (CommRingCat.of k)) (h : ⊤ ≤ f ⁻¹ᵁ U)
    (a : k) : f.appLE U ⊤ h (scalars p U a) =
      (f ≫ p).appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv a) := by
  let i := (homOfLE (le_top : U ≤ ⊤)).op
  have eq : X.presheaf.map i ≫ f.appLE U ⊤ h = f.appTop :=
    (f.map_appLE h i).trans (f.appLE_eq_app (U := ⊤))
  rw [Scheme.Hom.comp_appTop,← eq]
  rfl

theorem value_app_zero {z : Spec (CommRingCat.of k) ⟶ X} (h : origin z ∈ U)
    {a : Γ(X,U)} (van : value z h a = 0) : z.app U a = 0 := by
  have e := over_open z h
  have eq : z ⁻¹ᵁ U = ⊤ := top_unique e
  have : IsIso (homOfLE e) := show IsIso (eqToHom eq.symm) from inferInstance
  apply (ConcreteCategory.bijective_of_isIso
    ((Spec (CommRingCat.of k)).presheaf.map (homOfLE e).op)).1
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).hom).1
  rw [map_zero,map_zero]
  exact van

end PointFrames
end
end ACSP.Inversion.ProjectivePair.Cech
