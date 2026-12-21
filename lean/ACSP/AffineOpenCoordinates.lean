import ACSP.CubicAffineCoordinates

/-! # Coordinates along an open immersion of an affine scheme -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ACSP.Arithmetic.HamiltonSplit LocalFrameMap RationalValue
noncomputable section
namespace OpenCoordinates
variable {k R : Type} [Field k] [CommRing R] {X : Scheme.{0}}
    {p : X ⟶ Spec (CommRingCat.of k)}
    (j : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion j]
local notation "S" => CommRingCat.of R
local notation "K" => CommRingCat.of k

def coord : S ≅ Γ(X,(j ''ᵁ ⊤)) := (Scheme.ΓSpecIso S).symm ≪≫ (j.appIso ⊤).symm

theorem affine : IsAffineOpen ((j ''ᵁ ⊤)) := by
  rw [Scheme.Hom.image_top_eq_opensRange]
  exact isAffineOpen_opensRange j

theorem scalar (u : k →+* R) (over : j ≫ p = Spec.map (CommRingCat.ofHom u)) (b : k) :
    (coord j).hom (u b) = scalars p ((j ''ᵁ ⊤)) b := by
  let t := (Scheme.ΓSpecIso K).inv ≫ p.appTop ≫ X.presheaf.map (homOfLE (show (j ''ᵁ ⊤) ≤ ⊤ from le_top)).op
  have eq : CommRingCat.ofHom u ≫ (coord j).hom = t := by
    apply (cancel_mono (j.appIso ⊤).hom).mp
    rw [coord,Iso.trans_hom,Iso.symm_hom,Iso.symm_hom,Category.assoc,Category.assoc,
      Iso.inv_hom_id,Category.comp_id,Scheme.ΓSpecIso_inv_naturality]
    unfold t
    rw [j.appIso_hom',Category.assoc,Category.assoc,Scheme.Hom.map_appLE]
    have h : j.appLE ⊤ ⊤ (show ⊤ ≤ j ⁻¹ᵁ ⊤ from fun _ _ => trivial) = j.appTop :=
      Scheme.Hom.appLE_eq_app j (U := ⊤)
    rw [h,← Scheme.Hom.comp_appTop,over]
  exact congrArg (fun m : K ⟶ Γ(X,(j ''ᵁ ⊤)) => m.hom b) eq

theorem on (a : R →+* k) (x : Spec (K) ⟶ X)
    (e : Spec.map (CommRingCat.ofHom a) ≫ j = x) : origin x ∈ ((j ''ᵁ ⊤)) := by
  rw [← e,Scheme.Hom.image_top_eq_opensRange]
  exact ⟨_,rfl⟩

theorem point (a : R →+* k) (x : Spec (K) ⟶ X)
    (e : Spec.map (CommRingCat.ofHom a) ≫ j = x) (hx : origin x ∈ ((j ''ᵁ ⊤))) (g : R) :
    value x hx ((coord j).hom g) = a g := by
  subst x
  let y := Spec.map (CommRingCat.ofHom a)
  have h : (j.appIso ⊤).hom ≫ y.appTop = (y ≫ j).appLE ((j ''ᵁ ⊤)) ⊤ (over_open _ hx) := by
    rw [j.appIso_hom']
    change _ ≫ y.appLE ⊤ ⊤ (show ⊤ ≤ y ⁻¹ᵁ ⊤ from fun _ _ => trivial) = _
    rw [Scheme.Hom.appLE_comp_appLE]
  have eq : (coord j).hom ≫ (y ≫ j).appLE ((j ''ᵁ ⊤)) ⊤ (over_open _ hx) ≫
      (Scheme.ΓSpecIso K).hom = CommRingCat.ofHom a := by
    rw [← h,coord,Iso.trans_hom,Iso.symm_hom,Iso.symm_hom,Category.assoc,Category.assoc,
      Iso.inv_hom_id_assoc]
    unfold y
    rw [Scheme.ΓSpecIso_naturality,Iso.inv_hom_id_assoc]
  exact congrArg (fun m : S ⟶ K => m.hom g) eq

end OpenCoordinates
end
end ACSP.Inversion.ProjectivePair.Cech
