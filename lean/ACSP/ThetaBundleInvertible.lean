import ACSP.ThetaBundlePoints
import ACSP.FirstSpaceProduct

/-! # The group law on bundle maps implies invertibility of every lift -/
namespace ACSP.Inversion.ThetaScheme
open AlgebraicGeometry CategoryTheory MonObj Module TensorProduct
open ProjectivePair.Cech ProjectivePair.Cech.FirstSpace
open ACSP.TwoLines.FiniteKernel KernelCoordinates
open Algebra.TensorProduct (includeLeft includeRight)
noncomputable section
variable {k : Type} [Field k] [CharP k 2]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    {φ : X ⟶ Y} [IsMonHom φ] {H : ThetaScheme φ}
    {C : FirstSpace k} {V : Type} [AddCommGroup V] [Module k V] {j : V ≃ₗ[k] C.H1}
    {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    {U : BaseChange j A} {W : BaseChange j B}
    {J : Type} [Fintype J] [DecidableEq J]
set_option maxHeartbeats 1000000


open Scheme.Modules
namespace BundlePoints
variable (P : H.BundlePoints U)

omit [IsMonHom φ] in
theorem identity_map :
    (P.lift 1).m = FirstSpace.Map.vertical (C := U.space) (𝟙 U.space.L) := by
  have e := P.central 1
  have h : U.P.multiply 1 = 𝟙 U.space.L := by
    ext V x
    rw [Coefficients.app,map_one,one_smul]
    rfl
  simpa only [map_one,Units.val_one,h] using e

omit [IsMonHom φ] in
theorem invertible (x : base k A ⟶ H.T) : IsIso (P.lift x).m.lift := by
  let a := (P.lift x).m
  let b := (P.lift x⁻¹).m
  let id := FirstSpace.Map.vertical (C := U.space) (𝟙 U.space.L)
  have h : FirstSpace.Map.composite a b id := by
    simpa only [inv_mul_cancel,P.identity_map] using P.mul x⁻¹ x
  have g : FirstSpace.Map.composite b a id := by
    simpa only [mul_inv_cancel,P.identity_map] using P.mul x x⁻¹
  obtain ⟨e,he⟩ := h
  obtain ⟨d,hd⟩ := g
  have : IsIso a.f := ⟨b.f,d,e⟩
  have : (pushforward a.f).IsEquivalence := translation_equivalence a.f
  have ident : IsIso id.lift := by
    change IsIso (𝟙 _ ≫ (pushforwardId U.space.X).inv.app U.space.L)
    infer_instance
  have mono : Mono b.lift := by
    have : IsIso (b.above a d) := hd.symm ▸ ident
    unfold FirstSpace.Map.above at this
    exact mono_of_mono b.lift ((pushforward b.f).map a.lift ≫ (combineImages b.f d).hom.app _)
  let t := (pushforward a.f).map b.lift ≫ (combineImages a.f e).hom.app U.space.L
  have : Mono t := by unfold t; infer_instance
  have ht : a.lift ≫ t = id.lift := he
  refine ⟨t ≫ inv id.lift,?_,?_⟩
  · change a.lift ≫ t ≫ inv id.lift = _
    rw [← Category.assoc,ht,IsIso.hom_inv_id]
  · change (t ≫ inv id.lift) ≫ a.lift = _
    apply (cancel_mono t).mp
    rw [Category.assoc,ht,Category.assoc,IsIso.inv_hom_id,Category.comp_id,Category.id_comp]

end BundlePoints
end
end ACSP.Inversion.ThetaScheme
