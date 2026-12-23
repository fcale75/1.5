import DualDegree
import EulerScale

/-! # Riemann–Roch descends along any odd finite étale cover

The source has a symmetric principal polarization. No formula for the
Euler characteristic or degree on the target is required.
-/
namespace ACSP.Polarization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open Arithmetic.HamiltonSplit TateQuotient CurveMap FiniteDegree
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000
variable {k : Type} [Field k] {X Y : Over (Spec (CommRingCat.of k))}
    [GrpObj X] [GrpObj Y] {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {P : PicardSystem X.left A} {Q : PicardSystem Y.left B}
    {S : PicardProducts X} {T : PicardProducts Y}
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
attribute [local instance] DualVariety.grp DualVariety.proper DualVariety.integral
  DualVariety.groupW PicardProducts.c PicardProducts.a
variable (D : DualVariety P S) (E : DualVariety Q T)
variable [CharP k 2] [IsAlgClosed k] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
variable [IsProper Y.hom] [AlgebraicGeometry.IsIntegral Y.left]

open Inversion.Index

open Snapper

open Euler

open OddCohomology

include D in
theorem rr_on_image (cx : ClassicalCohomology X) (f : X ⟶ Y) [IsFinite f.left] [Etale f.left]
    [Surjective f.left] (odd : Odd (degree f.left)) (hy : HasAmple Y)
    (a : A) (pr : (invariants k).principal (X := X) (P.rep a))
    (sym : P.pullClass P (inverseMap X) a = a)
    (b : B) : chi Q b ^ 2 = (degree (E.polar b).left : ℤ) := by
  have dim : numericalDimension X = numericalDimension Y := congrArg
    (fun a : WithBot ℕ∞ => (a.unbotD 0).toNat) (finite_dimension f.left)
  have := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  let x := (1 : pt ⟶ X) ≫ f
  let g := f ≫ rightTranslate x⁻¹
  have hg : IsMonHom g := hom_of_origin _ (by
    unfold g
    rw [← Category.assoc,translate_point]
    exact mul_inv_cancel x)
  have eq : f = g ≫ rightTranslate x := by
    unfold g
    rw [Category.assoc,← translate_mul,inv_mul_cancel,translate_one,Category.comp_id]
  have : IsIso (rightTranslate x⁻¹).left := by
    refine ⟨(rightTranslate x).left,?_,?_⟩
    · rw [← Over.comp_left,← translate_mul,inv_mul_cancel,translate_one,Over.id_left]
    · rw [← Over.comp_left,← translate_mul,mul_inv_cancel,translate_one,Over.id_left]
  have deg : degree g.left = degree f.left := by
    unfold g
    rw [Over.comp_left,FiniteDegree.tower,degree_iso (rightTranslate x⁻¹).left,Nat.mul_one]
  obtain ⟨fin,flat,onto,_⟩ := of_nonzero (f := g.left) (deg.symm ▸ (degree_pos f.left).ne')
  have : Etale g.left := by unfold g; rw [Over.comp_left]; infer_instance
  have dual := dual_degree D E a pr g (deg.symm ▸ odd)
  apply mul_left_cancel₀ (pow_ne_zero 2 (show (degree f.left : ℤ) ≠ 0 by
    exact_mod_cast (degree_pos f.left).ne'))
  rw [← scale_square D E cx f odd hy a pr sym b]
  unfold chi
  conv_lhs => rw [cx.rr P S D,eq,Over.comp_left]
  rw [Q.pull_comp Q P,D.polar_pull E,← Category.assoc,
    FiniteDegree.multiply (dim.trans E.dimension.symm) (E.dimension.trans (dim.symm.trans D.dimension.symm)),
    FiniteDegree.multiply dim E.dimension.symm,E.polar_translate,dual,Nat.cast_mul,Nat.cast_mul,
    deg]
  ring

end
end ACSP.Polarization
#print axioms ACSP.Polarization.rr_on_image

