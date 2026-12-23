import DualBound

/-! # Degree of the dual of an odd isogeny from a principally polarized variety

Both complementary factors satisfy the character bound. Their product
has the same degree on X and Xᵛ by the given principal polarization.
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

theorem dual_degree (a : A) (pr : (invariants k).principal (X := X) (P.rep a))
    (f : X ⟶ Y) [IsMonHom f] [IsFinite f.left] [Etale f.left] [Surjective f.left]
    (odd : Odd (degree f.left)) :
    degree (D.dual E f).left = degree f.left := by
  let j : OddIndex := ⟨degree f.left,odd⟩
  have dim : numericalDimension X = numericalDimension Y := congrArg
    (fun a : WithBot ℕ∞ => (a.unbotD 0).toNat) (finite_dimension f.left)
  have dm := E.dimension.trans (dim.symm.trans D.dimension.symm)
  obtain ⟨g,hg,fg,gf⟩ := odd_complement f j rfl
  obtain ⟨fin,et,sur⟩ := odd_factor_cover g f j gf fg
  have := PrimeProduct.commutes X 2
  have := PrimeProduct.commutes D.B 2
  have := D.principal_iso a pr
  have : IsIso (D.polar a).left := (Over.forget _).map_isIso (D.polar a)
  have := power_hom (X := X) j.n
  have := power_hom (X := D.B) j.n
  have sq : ((𝟙 X)^j.n) ≫ D.polar a = D.polar a ≫ (𝟙 D.B)^j.n := by
    rw [pow_comp,comp_pow,Category.id_comp,Category.comp_id]
  have eq := congrArg (fun h : X ⟶ D.B => degree h.left) sq
  change degree (((𝟙 X)^j.n) ≫ D.polar a).left = degree (D.polar a ≫ (𝟙 D.B)^j.n).left at eq
  rw [FiniteDegree.multiply rfl D.dimension.symm,FiniteDegree.multiply D.dimension.symm rfl,
    degree_iso (D.polar a).left,Nat.mul_one,Nat.one_mul,← fg,← dual_factor D E f g j.n fg,
    FiniteDegree.multiply dim dim.symm,FiniteDegree.multiply dm.symm dm,Nat.mul_comm
      (degree (E.dual D g).left)] at eq
  refine le_antisymm (dual_le D E f g j fg gf) ?_
  apply le_of_mul_le_mul_right _ (degree_pos g.left)
  rw [eq]
  exact Nat.mul_le_mul_left _ (dual_le E D g f j gf fg)

end
end ACSP.Polarization
#print axioms ACSP.Polarization.dual_degree

