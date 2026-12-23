import EulerLower

/-! # Scaling for complementary factors of multiplication

Apply the lower bound to each factor. Multiplication by their composite
has the predicted effect by homogeneity, forcing equality for both.
-/
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem Euler
open Filter Polynomial FiniteDegree OddCohomology
noncomputable section
set_option maxHeartbeats 2800000
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X]
    [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
    {A : Type} [AddCommGroup A] {P : PicardSystem X.left A} {S : PicardProducts X}
    (D : DualVariety P S) (idx : SymmetricIndex X)
attribute [local instance] PicardProducts.c PicardProducts.a DualVariety.grp
  DualVariety.proper DualVariety.integral DualVariety.groupW


include D in
theorem chi_multiple (hom : homogeneous P) (amp : HasAmple X)
    (a : A) (m : ℕ) :
    chi P (P.pullClass P ((𝟙 X)^m).left a) = ((m:ℤ)^numericalDimension X)^2 * chi P a := by
  have := PrimeProduct.commutes X 2
  obtain ⟨b,h,sym,_⟩ := symmetric_choice D a
  have := power_hom (X := X) m
  have fixed := chi_fixed D amp (P.pullClass P ((𝟙 X)^m).left a)
    (P.pullClass P ((𝟙 X)^m).left b) (fun t => by rw [pull_translate,h])
  rw [← fixed,add_comm,← map_add,DualVariety.pull_symmetric_multiple (S := S) _ sym,
    hom,add_comm a b,chi_fixed D amp a b h,Nat.cast_pow,← pow_mul,Nat.mul_comm,pow_mul,_root_.mul_comm]

include D idx in
theorem complementary_ample (hom : homogeneous P) (deg : dilation X)
    (f g : X ⟶ X) [IsMonHom f] [IsMonHom g]
    (m : ℕ) (pos : 0 < m) (gf : g ≫ f = (𝟙 X)^m)
    (a : A) (am : ample (P.rep a)) (nz : chi P a ≠ 0)
    (nz' : chi P (P.pullClass P f.left a) ≠ 0) :
    chi P (P.pullClass P f.left a) = (degree f.left : ℤ) * chi P a := by
  have total : degree g.left * degree f.left = (m ^ numericalDimension X)^2 := by
    rw [← FiniteDegree.multiply rfl rfl,gf,deg m pos]
  have nn : degree g.left * degree f.left ≠ 0 := by rw [total]; positivity
  obtain ⟨fg,bg,sg,_⟩ := of_nonzero (f := g.left) (left_ne_zero_of_mul nn)
  obtain ⟨ff,bf,sf,_⟩ := of_nonzero (f := f.left) (right_ne_zero_of_mul nn)
  refine le_antisymm ?_ (flat_lower_euler idx hom f a am nz nz')
  have exact_mul : chi P (P.pullClass P g.left (P.pullClass P f.left a)) =
      (degree g.left : ℤ) * ((degree f.left : ℤ) * chi P a) := by
    rw [← P.pull_comp P P,← Over.comp_left,gf,chi_multiple D hom ⟨_,am⟩,
      ← _root_.mul_assoc,← Nat.cast_mul,total,Nat.cast_pow,Nat.cast_pow]
  have nz'' : chi P (P.pullClass P g.left (P.pullClass P f.left a)) ≠ 0 := by
    rw [exact_mul,← _root_.mul_assoc,← Nat.cast_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr nn) nz
  apply le_of_mul_le_mul_left _ (show 0 < (degree g.left : ℤ) by exact_mod_cast degree_pos g.left)
  rw [← exact_mul]
  exact flat_lower_euler idx hom g _ (ample_finite_pull P P f.left _ am) nz' nz''

end
end ACSP.Polarization.Snapper
