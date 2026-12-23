import CubicMultiplication
import EulerSelfMap

/-! # The degree of multiplication from one nonzero Euler value

The section inequality bounds the degree of [2] above by four.
Degree one would make [2] an automorphism, incompatible with the
Euler value of its pullback. The square condition leaves only four.
-/
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion HamiltonCurve ProjectivePair.Cech LocalFrameMap FiniteDegree
noncomputable section
open scoped Classical
set_option maxHeartbeats 2600000
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X]
    [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
    (u : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X))

open Euler
variable {A : Type} [AddCommGroup A] {P : PicardSystem X.left A}
    {S : PicardProducts X} (D : DualVariety P S)

include D u in
theorem cubic_degrees (idx : SymmetricIndex X) (dim : numericalDimension X = 1)
    (a : A) (am : ample (P.rep a)) (nz : chi P a ≠ 0)
    (sq : ∃ d : ℕ, degree ((𝟙 X)^2).left = d^2) : dilation X := by
  have := PrimeProduct.commutes X 2
  have dg : threeDegree X := by
    unfold threeDegree
    rw [dim,pow_one,odd_cubic u 3 (by decide)]
  have hom := index_homogeneous D idx dg a am
  have pos := index_pos idx hom a am nz
  have two : degree ((𝟙 X)^2).left = 4 := by
    let f := (𝟙 X)^2
    have mf := power_hom (X := X) 2
    have fin := two_finite u
    have nd := (nonzero_iff rfl f).mpr fin
    obtain ⟨_,flat,sur,_⟩ := of_nonzero nd
    have h : chi P (P.pullClass P f.left a) = 4 * chi P a := by
      rw [show f = (𝟙 X)^2 from rfl,chi_multiple D hom ⟨_,am⟩,dim]
      norm_num
    have bound := flat_lower_euler idx hom f a am nz (by rw [h]; positivity)
    rw [h] at bound
    have le : degree f.left ≤ 4 := by exact_mod_cast le_of_mul_le_mul_right bound pos
    have notOne : degree f.left ≠ 1 := by
      intro d
      have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
      have : IsIso f.left := f.left.isIso_iff_finrank_eq.mpr (by
        ext y
        exact (degree_eq f.left y).symm.trans d)
      have : IsIso ((Over.forget _).map f) := inferInstanceAs (IsIso f.left)
      have : IsIso f := isIso_of_reflects_iso f (Over.forget _)
      have e : chi P (P.pullClass P f.left a) = chi P a := chi_automorphism P (asIso f) a
      omega
    obtain ⟨d,hd⟩ := sq
    change degree f.left = d^2 at hd
    change degree f.left = 4
    have big : 2 ≤ d := by
      by_contra! bad
      interval_cases d <;> norm_num at hd <;> contradiction
    exact le_antisymm le (by rw [hd]; exact Nat.pow_le_pow_left big 2)
  intro n hn
  rw [dim,pow_one]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.even_or_odd n with even | odd
    · obtain ⟨m,rfl⟩ := even
      have := power_hom (X := X) m
      have := power_hom (X := X) 2
      have eq : (𝟙 X)^(m+m) = ((𝟙 X)^m) ≫ ((𝟙 X)^2) := by
        rw [comp_pow,Category.comp_id,pow_add,pow_two]
      rw [eq,FiniteDegree.multiply rfl rfl,ih m (by omega) (by omega),two]
      ring
    · exact odd_cubic u n odd

end
end ACSP.Polarization.Snapper
#print axioms ACSP.Polarization.Snapper.cubic_degrees
