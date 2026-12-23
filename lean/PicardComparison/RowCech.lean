import SingleRow
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Cech.SheafTermCohomology

/-! # Vanishing detected by a single row of the Čech resolution -/
namespace ACSP.Polarization.SingleRow
open CategoryTheory CategoryTheory.Limits TopologicalSpace
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
open AcyclicSheafResolution.IntrinsicCech ResolutionFirstCohomology.IntrinsicCech
open Cech.SheafTermCohomology.IntrinsicCech Cech.FirstCohomology.IntrinsicCech
open IntrinsicCech.SheafTerms IntrinsicCech.SheafComplex
open Cech.SheafAugmentation.IntrinsicCech Cech.SheafDifferential.IntrinsicCech
noncomputable section
universe u
set_option maxHeartbeats 2200000
variable {X : TopCat.{u}} (F : X.Sheaf AddCommGrpCat.{u})
    {ι : Type u} [Finite ι] (U : ι → Opens X) (hU : iSup U = ⊤)
    (q : ℕ) (hv : ∀ p r, r ≠ q → ∀ i,
      Subsingleton (CategoryTheory.Sheaf.H (cechTermFactor F U p i) r))

include hU hv in
theorem cech_above (p : ℕ)
    (zero : IsZero (((cechComplexFunctor U).obj (cechFactorCohomologyPresheaf F q)).homology (p+1))) :
    Subsingleton (CategoryTheory.Sheaf.H F (q+p+1)) := by
  let K := cechComplex F U
  let e : F ⟶ K.X 0 := cechAugmentation F U
  have mono : Mono e := Cech.SheafResolution.IntrinsicCech.cechAugmentation_mono F U hU
  have eq (j : ℕ) : K.d j (j+1) = cechDifferential F U j := cechComplex_d F U j
  have w : e ≫ K.d 0 1 = 0 := by rw [eq 0]; exact cechAugmentation_comp F U
  have aug : (ShortComplex.mk e (K.d 0 1) w).Exact := by
    simp only [eq]
    exact Cech.ZeroCycleStalks.IntrinsicCech.cechAugmentedShortComplex_exact F U hU
  have ex (j : ℕ) : (resolutionDifferentialShortComplex K j).Exact := by
    unfold resolutionDifferentialShortComplex
    simp only [eq j,eq (j+1)]
    exact Cech.PositiveCycleStalks.IntrinsicCech.cechShortComplex_exact F U hU j
  have row (j r : ℕ) (ne : r ≠ q) : Subsingleton (CategoryTheory.Sheaf.H (K.X j) r) :=
    sheafCohomology_finiteProduct_vanish (cechTermFactor F U j) r (hv j r ne)
  apply @above X K ex q row F e mono w aug p
  let C := ((nativeSheafCohomologyFunctor X q).mapHomologicalComplex (.up ℕ)).obj K
  have vanish : IsZero (C.homology (p+1)) :=
    (HomologicalComplex.homologyMapIso (cechSheafCohomologyComplexIso F U q) (p+1)).isZero_iff.mpr zero
  have exactAt := (C.exactAt_iff_isZero_homology (p+1)).mpr vanish
  have exact' := (C.exactAt_iff' p (p+1) (p+2) (by simp) (by simp)).mp exactAt
  exact (ShortComplex.ab_exact_iff _).mp exact'

private theorem first_zero {A B C : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
    (a : A ⟶ B) (b : B ⟶ C) (m : Mono a) (w : a ≫ b = 0)
    (i : Function.Injective (CategoryTheory.Sheaf.H.map b 0)) :
    Subsingleton (CategoryTheory.Sheaf.H A 0) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  apply sheafCohomology_map_zero_injective a
  apply i
  rw [map_zero,map_zero,← CategoryTheory.Sheaf.H.map_comp_apply,w]
  simp only [CategoryTheory.Sheaf.H.map_apply,Abelian.Ext.mk₀_zero,Abelian.Ext.comp_zero]

include hU in
theorem cech_first (low : ∀ p r, r < q → ∀ i,
    Subsingleton (CategoryTheory.Sheaf.H (cechTermFactor F U p i) r))
    (inj : Function.Injective (CategoryTheory.Sheaf.H.map (cechDifferential F U 0) q)) :
    Subsingleton (CategoryTheory.Sheaf.H F q) := by
  cases q with
  | succ n => exact cech_firstCohomology_vanish_of_factors F U hU n low inj
  | zero =>
    have mono := Cech.SheafResolution.IntrinsicCech.cechAugmentation_mono F U hU
    exact first_zero (cechAugmentation F U) (cechDifferential F U 0) mono
      (cechAugmentation_comp F U) inj

include hU hv in
theorem cech_below (n : ℕ) (lt : n < q) : Subsingleton (CategoryTheory.Sheaf.H F n) := by
  apply cech_first F U hU n (fun j r hr => hv j r (hr.trans lt).ne)
  have z := sheafCohomology_finiteProduct_vanish (cechTermFactor F U 0) n (hv 0 n lt.ne)
  exact fun x y _ => z.elim x y

end
end ACSP.Polarization.SingleRow
#print axioms ACSP.Polarization.SingleRow.cech_above
