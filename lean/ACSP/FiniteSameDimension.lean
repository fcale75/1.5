import ACSP.GroupPowerDimension
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-! # A finite morphism of integral schemes of equal finite dimension is onto -/
namespace ACSP.FiniteDegree
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
open scoped Classical
set_option maxHeartbeats 2300000
variable {X Y Z T : Scheme.{0}}

open Order Inversion.ProjectivePair.Cech

theorem finite_onto [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (f : X ⟶ Y) [IsFinite f] {n : ℕ}
    (hx : krullDim X = n) (hy : krullDim Y = n) : Surjective f := by
  have ex : height (⊤ : X) = n := by
    apply WithBot.coe_injective
    rw [height_top_eq_krullDim,hx]
    rfl
  have ey : height (⊤ : Y) = n := by
    apply WithBot.coe_injective
    rw [height_top_eq_krullDim,hy]
    rfl
  have e : f ⊤ = ⊤ := by
    by_contra h
    rw [finite_height f] at ex
    have hlt : f ⊤ < (⊤ : Y) := lt_of_le_not_ge le_top (fun le =>
      h ((Scheme.le_iff_specializes.mp le_top).antisymm (Scheme.le_iff_specializes.mp le)).eq.symm)
    have lt := height_strictMono hlt (ex ▸ ENat.natCast_lt_top _)
    rw [ex,ey] at lt
    exact lt.false
  constructor
  intro y
  obtain ⟨a,_,ha⟩ := f.isClosedMap.specializingMap
    (Scheme.le_iff_specializes.mp (show y ≤ f ⊤ by rw [e]; exact le_top))
  exact ⟨a,ha⟩

theorem finite_right (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsFinite (f ≫ g)] [Surjective f] [IsProper g] : IsFinite g := by
  refine (IsFinite.iff_isProper_and_locallyQuasiFinite g).mpr
    ⟨inferInstance,LocallyQuasiFinite.of_finite_preimage_singleton _ (fun z => ?_)⟩
  apply (((f ≫ g).finite_preimage_singleton z).image f).subset
  intro y h
  obtain ⟨x,rfl⟩ := f.surjective y
  exact ⟨x,h,rfl⟩

end
end ACSP.FiniteDegree
