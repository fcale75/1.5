import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ResolutionFirstCohomology

/-! # Cohomology of a resolution with one nonzero row

Write Zᵖ for the kernel in degree p. Below row q all cycles have
vanishing cohomology. Thus H^q(Zᵖ) embeds in H^q(Kᵖ). Exactness of the
row at p+1 makes H^q(Kᵖ) → H^q(Zᵖ⁺¹) surjective. The connecting maps
then give vanishing of the resolved sheaf in degree p+q+1.
-/
namespace ACSP.Polarization.SingleRow
open CategoryTheory CategoryTheory.Limits TopologicalSpace
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
open AcyclicSheafResolution.IntrinsicCech ResolutionFirstCohomology.IntrinsicCech
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Sheaf.CohomologyExact.SheafCohomologyExact.Cohomology
noncomputable section
universe u
variable {X : TopCat.{u}}
set_option maxHeartbeats 1600000
local notation "H" => CategoryTheory.Sheaf.H
variable (K : CochainComplex (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) ℕ)
    (ex : ∀ n, (resolutionDifferentialShortComplex K n).Exact)
    (q : ℕ) (row : ∀ p r, r ≠ q → Subsingleton (H (K.X p) r))

include ex row in
theorem cycles_injective (p : ℕ) :
    Function.Injective (CategoryTheory.Sheaf.H.map (resolutionDifferentialShortComplex K p).iCycles q) := by
  cases q with
  | zero => exact sheafCohomology_map_zero_injective _
  | succ q =>
    apply sheafCohomology_map_succ_injective_of_shortExact
      (successiveResolutionCycleSequence_shortExact K ex p) q
    exact resolutionCycles_cohomology_vanish_below K ex (q+1)
      (fun j r lt => row j r lt.ne) (p+1) q (by omega)

def exactRow (p : ℕ) : Prop :=
  ∀ x : H (K.X (p+1)) q, CategoryTheory.Sheaf.H.map (K.d (p+1) (p+2)) q x = 0 →
    ∃ y, CategoryTheory.Sheaf.H.map (K.d p (p+1)) q y = x

include ex row in
theorem onto_cycles (p : ℕ) (h : exactRow K q p) :
    Function.Surjective (CategoryTheory.Sheaf.H.map (resolutionDifferentialShortComplex K p).toCycles q) := by
  let T := resolutionDifferentialShortComplex K p
  intro x
  have z : CategoryTheory.Sheaf.H.map T.g q (CategoryTheory.Sheaf.H.map T.iCycles q x) = 0 := by
    rw [← CategoryTheory.Sheaf.H.map_comp_apply,T.iCycles_g]
    simp only [CategoryTheory.Sheaf.H.map_apply,Abelian.Ext.mk₀_zero,Abelian.Ext.comp_zero]
  obtain ⟨y,hy⟩ := h _ z
  refine ⟨y,cycles_injective K ex q row p ?_⟩
  rw [← CategoryTheory.Sheaf.H.map_comp_apply,ShortComplex.toCycles_i]
  exact hy

include ex row in
theorem shifted (n p : ℕ) (h : exactRow K q (n+p+1)) :
    Subsingleton (H (resolutionDifferentialShortComplex K n).cycles (q+p+1)) := by
  induction p generalizing n with
  | zero =>
    apply subsingleton_H_X₁_succ_of_shortExact_of_surjective
      (successiveResolutionCycleSequence_shortExact K ex n) q
    · exact onto_cycles K ex q row (n+1) h
    · exact row (n+1) _ (by omega)
  | succ p ih =>
    apply subsingleton_H_X₁_succ_of_shortExact
      (successiveResolutionCycleSequence_shortExact K ex n) (q+p+1)
    · exact ih (n+1) (by rwa [show n+1+p+1 = n+(p+1)+1 by omega])
    · exact row (n+1) _ (by omega)

include ex row in
theorem above {F : (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})} (e : F ⟶ K.X 0) [Mono e] (w : e ≫ K.d 0 1 = 0)
    (aug : (ShortComplex.mk e (K.d 0 1) w).Exact)
    (p : ℕ) (h : exactRow K q p) : Subsingleton (H F (q+p+1)) := by
  have se := initialResolutionCycleSequence_shortExact K e w aug ex
  cases p with
  | zero =>
    exact subsingleton_H_X₁_succ_of_shortExact_of_surjective se q
      (onto_cycles K ex q row 0 h) (row 0 _ (by omega))
  | succ p =>
    exact subsingleton_H_X₁_succ_of_shortExact se (q+p+1)
      (shifted K ex q row 0 p (by rwa [Nat.zero_add])) (row 0 _ (by omega))

end
end ACSP.Polarization.SingleRow
#print axioms ACSP.Polarization.SingleRow.above
