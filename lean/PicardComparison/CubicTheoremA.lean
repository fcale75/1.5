import ACSP.TheoremAAmple
import CubicLaws
import WeierstrassBridge
import TheoremALifts

/-! # Theorem A assuming the index theorem only for pairs with no common splitting on powers of the cubic -/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain
open Kernel HamiltonSplit Inversion.ProjectivePair.Cech IntegralRows Principal
open scoped Quaternion Matrix Classical
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
attribute [local instance] OddProduct.symplectic_topology Kernel.conjugation Kernel.conjugation_continuous
set_option maxHeartbeats 5800000

namespace TheoremA
variable {F D W : Type} [Field F] [NumberField F] [IsTotallyReal F]
    [DivisionRing D] [StarRing D] [Algebra F D] [AddCommGroup W] [Module Dᵐᵒᵖ W]
    {σ : F →+* ℝ} (H : RightForm D W)

open IsLocalRing
local notation "O" => Hecke.integers (PadicAlgCl 2)
local notation "k₂" => ResidueField (O)
attribute [local instance] residualTwo residualClosed residualAlgebra

open WeierstrassBridge
theorem all_levels_from_unsplit_index (sig : H.signature σ) (size : 3 ≤ finrank Dᵐᵒᵖ W)
    (fix : ScalarFixed F D) (ham : Hamilton F D)
    (laws : Polarization.UnsplitIndexOnPowers (projectiveCurve (Inversion.HamiltonCurve.E k₂)))
    (R : Type) [CommRing R] [HopfAlgebra ℤ R] [Algebra.FiniteType ℤ R]
    (matrix : AffineGroup.faithfulModel R (definingAction H.left)) :
    classicalIntegralModel H R σ ∧ realizedIntegralModel H R σ ∧
      Infinite (Ab (AffineGroup.congruenceKernel R)) ∧
      Infinite (AffineGroup.congruenceKernel R) := by
  let := residue_algebraic
  have univ := poincare_proved k₂
  obtain ⟨g,pr,geom,u,j,op,dim,hbase,pts⟩ :=
    on_projectiveCurve (Polarization.invariants k₂) (Inversion.HamiltonCurve.E k₂)
  have cubic : polarizedCubic k₂ :=
    ample_cubic_of_curve _ u j dim hbase pts laws univ
  have geometry : PolarizedData k₂ :=
    ⟨cubic, (FreeAction.proved_separable_quotients k₂).affine,
      LineHom.picardGroupFunctor.varieties univ, PicardDual.hasDual_proved⟩
  obtain ⟨occ,_⟩ := from_polarized_data H sig size fix ham geometry
  obtain ⟨h,inf⟩ := occurrence.at_faithful H R matrix occ
  have model := h.classical H R
  exact ⟨model,classicalIntegralModel.realized H R model,inf⟩

theorem all_levels_from_higher_index (sig : H.signature σ) (size : 3 ≤ finrank Dᵐᵒᵖ W)
    (fix : ScalarFixed F D) (ham : Hamilton F D)
    (laws : Polarization.HigherIndexOnPowers (projectiveCurve (Inversion.HamiltonCurve.E k₂)))
    (R : Type) [CommRing R] [HopfAlgebra ℤ R] [Algebra.FiniteType ℤ R]
    (matrix : AffineGroup.faithfulModel R (definingAction H.left)) :
    classicalIntegralModel H R σ ∧ realizedIntegralModel H R σ ∧
      Infinite (Ab (AffineGroup.congruenceKernel R)) ∧
      Infinite (AffineGroup.congruenceKernel R) := by
  apply all_levels_from_unsplit_index H sig size fix ham _ R matrix
  intro Y _ _ _ pow amp big B _ Q h ah sh gh a sa na _
  exact (laws Y pow amp big).index Q h ah sh gh a sa na

theorem all_levels_from_nonample_index (sig : H.signature σ) (size : 3 ≤ finrank Dᵐᵒᵖ W)
    (fix : ScalarFixed F D) (ham : Hamilton F D)
    (laws : Polarization.NonampleIndexOnPowers (projectiveCurve (Inversion.HamiltonCurve.E k₂)))
    (R : Type) [CommRing R] [HopfAlgebra ℤ R] [Algebra.FiniteType ℤ R]
    (matrix : AffineGroup.faithfulModel R (definingAction H.left)) :
    classicalIntegralModel H R σ ∧ realizedIntegralModel H R σ ∧
      Infinite (Ab (AffineGroup.congruenceKernel R)) ∧
      Infinite (AffineGroup.congruenceKernel R) := by
  apply all_levels_from_higher_index H sig size fix ham _ R matrix
  intro Y _ _ _ pow amp _
  refine ⟨?_⟩
  intro A _ P h ah sh gh a sa na p hp nz i _ _
  exact (laws Y pow amp).index P h ah sh gh a sa na p hp nz i

theorem all_levels_from_symmetric_index (sig : H.signature σ) (size : 3 ≤ finrank Dᵐᵒᵖ W)
    (fix : ScalarFixed F D) (ham : Hamilton F D)
    (laws : Polarization.PairIndexOnPowers (projectiveCurve (Inversion.HamiltonCurve.E k₂)))
    (R : Type) [CommRing R] [HopfAlgebra ℤ R] [Algebra.FiniteType ℤ R]
    (matrix : AffineGroup.faithfulModel R (definingAction H.left)) :
    classicalIntegralModel H R σ ∧ realizedIntegralModel H R σ ∧
      Infinite (Ab (AffineGroup.congruenceKernel R)) ∧
      Infinite (AffineGroup.congruenceKernel R) := by
  apply all_levels_from_nonample_index H sig size fix ham _ R matrix
  intro Y _ _ _ pow amp
  refine ⟨?_⟩
  intro A _ P h ah sh gh a sa _
  exact (laws Y pow amp).index P h ah sh gh a sa

theorem all_levels_from_index (sig : H.signature σ) (size : 3 ≤ finrank Dᵐᵒᵖ W)
    (fix : ScalarFixed F D) (ham : Hamilton F D)
    (laws : Polarization.IndexOnPowers (projectiveCurve (Inversion.HamiltonCurve.E k₂)))
    (R : Type) [CommRing R] [HopfAlgebra ℤ R] [Algebra.FiniteType ℤ R]
    (matrix : AffineGroup.faithfulModel R (definingAction H.left)) :
    classicalIntegralModel H R σ ∧ realizedIntegralModel H R σ ∧
      Infinite (Ab (AffineGroup.congruenceKernel R)) ∧
      Infinite (AffineGroup.congruenceKernel R) := by
  apply all_levels_from_symmetric_index H sig size fix ham _ R matrix
  intro Y _ _ _ pow amp
  refine ⟨?_⟩
  intro A _ P h ah sh gh a _
  exact (laws Y pow amp).index P h ah sh gh a

end TheoremA
end
end ACSP.Arithmetic

#print axioms ACSP.Arithmetic.TheoremA.all_levels_from_unsplit_index
#print axioms ACSP.Arithmetic.TheoremA.all_levels_from_higher_index
#print axioms ACSP.Arithmetic.TheoremA.all_levels_from_nonample_index
#print axioms ACSP.Arithmetic.TheoremA.all_levels_from_symmetric_index
#print axioms ACSP.Arithmetic.TheoremA.all_levels_from_index
