import ACSP.TheoremAAmple
import PowerIndex
import WeierstrassBridge
import TheoremALifts

/-! # Theorem A assuming the two laws only on powers of y²+y=x³ -/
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
theorem all_levels_with_product_laws (sig : H.signature σ) (size : 3 ≤ finrank Dᵐᵒᵖ W)
    (fix : ScalarFixed F D) (ham : Hamilton F D)
    (laws : Polarization.ProductLaws (projectiveCurve (Inversion.HamiltonCurve.E k₂)))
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
    ample_cubic_of_powers _ u j dim hbase pts (laws.toInputs u) univ
  have geometry : PolarizedData k₂ :=
    ⟨cubic, (FreeAction.proved_separable_quotients k₂).affine,
      LineHom.picardGroupFunctor.varieties univ, PicardDual.hasDual_proved⟩
  obtain ⟨occ,_⟩ := from_polarized_data H sig size fix ham geometry
  obtain ⟨h,inf⟩ := occurrence.at_faithful H R matrix occ
  have model := h.classical H R
  exact ⟨model,classicalIntegralModel.realized H R model,inf⟩

theorem all_levels_with_one_value (sig : H.signature σ) (size : 3 ≤ finrank Dᵐᵒᵖ W)
    (fix : ScalarFixed F D) (ham : Hamilton F D)
    (laws : Polarization.NormalizedPowers (projectiveCurve (Inversion.HamiltonCurve.E k₂)))
    (R : Type) [CommRing R] [HopfAlgebra ℤ R] [Algebra.FiniteType ℤ R]
    (matrix : AffineGroup.faithfulModel R (definingAction H.left)) :
    classicalIntegralModel H R σ ∧ realizedIntegralModel H R σ ∧
      Infinite (Ab (AffineGroup.congruenceKernel R)) ∧
      Infinite (AffineGroup.congruenceKernel R) :=
  all_levels_with_product_laws H sig size fix ham ⟨laws.power⟩ R matrix

theorem all_levels_with_index_on_powers (sig : H.signature σ) (size : 3 ≤ finrank Dᵐᵒᵖ W)
    (fix : ScalarFixed F D) (ham : Hamilton F D)
    (laws : Polarization.PowerLaws (projectiveCurve (Inversion.HamiltonCurve.E k₂)))
    (R : Type) [CommRing R] [HopfAlgebra ℤ R] [Algebra.FiniteType ℤ R]
    (matrix : AffineGroup.faithfulModel R (definingAction H.left)) :
    classicalIntegralModel H R σ ∧ realizedIntegralModel H R σ ∧
      Infinite (Ab (AffineGroup.congruenceKernel R)) ∧
      Infinite (AffineGroup.congruenceKernel R) :=
  all_levels_with_one_value H sig size fix ham laws.normalized R matrix

theorem all_levels_on_powers (sig : H.signature σ) (size : 3 ≤ finrank Dᵐᵒᵖ W)
    (fix : ScalarFixed F D) (ham : Hamilton F D)
    (laws : Polarization.lawsOnPowers (projectiveCurve (Inversion.HamiltonCurve.E k₂)))
    (R : Type) [CommRing R] [HopfAlgebra ℤ R] [Algebra.FiniteType ℤ R]
    (matrix : AffineGroup.faithfulModel R (definingAction H.left)) :
    classicalIntegralModel H R σ ∧ realizedIntegralModel H R σ ∧
      Infinite (Ab (AffineGroup.congruenceKernel R)) ∧
      Infinite (AffineGroup.congruenceKernel R) :=
  all_levels_with_index_on_powers H sig size fix ham laws.powerLaws R matrix

end TheoremA
end
end ACSP.Arithmetic

#print axioms ACSP.Arithmetic.TheoremA.all_levels_on_powers
#print axioms ACSP.Arithmetic.TheoremA.all_levels_with_index_on_powers
#print axioms ACSP.Arithmetic.TheoremA.all_levels_with_one_value
#print axioms ACSP.Arithmetic.TheoremA.all_levels_with_product_laws

