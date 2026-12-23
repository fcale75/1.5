import ACSP.TheoremAAmple
import WeierstrassBridge

/-! # Theorem A with the Weierstrass model and finite quotients constructed -/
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

theorem with_weierstrass_curve (sig : H.signature σ) (size : 3 ≤ finrank Dᵐᵒᵖ W)
    (fix : ScalarFixed F D) (ham : Hamilton F D)
    (laws : Polarization.AmpleInputs k₂)
    (univ : poincareExistence k₂) :
    occurrence H σ k₂ ∧ reducedOccurrence H σ ∧ infiniteModels H := by
  let := residue_algebraic
  obtain ⟨occ,inf⟩ := from_ample_rr H sig size fix ham laws
    (model (Polarization.invariants k₂)) univ
  refine ⟨occ,?_,inf⟩
  obtain ⟨cz,fd,m,dim,v,a,s,B,norm,S,⟨dense,⟨fg,all⟩,_⟩,_⟩ := occ
  refine ⟨cz,fd,m,dim,v,a,s,B,norm,S,dense,fg,fun w => ?_⟩
  exact Choices.containsWeilAlong.reduction S _ w _ dense _ (all w) (O) residue_surjective

theorem with_weierstrass_classical (sig : H.signature σ) (size : 3 ≤ finrank Dᵐᵒᵖ W)
    (fix : ScalarFixed F D) (ham : Hamilton F D)
    (laws : Polarization.AmpleInputs k₂)
    (univ : poincareExistence k₂) :
    occurrence H σ k₂ ∧ classicalOccurrence H σ ∧ infiniteModels H := by
  obtain ⟨occ,red,inf⟩ := with_weierstrass_curve H sig size fix ham laws univ
  exact ⟨occ,red.classical H,inf⟩

theorem with_weierstrass_all_levels (sig : H.signature σ) (size : 3 ≤ finrank Dᵐᵒᵖ W)
    (fix : ScalarFixed F D) (ham : Hamilton F D)
    (laws : Polarization.AmpleInputs k₂)
    (univ : poincareExistence k₂)
    (R : Type) [CommRing R] [HopfAlgebra ℤ R] [Algebra.FiniteType ℤ R]
    (matrix : AffineGroup.faithfulModel R (definingAction H.left)) :
    classicalIntegralModel H R σ ∧ Infinite (Ab (AffineGroup.congruenceKernel R)) ∧
      Infinite (AffineGroup.congruenceKernel R) :=
  all_levels_of_ample_rr H R sig size fix ham laws (model (Polarization.invariants k₂))
    univ matrix

end TheoremA
end
end ACSP.Arithmetic

#print axioms ACSP.Arithmetic.TheoremA.with_weierstrass_curve
#print axioms ACSP.Arithmetic.TheoremA.with_weierstrass_classical
#print axioms ACSP.Arithmetic.TheoremA.with_weierstrass_all_levels
