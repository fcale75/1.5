import ACSP.TheoremAEtale
import ACSP.TowerClassicalWeil

/-! # Theorem A with automatic integrality for the classical Weil action -/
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

def classicalOccurrence (σ : F →+* ℝ) : Prop :=
  ∃ (_ : CharZero Dᵐᵒᵖ) (_ : FiniteDimensional Dᵐᵒᵖ W) (m : ℕ)
    (dim : 3 + m = finrank Dᵐᵒᵖ W) (v : W) (a : F)
    (s : Signature H.left σ v a) (B : QuaternionModel F Dᵐᵒᵖ)
    (norm : B.NormTheorem) (S : Choices B (s.diagonal m)),
    let ρ := isometryDiagonal s norm dim
    let i := Sum.inl (1 : Fin 3)
    ∃ (dense : DenseRange ρ) (_ : Group.FG (lattice ρ (S.level i))),
      ∀ v, S.containsClassicalAlong i v ρ (S.idealTower i v).levels dense

omit [IsTotallyReal F] in
theorem reducedOccurrence.classical (h : reducedOccurrence H σ) : classicalOccurrence H σ := by
  obtain ⟨cz,fd,m,dim,v,a,s,B,norm,S,dense,fg,all⟩ := h
  exact ⟨cz,fd,m,dim,v,a,s,B,norm,S,dense,fg,fun w =>
    Choices.containsReductionAlong.classical S _ w _ dense _ (all w)⟩

theorem with_classical_reduction (sig : H.signature σ) (size : 3 ≤ finrank Dᵐᵒᵖ W)
    (fix : ScalarFixed F D) (ham : Hamilton F D)
    (laws : Polarization.EtaleInputs k₂)
    (model : weierstrassModel (Polarization.invariants k₂))
    (univ : poincareExistence k₂) (perfect : Inversion.thetaPerfection k₂) :
    occurrence H σ k₂ ∧ classicalOccurrence H σ ∧ infiniteModels H := by
  obtain ⟨occ,red,inf⟩ := from_etale_quotients H sig size fix ham laws model univ perfect
  exact ⟨occ,red.classical H,inf⟩

end TheoremA
end
end ACSP.Arithmetic
