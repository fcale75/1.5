import ACSP.FaithfulMatrixAction
import ACSP.TheoremAClassicalReduction

/-! # Theorem A for a faithful generic action, without equations for its image -/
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
    {σ : F →+* ℝ} (H : RightForm D W) {k : Type} [Field k] [CharP k 2]


open AffineGroup
variable (R : Type) [CommRing R] [HopfAlgebra ℤ R] [Algebra.FiniteType ℤ R]


omit [IsTotallyReal F] in
theorem occurrence.at_faithful
    (model : AffineGroup.faithfulModel R (definingAction H.left))
    (occ : occurrence H σ k) : atIntegralModel H R σ k ∧
    Infinite (Ab (AffineGroup.congruenceKernel R)) ∧ Infinite (AffineGroup.congruenceKernel R) := by
  have reg := model.identifies (fun _ _ _ => rfl)
  obtain ⟨hz,fd,m,dim,v,a,s,B,norm,S,h,all⟩ := occ
  refine ⟨⟨reg,hz,fd,m,dim,v,a,s,B,norm,S,h,?_⟩,?_⟩
  · intro T _ _ b e eq n
    obtain ⟨forward,back⟩ := cofinal_images (basisModel H.left b) e eq
    obtain ⟨l,hl⟩ := back n
    obtain ⟨U,wei,up,d,low⟩ := all b l
    obtain ⟨r,hr⟩ := forward d
    obtain ⟨Δ,hu,hd,eq⟩ := lift_principal e _ n r (le_trans up hl) (le_trans hr low)
    exact ⟨Δ,r,U,hd,hu,eq,wei⟩
  apply AffineGroup.isometry_infinite R H.left reg
  apply (signature_model s norm dim).infinite
  apply (Principal.model_infinite_iff _).mpr
  rw [Principal.projection_kernel,IntegralRows.kernel_eq]
  let U := standardBox B _ (s.diagonal m)
  obtain ⟨_,_,inf⟩ := h
  let α := (s.coordinates norm dim).symm
  have : Infinite (Kernel.Ab (congruence ((FiniteIsometries.diagonal B (s.diagonal m)).comp
      α.toMonoidHom) U.level U.level_compact).ker) := (inf U.level U.level_compact).1
  let f := abEquiv (change_kernel (FiniteIsometries.diagonal B (s.diagonal m))
    U.level U.level_compact α).some
  exact Infinite.of_injective f f.injective

open IsLocalRing
local notation "O" => Hecke.integers (PadicAlgCl 2)
local notation "k₂" => ResidueField (O)
attribute [local instance] residualTwo residualClosed residualAlgebra


theorem faithful_integral (sig : H.signature σ) (size : 3 ≤ finrank Dᵐᵒᵖ W)
    (fix : ScalarFixed F D) (ham : Hamilton F D)
    (laws : Polarization.EtaleInputs k₂)
    (model : weierstrassModel (Polarization.invariants k₂))
    (univ : poincareExistence k₂) (perfect : Inversion.thetaPerfection k₂)
    (matrix : AffineGroup.faithfulModel R (definingAction H.left)) :
    classicalOccurrence H σ ∧ atIntegralModel H R σ k₂ ∧
      Infinite (Kernel.Ab (AffineGroup.congruenceKernel R)) ∧
      Infinite (AffineGroup.congruenceKernel R) := by
  obtain ⟨occ,cl,_⟩ := with_classical_reduction H sig size fix ham laws model univ perfect
  exact ⟨cl,occurrence.at_faithful H R matrix occ⟩

end TheoremA
end
end ACSP.Arithmetic
