import ACSP.WeilEveryOpenLevel
import ACSP.TheoremAInfinitesimal

/-! # One congruence subgroup for all odd places and both realizations

For each faithful model and each principal level n, the subgroup Δ
lies inside level n and contains a principal subgroup. On its image,
with the congruence conditions of Choices.smaller_congruence, the
embedding is equivariant both for the intrinsic Weil action and for
the reduction of every signed characteristic-zero realization. -/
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


open IsLocalRing
local notation "O" => Hecke.integers (PadicAlgCl 2)
local notation "k₂" => ResidueField (O)
attribute [local instance] residualTwo residualClosed residualAlgebra



def classicalIntegralModel (σ : F →+* ℝ) : Prop :=
  AffineGroup.identifies R (definingAction H.left) ∧
  ∃ (_ : CharZero Dᵐᵒᵖ) (_ : FiniteDimensional Dᵐᵒᵖ W) (m : ℕ)
    (dim : 3 + m = finrank Dᵐᵒᵖ W) (v : W) (a : F)
    (s : Signature H.left σ v a) (B : QuaternionModel F Dᵐᵒᵖ)
    (norm : B.NormTheorem) (S : Choices B (s.diagonal m)),
    let ρ := isometryDiagonal s norm dim
    IdealConclusion S (.inl 1) ρ k₂ ∧
    ∀ {T : Type} [Fintype T] [DecidableEq T] (b : W ≃+ (T → ℚ))
      (e : Points R ℚ ≃* H.left.group),
      regular R = coordinateAlgebra ((basisModel H.left b).coords ∘ e) →
      ∀ n : ℕ+, ∃ (Δ : Subgroup (Points R ℤ)) (r : ℕ+)
        (U : OpenSubgroup (FiniteIsometries.groups B (s.diagonal m)).H),
        (AffineGroup.level R r).toSubgroup ≤ Δ ∧ Δ ≤ (AffineGroup.level R n).toSubgroup ∧
        Δ.map (e.toMonoidHom.comp (AffineGroup.base R ℚ)) = lattice ρ U ∧ allClassicalAt S (.inl 1) ρ U


omit [IsTotallyReal F] in
theorem atIntegralModel.classical (h : atIntegralModel H R σ k₂) :
    classicalIntegralModel H R σ := by
  obtain ⟨reg,hz,fd,m,dim,v,a,s,B,norm,S,first,all⟩ := h
  refine ⟨reg,hz,fd,m,dim,v,a,s,B,norm,S,first,?_⟩
  intro T _ _ b e eq n
  obtain ⟨Δ,r,U,low,up,img,wei⟩ := all b e eq n
  exact ⟨Δ,r,U,low,up,img,AllPlacesAt.classical S _ _ wei⟩

theorem all_integral_levels (sig : H.signature σ) (size : 3 ≤ finrank Dᵐᵒᵖ W)
    (fix : ScalarFixed F D) (ham : Hamilton F D)
    (laws : Polarization.EtaleInputs k₂)
    (model : weierstrassModel (Polarization.invariants k₂))
    (univ : poincareExistence k₂) (first : Inversion.thetaFirstOrder k₂)
    (matrix : AffineGroup.faithfulModel R (definingAction H.left)) :
    classicalIntegralModel H R σ ∧
    Infinite (Ab (AffineGroup.congruenceKernel R)) ∧ Infinite (AffineGroup.congruenceKernel R) := by
  obtain ⟨occ,_⟩ := from_first_order H sig size fix ham laws model univ first
  obtain ⟨h,inf⟩ := occurrence.at_faithful H R matrix occ
  exact ⟨h.classical H R,inf⟩

end TheoremA
end
end ACSP.Arithmetic
