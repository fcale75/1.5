import ACSP.TheoremA
import ACSP.AffineLiftPrincipal

/-! # The Weil representations inside any principal congruence subgroup -/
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

def atIntegralModel (σ : F →+* ℝ) (k : Type) [Field k] [CharP k 2] : Prop :=
  AffineGroup.identifies R (definingAction H.left) ∧
  ∃ (_ : CharZero Dᵐᵒᵖ) (_ : FiniteDimensional Dᵐᵒᵖ W) (m : ℕ)
    (dim : 3 + m = finrank Dᵐᵒᵖ W) (v : W) (a : F)
    (s : Signature H.left σ v a) (B : QuaternionModel F Dᵐᵒᵖ)
    (norm : B.NormTheorem) (S : Choices B (s.diagonal m)),
    let ρ := isometryDiagonal s norm dim
    IdealConclusion S (.inl 1) ρ k ∧
    ∀ {T : Type} [Fintype T] [DecidableEq T] (b : W ≃+ (T → ℚ))
      (e : Points R ℚ ≃* H.left.group),
      regular R = coordinateAlgebra ((basisModel H.left b).coords ∘ e) →
      ∀ n : ℕ+, ∃ (Δ : Subgroup (Points R ℤ)) (r : ℕ+)
        (U : OpenSubgroup (FiniteIsometries.groups B (s.diagonal m)).H),
        (AffineGroup.level R r).toSubgroup ≤ Δ ∧ Δ ≤ (AffineGroup.level R n).toSubgroup ∧
        Δ.map (e.toMonoidHom.comp (AffineGroup.base R ℚ)) = lattice ρ U ∧ AllPlacesAt S (.inl 1) ρ k U

omit [IsTotallyReal F] in
theorem occurrence.integral (model : AffineGroup.matrixModel R (definingAction H.left))
    (occ : occurrence H σ k) : atIntegralModel H R σ k := by
  obtain ⟨hz,fd,m,dim,v,a,s,B,norm,S,h,all⟩ := occ
  refine ⟨model.identifies,hz,fd,m,dim,v,a,s,B,norm,S,h,?_⟩
  intro T _ _ b e reg n
  obtain ⟨forward,back⟩ := cofinal_images (basisModel H.left b) e reg
  obtain ⟨l,hl⟩ := back n
  obtain ⟨U,wei,up,d,low⟩ := all b l
  obtain ⟨r,hr⟩ := forward d
  obtain ⟨Δ,hu,hd,eq⟩ := lift_principal e _ n r (le_trans up hl) (le_trans hr low)
  exact ⟨Δ,r,U,hd,hu,eq,wei⟩

variable [IsAlgClosed k] [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]

theorem affine (sig : H.signature σ) (size : 3 ≤ finrank Dᵐᵒᵖ W)
    (fix : ScalarFixed F D) (ham : Hamilton F D) (geometry : CubicTheorems k)
    (model : AffineGroup.matrixModel R (definingAction H.left)) :
    atIntegralModel H R σ k ∧ Infinite (Ab (AffineGroup.congruenceKernel R)) ∧
      Infinite (AffineGroup.congruenceKernel R) := by
  obtain ⟨occ,inf⟩ := theoremA H sig size fix ham geometry
  exact ⟨occurrence.integral H R model occ,inf R model⟩

end TheoremA
end
end ACSP.Arithmetic
