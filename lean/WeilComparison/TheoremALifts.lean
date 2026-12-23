import LocalWeil
import ACSP.TheoremAAllLevels

/-! # A characteristic-zero realization at every odd place in Theorem A -/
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

open Sp Sp.Parameter Sp.Parameter.ClassicalModel OddTower

/-- The same subgroup carries both the comparison with all signed actions
and the reduction of a particular integral action on a double cover. -/
def realizedIntegralModel (σ : F →+* ℝ) : Prop :=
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
        Δ.map (e.toMonoidHom.comp (AffineGroup.base R ℚ)) = lattice ρ U ∧
        allClassicalAt S (.inl 1) ρ U ∧
        ∃ (le : U ≤ S.level (.inl 1))
          (cw : IsCompact (U : Set (FiniteIsometries.groups B (s.diagonal m)).H)) (dense : DenseRange ρ)
          (_ : Group.FG (lattice ρ U)), ∀ w,
          S.containsBothAt (.inl 1) w ρ (algebraMap (O) k₂)
            (actualLift («P» := FieldAt w) (E := PadicAlgCl 2)) le cw dense

omit [IsTotallyReal F] in
theorem classicalIntegralModel.realized (h : classicalIntegralModel H R σ) :
    realizedIntegralModel H R σ := by
  obtain ⟨id,cz,fd,m,dim,v,a,s,B,norm,S,concl,levels⟩ := h
  refine ⟨id,cz,fd,m,dim,v,a,s,B,norm,S,concl,?_⟩
  intro T ft dt b e eq n
  obtain ⟨Δ,r,U,lo,hi,img,cl⟩ := levels b e eq n
  exact ⟨Δ,r,U,lo,hi,img,cl,cl.actual⟩

end TheoremA
end
end ACSP.Arithmetic

#print axioms ACSP.Arithmetic.TheoremA.classicalIntegralModel.realized
