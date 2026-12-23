import ACSP.TowerWeilReduction
import ACSP.TheoremAOriginDivisor
import ACSP.PadicReduction

/-! # Theorem A for the ring of integers in the algebraic closure of ℚ₂

The same injection realizes the intrinsic Weil representation and, via
pointwise reduction, the scalar extension of any integral action satisfying
the metaplectic sign and Schrödinger covariance identities. -/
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
local instance residualTwo : CharP k₂ 2 := Hecke.residue_char (Hecke.padic_small 2)
local instance residualClosed : IsAlgClosed k₂ := Hecke.residue_closed _
local instance residualAlgebra : Algebra (ZMod 2) k₂ :=
  (ZMod.castHom (dvd_refl 2) k₂).toAlgebra

open Polynomial in
theorem residue_algebraic : Algebra.IsAlgebraic (ZMod 2) k₂ := by
  constructor
  intro b
  obtain ⟨a,rfl⟩ := residue_surjective b
  obtain ⟨m,n,lt,eq⟩ := Hecke.repeated_powers a
  refine ⟨Polynomial.X^m - Polynomial.X^n,sub_ne_zero.mpr (fun h => ?_),?_⟩
  · have d := congrArg Polynomial.natDegree h
    rw [natDegree_X_pow,natDegree_X_pow] at d
    exact lt.ne d
  rw [map_sub,_root_.map_pow,_root_.map_pow,aeval_X,eq,sub_self]

def reducedOccurrence (σ : F →+* ℝ) : Prop :=
  ∃ (_ : CharZero Dᵐᵒᵖ) (_ : FiniteDimensional Dᵐᵒᵖ W) (m : ℕ)
    (dim : 3 + m = finrank Dᵐᵒᵖ W) (v : W) (a : F)
    (s : Signature H.left σ v a) (B : QuaternionModel F Dᵐᵒᵖ)
    (norm : B.NormTheorem) (S : Choices B (s.diagonal m)),
    let ρ := isometryDiagonal s norm dim
    let i := Sum.inl (1 : Fin 3)
    ∃ (dense : DenseRange ρ) (_ : Group.FG (lattice ρ (S.level i))),
      ∀ v, S.containsReductionAlong i v ρ (S.idealTower i v).levels k₂ dense (O)

theorem with_integral_weil (sig : H.signature σ) (size : 3 ≤ finrank Dᵐᵒᵖ W)
    (fix : ScalarFixed F D) (ham : Hamilton F D)
    (invariants : AbelianInvariants k₂) (laws : AbelianLaws invariants)
    (model : weierstrassModel invariants)
    (origin : ACSP.Arithmetic.Dihedral.ellipticOrigin invariants)
    (quot : separableQuotients k₂)
    (univ : poincareExistence k₂) (perfect : Inversion.thetaPerfection k₂) :
    occurrence H σ k₂ ∧ reducedOccurrence H σ ∧ infiniteModels H := by
  let := residue_algebraic
  obtain ⟨occ,inf⟩ := from_origin_divisor H sig size fix ham invariants laws model origin
    quot univ perfect
  refine ⟨occ,?_,inf⟩
  obtain ⟨cz,fd,m,dim,v,a,s,B,norm,S,⟨dense,⟨fg,all⟩,_⟩,_⟩ := occ
  refine ⟨cz,fd,m,dim,v,a,s,B,norm,S,dense,fg,fun w => ?_⟩
  exact Choices.containsWeilAlong.reduction S _ w _ dense _ (all w) (O) residue_surjective

end TheoremA
end
end ACSP.Arithmetic
