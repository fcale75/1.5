import ACSP.HamiltonOddQuotient
import ACSP.ProjectiveCubicData

namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter
open Matrix SplitUnitary Sp Sp.Parameter
open scoped Quaternion Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper

namespace HamiltonSplit

open Inversion Kernel TensorProduct
attribute [local instance] OddProduct.symplectic_topology Kernel.conjugation Kernel.conjugation_continuous

variable {F D W₀ : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] [CharZero D] [AddCommGroup W₀] [Module D W₀] [FiniteDimensional D W₀]
    {B : QuaternionModel F D} {H : Form D W₀} {σ : F →+* ℝ} {e : W₀} {a : F} {m : ℕ}
    (sig : Signature H σ e a) (dim : 3 + m = finrank D W₀)


variable {k : Type} [Field k] {i : Fin 3 ⊕ Fin m}

variable [CharP k 2] [IsAlgClosed k]


open Hermitian.QuaternionModel.Hamilton Inversion.Integrality
variable {J₁ : Type} [Fintype J₁] [DecidableEq J₁]
    (ha : B.a = -1) (hb : B.b = -1) (b : Basis J₁ ℚ F)
local notation "hnorm" => hamilton_positive_norm ha hb σ
local notation "ρ" => isometryDiagonal sig hnorm dim

section
open scoped Classical
variable [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]
    {X₀ : Type} [AddCommGroup X₀]
    (w : HamiltonCurve.Omega k)
    (basis : OddPlace.IntegerBasis b)
    (q : TateQuotient ((PrimeTate.transport ha hb (HamiltonCurve.DivisionBasis.all_primes w) basis (HamiltonCurve.torsion_bound k)).power
      (Signature.diagonal sig m)) X₀)

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ProjectivePair ProjectivePair.Cech
open ProjectivePair.Cech.OddCohomology
open scoped CategoryTheory.MonObj
attribute [local instance] finite_matrix_torsionFree
variable [IsTotallyReal F]
open Index IntegralRows HamiltonCurve LocalFrameMap PicardSystem TateQuotient.CurveMap
set_option maxHeartbeats 6500000

theorem hamilton_projective_quotient (positive : i ≠ .inl 0) (geometry : PolarizedData k) :
    ∃ n : ℕ,
    let lev := orderLevel ha hb b (Signature.diagonal sig m) (q.integralRing w) (q.full w) n
    IdealConclusion lev i ρ k ∧ InEveryLattice lev i ρ k ∧ Principal.ActionInfinite (definingAction H) := by
  obtain ⟨E,ge,pe,ie,u,j,openJ,over,pts,powers,ell⟩ := geometry.cubic
  have := SquareZero.comm_of_points u
  obtain ⟨C,ac,R,⟨T⟩⟩ := geometry.picard E
  obtain ⟨Y,gy,py,iy,p,mp,⟨product⟩⟩ := powers ((Fin 3 ⊕ Fin m) × J₁)
  have := SquareZero.comm_of_points (labels u p product)
  obtain ⟨Y₀,g₀,p₀,i₀,y,my,⟨part⟩⟩ := powers (J₁ × Complement i)
  obtain ⟨Y₁,g₁,p₁,i₁,l,ml,⟨sel⟩⟩ := powers J₁
  have fin : (q.φ.ker : Set (((Fin 3 ⊕ Fin m) × J₁) → Points k)).Finite := by
    rw [q.ker]
    exact TatePower.finite_subgroup _
  obtain ⟨Z,gz,pz,iz,π₀,mono,onto,ker,quot,eZ⟩ :=
    geometry.quotients (labels u p product) q.φ.ker fin
  have k₀ := ker
  have q₀ := quot
  rw [q.ker] at k₀ q₀
  obtain ⟨v,_,_,_,_,_,_,finite,et,sur⟩ := TateQuotient.CurveMap.maps q u p product π₀ onto k₀ q₀
  have := SquareZero.comm_of_points v
  obtain ⟨P,ap,system,⟨products⟩⟩ := geometry.picard Z
  refine hamilton_geometric_cover (i := i) sig dim ha hb b w basis q
    (system := system) (products := products) R T j over pts p product y part π₀ onto ker quot
    positive eZ l sel geometry.picard geometry.dual (fun O ch => (ell R T O ch).1) ?_ ?_ ?_
  · intro O ch
    exact projectivePowerIndex.other (O := O) (w := w) ((ell R T O ch).2 w) y part
  · intro O ch B' _ _ _ r _ s _ split
    have ampleZ := (((ell R T O ch).2 w) p product (Equiv.prodComm _ _) Z).1 π₀ finite et sur
    exact projectivePowerIndex.selected (O := O) (w := w) ((ell R T O ch).2 w) ampleZ l sel r s split
  intro O ch
  exact projectivePowerIndex.whole (O := O) (w := w) ((ell R T O ch).2 w) p product (Equiv.prodComm _ _) π₀ finite et sur system products

end
end HamiltonSplit
end
end ACSP.Arithmetic
