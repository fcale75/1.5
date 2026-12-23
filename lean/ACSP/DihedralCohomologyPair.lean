import ACSP.DihedralGeometricPair
import ACSP.DihedralRowSequence

/-! # The two reflections from restrictions on the geometric cohomology spaces -/
namespace ACSP.Hermitian.Orders
open Module Submodule
noncomputable section
variable {D : Type} [DivisionRing D] [StarRing D]

open Form.UnitPair.Frame NumberField IsDedekindDomain
variable {r : ℕ}
namespace AuxiliaryOrder
variable (A : AuxiliaryOrder D r)
open Matrix
open scoped Matrix.Module
variable {V : Type} [AddCommGroup V] [Module Dᵐᵒᵖ V]
    {H : Form Dᵐᵒᵖ V} {P : H.UnitPair} {m : ℕ} (F : P.Frame m)

open ACSP.Arithmetic.Dihedral.RankOne
variable [Fact A.p.Prime]
open ACSP.Arithmetic.Dihedral
variable [CharZero D] [CharZero Dᵐᵒᵖ]
    {G X : Type} [Group G] [TopologicalSpace G] [Ring X]
    [TopologicalSpace X] [IsTopologicalRing X] [T2Space X]
namespace LatticeAction
variable {A F} {S : IntegralSplit A}
    [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
    [SecondCountableTopology G] [Group.IsPerfect H.group]
    {σ : H.group →* G} {W : OpenSubgroup G} (cv : IsCompact (W : Set G))
    (levelEq : F.levelTwo (inclusion A.S) = Arithmetic.lattice σ W)
    (C : LatticeAction A F S (latticeProjection cv (MulEquiv.subgroupCongr levelEq)) X)
open AlgebraicGeometry Form.UnitPair CategoryTheory CategoryTheory.MonObj
open Inversion Arithmetic.Principal
open Arithmetic
attribute [local instance] Kernel.conjugation
variable {k Pic N : Type} [Field k] [AddCommGroup Pic] [AddCommGroup N] [Module k N]
    [Fact r.Prime] [CharP k r] [IsAlgClosed k] [NeZero (2 : k)]
    {B₀ : PicardAction (inclusion A.S) (Fin 3 ⊕ Fin m) Pic}
    (R : EllipticRows B₀)
    {inv : ProjectivePair.Cech.AbelianInvariants k}
    (law : ProjectivePair.Cech.AbelianLaws inv) (J : RowData R inv)
    (D₀ : DivisorRestriction k (J.ordinary.space R.bundle) k) (Q : SquarePullback k)
    {S₁ : Evaluation k N k}
    (Z : SurfaceCoordinates ((J.sequence D₀ law).evaluation
      (A.ev_zero R J.ordinary J.pointed D₀ (J.sequence D₀ law))) S₁)
    [Group.FG (F.levelTwo (inclusion A.S))]
    (k₀ : Type) [Field k₀] [Finite k₀] [Algebra k₀ k] [Algebra.IsAlgebraic k₀ k]
variable {Γ B : Type} [Group Γ] [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [T2Space B] [TotallyDisconnectedSpace B] {δ : Γ →* B} {U : OpenSubgroup B}
    {j₀ : Γ →* H.group} {embed : B →* G} {L₀ L₁ S₀ : Subgroup Γ}

include k₀ in
set_option maxHeartbeats 2400000 in
theorem cohomology_pair (approx : C.fullAtPrime)
    (curve : CurveRestriction A R J.ordinary D₀ Q)
    (maps : ∀ f (hf : B₀.pull f R.bundle = R.bundle) a b,
      (∀ x y : A.S, f • surfacePoint m x y =
        surfacePoint m (integerRow a x y) (integerRow b x y)) →
      Nonempty (SurfaceMaps A R J.ordinary J.pointed Z Q f hf a b))
    (perfect : pointPerfection k)
    (bound : Nat.card (Kernel.Ab (congruence σ W cv).ker) ∣ 2)
    (size : Nat.card (Kernel.MeasurableMeta σ) = 2) (full : DenseRange σ)
    (cp : IsCompact (U : Set B)) (dense : DenseRange δ)
    (ct : Continuous embed) (eq : ∀ x, σ (j₀ x) = embed (δ x))
    (d : CircleGenerator (GroupOf δ U) (Arithmetic.p δ U).ker)
    (plane : PlaneIn δ σ embed S₀)
    (first : ∀ x ∈ L₀, Commute (j₀ x) P.s₀)
    (second : ∀ x ∈ L₁, Commute (j₀ x) (P.U * P.s₀)) :
    Nonempty (ReflectedAction d.sign (inside δ U L₀) (inside δ U L₁) k) := by
  exact geometric_pair cv levelEq C R J.ordinary J.pointed D₀ Q (J.sequence D₀ law) Z law
    J.model J.curve J.realizes k₀ approx curve maps perfect
    bound size full cp dense ct eq d plane first second

end LatticeAction
end AuxiliaryOrder
end
end ACSP.Hermitian.Orders
