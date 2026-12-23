import ACSP.DihedralPointPerfection
import ACSP.DihedralPointedNonzero
import ACSP.DihedralPlanePair

/-! # The pair from two projective matrices on the actual cohomology plane

No condition on ordinary cohomology or on the pullback of the
auxiliary isogeny remains. The two displayed transformations are for
the inverse matrices, since the representation is by inverse pullback.
-/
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
variable {k Pic : Type} [Field k] [AddCommGroup Pic]
    [Fact r.Prime] [CharP k r] [IsAlgClosed k] [NeZero (2 : k)]
    {B₀ : PicardAction (inclusion A.S) (Fin 3 ⊕ Fin m) Pic}
    (R : EllipticRows B₀)
    {inv : ProjectivePair.Cech.AbelianInvariants k}
    (law : ProjectivePair.Cech.AbelianLaws inv) (J : RowData R inv)
    (coords : J.pointed.space R.bundle ≃ₗ[k] k × k)
    [Group.FG (F.levelTwo (inclusion A.S))]
    (k₀ : Type) [Field k₀] [Finite k₀] [Algebra k₀ k] [Algebra.IsAlgebraic k₀ k]
variable {Γ B : Type} [Group Γ] [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [T2Space B] [TotallyDisconnectedSpace B] {δ : Γ →* B} {U : OpenSubgroup B}
    {j₀ : Γ →* H.group} {embed : B →* G} {L₀ L₁ S₀ : Subgroup Γ}

include k₀ law in
set_option maxHeartbeats 2400000 in
theorem projective_pair (approx : C.fullAtPrime)
    (diag : ∃ c : k, ∀ w, coords (J.pointed.pull
      (F.integralRep (inclusion A.S) (F.reflection (inclusion A.S))⁻¹)
      (R.invariant F _) w) = c • ((coords w).1,-(coords w).2))
    (shear : ∃ c : k, ∀ w, coords (J.pointed.pull
      (F.integralRep (inclusion A.S) (F.shear (inclusion A.S))⁻¹)
      (R.invariant F _) w) = c • ((coords w).1,(coords w).2 + 2*(coords w).1))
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
  let TH := J.model.bundleTranslations (A.p • R.bundle)
  let M := J.curve.onPoints (J.model.geometricMaps A.p J.realizes)
  let e := J.model.ellipticTorsion A.p
  exact plane_pair cv levelEq C R J.ordinary J.pointed (J.system.origin R.bundle)
    (J.zero_evaluation law coords) law J.model e TH M.matrix k₀ approx
    (A.injective_beta R J) ⟨coords,2,NeZero.ne _,diag,shear⟩
    (e.card law A.prime_scalar) (J.model.bundle_perfect law perfect A.p A.prime_scalar)
    bound size full cp dense ct eq d plane first second

end LatticeAction
end AuxiliaryOrder
end
end ACSP.Hermitian.Orders
