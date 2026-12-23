import ACSP.DihedralProductTheta
import ACSP.DihedralEllipticPair

/-! # The reflection pair from restriction and translation of line bundles -/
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
open Form.UnitPair
variable {E₀ : Type} [AddCommGroup E₀] [Module A.S E₀]
open Inversion Arithmetic.Principal
open Arithmetic
attribute [local instance] Kernel.conjugation
variable {k T Pic N : Type} [Field k] [Group T] [AddCommGroup Pic] [AddCommGroup N] [Module k N]
    [Fact r.Prime] [CharP k r] [IsAlgClosed k] [NeZero (2 : k)]
    {B₀ : PicardAction (inclusion A.S) (Fin 3 ⊕ Fin m) Pic}
    (R : EllipticRows B₀) (U₁ W₁ : PullbackSpaces B₀ k)
    (D₀ : DivisorRestriction k (U₁.space R.bundle) k) (Q : SquarePullback k)
    (E : OriginSequence U₁ W₁ R.bundle D₀.global)
    {S₁ : Evaluation k N k}
    (Z : SurfaceCoordinates (E.evaluation (A.ev_zero R U₁ W₁ D₀ E)) S₁)
    (O : ThetaOperators k (U₁.space (A.p • R.bundle)) T ((Fin 3 ⊕ Fin m) → E₀))
    [Group.FG (F.levelTwo (inclusion A.S))]
    [FiniteDimensional k (U₁.space (A.p • R.bundle))]
    (k₀ : Type) [Field k₀] [Finite k₀] [Algebra k₀ k] [Algebra.IsAlgebraic k₀ k]
variable {Γ B : Type} [Group Γ] [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [T2Space B] [TotallyDisconnectedSpace B] {δ : Γ →* B} {U : OpenSubgroup B}
    {j₀ : Γ →* H.group} {η : B →* G} {L₀ L₁ S₀ : Subgroup Γ}

include k₀ in
set_option maxHeartbeats 2400000 in
theorem bundle_pair (approx : C.fullAtPrime)
    (curve : CurveRestriction A R U₁ D₀ Q)
    (maps : ∀ f (hf : B₀.pull f R.bundle = R.bundle) a b,
      (∀ x y : A.S, f • surfacePoint m x y =
        surfacePoint m (integerRow a x y) (integerRow b x y)) →
      Nonempty (SurfaceMaps A R U₁ W₁ Z Q f hf a b))
    (kill : ∀ x : E₀, A.p • x = 0) (card : Nat.card E₀ = A.p^2)
    (sq : A.translationSquares R U₁ O)
    (perfect : ∀ t : T, (∀ u : T, Commute t u) → O.E.q t = 1)
    (dim : finrank k (U₁.space (A.p • R.bundle)) = A.p ^ (3+m))
    (bound : Nat.card (Kernel.Ab (congruence σ W cv).ker) ∣ 2)
    (size : Nat.card (Kernel.MeasurableMeta σ) = 2) (full : DenseRange σ)
    (cp : IsCompact (U : Set B)) (dense : DenseRange δ)
    (ct : Continuous η) (eq : ∀ x, σ (j₀ x) = η (δ x))
    (d : CircleGenerator (GroupOf δ U) (Arithmetic.p δ U).ker)
    (plane : PlaneIn δ σ η S₀)
    (first : ∀ x ∈ L₀, Commute (j₀ x) P.s₀)
    (second : ∀ x ∈ L₁, Commute (j₀ x) (P.U * P.s₀)) :
    Nonempty (ReflectedAction d.sign (inside δ U L₀) (inside δ U L₁) k) := by
  let P₁ := A.evaluationPlane F R U₁ W₁ E (A.ev_zero R U₁ W₁ D₀ E) Z Q maps
  let tr := A.bundleTrace F R U₁ W₁ D₀ Q E curve
  have nz := tr.nonzero P₁
  have : Nontrivial (U₁.space (A.p • R.bundle)) := ⟨_,0,nz⟩
  have : Group.FG (A.onEvaluation F R U₁ W₁ E (A.ev_zero R U₁ W₁ D₀ E)).Δ :=
    inferInstanceAs (Group.FG (F.levelTwo (inclusion A.S)))
  exact elliptic_pair cv levelEq C (θ := A.productTheta R U₁ O sq kill)
    P₁ k₀ approx tr kill card (A.product_lift F R U₁ O sq kill) perfect
    (A.productDeck R U₁ O sq kill (z := E.forget P₁.w) nz) dim
    bound size full cp dense ct eq d plane (F.levelTwo (inclusion A.S)).subtype
    Subtype.val_injective (fun _ => rfl) rfl rfl first second

end LatticeAction
end AuxiliaryOrder
end
end ACSP.Hermitian.Orders
