import ACSP.DihedralBetaInjection
import ACSP.DihedralSchemePair

/-! # From the action on the evaluation plane to a pair of reflections -/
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
open Form.UnitPair CategoryTheory CategoryTheory.MonObj
variable {E₀ : Type} [AddCommGroup E₀] [Module A.S E₀]
open Inversion Arithmetic.Principal
open Arithmetic
attribute [local instance] Kernel.conjugation
variable {k T Pic N : Type} [Field k] [Group T] [AddCommGroup Pic] [AddCommGroup N] [Module k N]
    [Fact r.Prime] [CharP k r] [IsAlgClosed k] [NeZero (2 : k)]
    {B₀ : PicardAction (inclusion A.S) (Fin 3 ⊕ Fin m) Pic}
    (R : EllipticRows B₀) (U₁ W₁ : PullbackSpaces B₀ k)
    (E : OriginSequence U₁ W₁ R.bundle N) (zero : ∀ x, E.ev x = 0)
    {inv : ProjectivePair.Cech.AbelianInvariants k}
    (law : ProjectivePair.Cech.AbelianLaws inv) (model : ProductModel R U₁ inv)
    (e : model.Torsion A.p E₀) (TH : model.Translations (A.p • R.bundle) T)
    (M : model.MatrixGeometry e TH)
    [Group.FG (F.levelTwo (inclusion A.S))]
    (k₀ : Type) [Field k₀] [Finite k₀] [Algebra k₀ k] [Algebra.IsAlgebraic k₀ k]
variable {Γ B : Type} [Group Γ] [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [T2Space B] [TotallyDisconnectedSpace B] {δ : Γ →* B} {U : OpenSubgroup B}
    {j₀ : Γ →* H.group} {embed : B →* G} {L₀ L₁ S₀ : Subgroup Γ}

include k₀ law M in
set_option maxHeartbeats 2400000 in
theorem plane_pair (approx : C.fullAtPrime)
    (inj : Function.Injective (A.betaPull R U₁))
    (P₁ : Plane (A.onEvaluation F R U₁ W₁ E zero)
      (F.reflection (inclusion A.S)) (F.shear (inclusion A.S)))
    (card : Nat.card E₀ = A.p^2)
    (perfect : ∀ t : T, (∀ u : T, Commute t u) → TH.ext.q t = 1)
    (bound : Nat.card (Kernel.Ab (congruence σ W cv).ker) ∣ 2)
    (size : Nat.card (Kernel.MeasurableMeta σ) = 2) (full : DenseRange σ)
    (cp : IsCompact (U : Set B)) (dense : DenseRange δ)
    (ct : Continuous embed) (eq : ∀ x, σ (j₀ x) = embed (δ x))
    (d : CircleGenerator (GroupOf δ U) (Arithmetic.p δ U).ker)
    (plane : PlaneIn δ σ embed S₀)
    (first : ∀ x ∈ L₀, Commute (j₀ x) P.s₀)
    (second : ∀ x ∈ L₁, Commute (j₀ x) (P.U * P.s₀)) :
    Nonempty (ReflectedAction d.sign (inside δ U L₀) (inside δ U L₁) k) := by
  let O := e.operators TH law
  have sq := A.geometric_squares R U₁ law e TH M
  let tr := A.splitTrace F R U₁ W₁ E zero inj
  have nz := tr.nonzero P₁
  have : Nontrivial (U₁.space (A.p • R.bundle)) := ⟨_,0,nz⟩
  obtain ⟨finite,dim⟩ := model.dimension law A.p A.prime.pos
  have : Group.FG (A.onEvaluation F R U₁ W₁ E zero).Δ :=
    inferInstanceAs (Group.FG (F.levelTwo (inclusion A.S)))
  exact elliptic_pair cv levelEq C (θ := A.productTheta R U₁ O sq e.killed)
    P₁ k₀ approx tr e.killed card (A.product_lift F R U₁ O sq e.killed)
    (e.operator_perfect TH law perfect)
    (A.productDeck R U₁ O sq e.killed (z := E.forget P₁.w) nz) dim
    bound size full cp dense ct eq d plane (F.levelTwo (inclusion A.S)).subtype
    Subtype.val_injective (fun _ => rfl) rfl rfl first second

end LatticeAction
end AuxiliaryOrder
end
end ACSP.Hermitian.Orders
