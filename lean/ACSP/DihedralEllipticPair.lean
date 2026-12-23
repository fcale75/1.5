import ACSP.DihedralTracePair
import ACSP.DihedralApproximateShear
import ACSP.DihedralTorsionKernel

/-! # The reflection pair using only abstract perfection of the theta pairing

No choice of symplectic coordinates on elliptic torsion is required.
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
open Form.UnitPair
variable {E₀ : Type} [AddCommGroup E₀] [Module A.S E₀]
open Inversion Arithmetic.Principal
variable {k Y T : Type} [Field k] [AddCommGroup Y] [Module k Y] [Group T]
    {θ : OddTheta A.p k Y T ((Fin 3 ⊕ Fin m) → E₀)} {ρ : F.levelTwo (inclusion A.S) →* Y ≃ₗ[k] Y}

open Arithmetic
attribute [local instance] Kernel.conjugation
variable
    {R N Z : Type} [Group R] [AddCommGroup N] [Module k N] [AddCommGroup Z]
    [Module k Z] {L : Evaluation k N Z} {E : Action L R} {s u : E.Δ}
    (P₀ : Plane E s u) {i : F.levelTwo (inclusion A.S) →* E.Δ}
    (k₀ : Type) [Field k₀] [Finite k₀] [Algebra k₀ k] [Algebra.IsAlgebraic k₀ k]
    [Group.FG E.Δ] [Group.FG (F.levelTwo (inclusion A.S))]
    [IsAlgClosed k] [NeZero (2 : k)] [FiniteDimensional k Y]

variable {Γ B : Type} [Group Γ] [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [T2Space B] [TotallyDisconnectedSpace B] {δ : Γ →* B} {U : OpenSubgroup B}
    {j₀ : Γ →* H.group} {η : B →* G} {L₀ L₁ S₀ : Subgroup Γ}

include k₀ in
set_option maxHeartbeats 1800000 in
theorem elliptic_pair (approx : C.fullAtPrime)
    (trace : IsogenyTrace E i (A.other F) ρ)
    (kill : ∀ x : E₀, A.p • x = 0) (card : Nat.card E₀ = A.p^2)
    (lift : ∀ g, Nonempty (θ.LiftOver (ρ g) (F.productAction (inclusion A.S) E₀ g)))
    (perfect : θ.PerfectPairing)
    (deck : θ.Deck (IntegralSplit.betaKernel A (Fin 3 ⊕ Fin m) E₀) (trace.vector P₀))
    (dim : finrank k Y = A.p ^ (3+m))
    (bound : Nat.card (Kernel.Ab (congruence σ W cv).ker) ∣ 2)
    (size : Nat.card (Kernel.MeasurableMeta σ) = 2) (full : DenseRange σ)
    (cp : IsCompact (U : Set B)) (dense : DenseRange δ)
    (ct : Continuous η) (eq : ∀ x, σ (j₀ x) = η (δ x))
    (d : CircleGenerator (GroupOf δ U) (Arithmetic.p δ U).ker)
    (plane : PlaneIn δ σ η S₀)
    (b : E.Δ →* H.group) (inj : Function.Injective b) (coords : ∀ z, b (i z) = z.val)
    (hs : b s = P.s₀) (shear : b u = P.U)
    (first : ∀ x ∈ L₀, Commute (j₀ x) P.s₀)
    (second : ∀ x ∈ L₁, Commute (j₀ x) (P.U * P.s₀)) :
    Nonempty (ReflectedAction d.sign (inside δ U L₀) (inside δ U L₁) k) := by
  obtain ⟨w⟩ := S.torsion_basis kill card
  have : Nontrivial Y := ⟨_,0,trace.nonzero P₀⟩
  have lifts := S.convert_lifts F w lift
  have pairing := C.product_pairing (w.power _) approx lifts perfect
  rw [← w.beta_kernel] at deck
  exact reflected_pair cv levelEq C (w.power _) P₀ k₀ approx trace lifts pairing deck dim
    bound size full cp dense ct eq d plane b inj coords hs shear first second

end LatticeAction
end AuxiliaryOrder
end
end ACSP.Hermitian.Orders
