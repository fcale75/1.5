import ACSP.DihedralLatticeSign
import ACSP.DihedralPairRestriction

/-! # From the isogeny trace on the auxiliary lattice to the reflection pair -/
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
variable {M : Type} [AddCommGroup M]
    (e : ((Fin 3 ⊕ Fin m) → Fin 2 → ZMod A.p) ≃+ M)
open Inversion Arithmetic.Principal
variable {k Y T : Type} [Field k] [AddCommGroup Y] [Module k Y] [Group T]
    {θ : OddTheta A.p k Y T M} {ρ : F.levelTwo (inclusion A.S) →* Y ≃ₗ[k] Y}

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
theorem reflected_pair (approx : C.fullAtPrime)
    (trace : IsogenyTrace E i (A.other F) ρ)
    (lift : ∀ g, Nonempty (θ.LiftOver (ρ g) (fun x => e
      (residueAction (S.matrix.mapMatrix (F.integralRep (inclusion A.S) g)) (e.symm x)))))
    (pair : ProductPairing θ e (Form.UnitPair.swap m))
    (deck : θ.Deck (kernel S.betaMatrix e) (trace.vector P₀))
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
  let a := MulEquiv.subgroupCongr levelEq
  have h : P₀.LatticeSign k₀ cv a i :=
    C.sign e P₀ k₀ approx trace lift pair deck dim (auxiliary_bound cv a bound)
  apply P₀.restrict_auxiliary_pair k₀ cv a i cp dense full ct eq d size plane h b inj coords
  · rw [hs]
    exact first
  rw [map_mul,shear,hs]
  exact second

end LatticeAction
end AuxiliaryOrder
end
end ACSP.Hermitian.Orders
