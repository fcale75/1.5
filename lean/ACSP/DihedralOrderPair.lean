import ACSP.DihedralRowConstruction

/-! # The reflection pair from a maximal order acting on the elliptic curve -/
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
open scoped ProjectivePair.Cech ProjectivePair.Cech.FirstPull
open Arithmetic
attribute [local instance] Kernel.conjugation
variable {k Pic : Type} [Field k] [AddCommGroup Pic]
    [Fact r.Prime] [CharP k r] [IsAlgClosed k] [NeZero (2 : k)]
    {inv : ProjectivePair.Cech.AbelianInvariants k}
    (law : ProjectivePair.Cech.AbelianLaws inv)
    {PicE : Type} [AddCommGroup PicE]
    {Y : CurvePower k A.S (Fin 3 ⊕ Fin m)}
    {R : ProjectivePair.Cech.PicardSystem Y.E.left PicE}
    {a : PicE} (M : Y.OrderGeometry R a)
    (Q : ProjectivePair.Cech.PicardSystem Y.X.left Pic)
    (one : inv.dim Y.E = 1) (pr : inv.principal (X := Y.E) (R.rep a))
    (t : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Y.E) (two : t*t = 1)
    {s : ProjectivePair.Cech.Sections Y.E.hom (R.rep a) ⊤}
    (cut : ProjectivePair.Cech.SectionDivisor.CutsOut (L := R.rep a)
      s (ProjectivePair.Cech.identityPoint Y.E))
    (ht : t ≠ 1)
    [Group.FG (F.levelTwo (inclusion A.S))]
    (k₀ : Type) [Field k₀] [Finite k₀] [Algebra k₀ k] [Algebra.IsAlgebraic k₀ k]
variable {Γ B : Type} [Group Γ] [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [T2Space B] [TotallyDisconnectedSpace B] {δ : Γ →* B} {U : OpenSubgroup B}
    {j₀ : Γ →* H.group} {embed : B →* G} {L₀ L₁ S₀ : Subgroup Γ}

include k₀ law cut ht M Q one pr two in
set_option maxHeartbeats 2400000 in
theorem order_pair (approx : C.fullAtPrime)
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
  let J := M.data (inclusion A.S) Q law pr t two one cut
  exact translated_pair cv levelEq C _ law J cut ht k₀ approx perfect
    bound size full cp dense ct eq d plane first second

end LatticeAction
end AuxiliaryOrder
end
end ACSP.Hermitian.Orders
