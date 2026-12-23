import ACSP.HurwitzProductProjection

/-! # Restriction to the congruence kernel followed by passage to a quotient

Only invariance of the characters killed by the quotient, and the
local action on the quotient, are needed here.
-/
namespace ACSP.Hurwitz.Arithmetic
open Quaternion
noncomputable section
open Words
open Sp FiniteModel FiniteModel.Blocks Inflation
variable {G : Type} [Group G]

open Sp.Parameter LevelSpace Levels Kernel CentralRestriction ACSP.Hurwitz.Integral Topology Filter
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
variable {p : ℕ} [Fact p.Prime] {N : Subgroup H}
    {R : Reduction N G} {C : CentralQuotient (ZMod p) G}
    {E B : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
    [Group B] [TopologicalSpace B] [T2Space B] {L : LinearLift R C}
    {A : CompactLevel L E}

namespace ProductProjection
variable (P : ProductProjection A B)

open LocalModel Picard Picard.Sim
variable {k : Type} [Field k] [CharP k 2] {W : Type} [AddCommGroup W] [Module k W]
    (σ : GroupSp (Fin 3) ℚ_[p] →* W ≃ₗ[k] W)
    (q : Kernel.V P.π.ker k →ₗ[k] W)

structure QuotientAction : Prop where
  inv : ∀ f, q f = 0 → ∀ a : E, onV E P.π.ker k a f = f
  equiv : ∀ (g : CompactSp p) (a : E), P.π a = (g,1) → ∀ f,
    q (onV E P.π.ker k a f) = σ (embed p g) (q f)

variable [N.Normal]

def restrictionMap : LevelSpace.Space k N →ₗ[k] W :=
  q.comp (A.toKernel P.kernel_le)

omit [T2Space B] in
theorem integral_equivariance (h : P.QuotientAction σ q)
    (g : CompactSp p) (f : LevelSpace.Space k N) :
    P.restrictionMap q (onLevel R k (C.π (reduce p g)) f) =
      σ (embed p g) (P.restrictionMap q f) := by
  obtain ⟨a,ha,hj⟩ := P.pure g
  rw [restrictionMap,LinearMap.comp_apply,A.restrict_action _ a _ hj,h.equiv _ _ ha]
  rfl

theorem restriction (odd : Odd p) (h : P.QuotientAction σ q) :
    Restriction C (onLevel R k) σ (P.restrictionMap q) := by
  constructor
  · intro f hf
    exact A.fixed_mod_invariants P.π P.kernel_le P.ct odd P.commutator_limit f (h.inv _ hf)
  · intro M m f
    obtain ⟨a,b⟩ := shear_compatible M m
    rw [← a,← b,P.integral_equivariance σ q h]
  intro f
  obtain ⟨a,b⟩ := exchange_compatible (p := p)
  rw [← a,← b,P.integral_equivariance σ q h]

theorem finite_comparison [IsAlgClosed k] [PerfectRing k 2] (odd : Odd p)
    (classes : TwoClasses p) (T : Formulas (ZMod p) k)
    (D : OddDivision.Parameters k p) (rank : RankBound D σ)
    (h : P.QuotientAction σ q) : Coordinates C T (other T) (onLevel R k) :=
  rank_comparison D C _ σ classes T rank (P.restriction σ q odd h)

end ProductProjection

end
end ACSP.Hurwitz.Arithmetic
