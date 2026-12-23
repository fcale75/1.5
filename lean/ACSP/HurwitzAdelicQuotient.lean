import ACSP.HurwitzAdelicKernel

/-! # The quotient action is the local action on global characters modulo invariants -/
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
    {B : Type}
    [Group B] [TopologicalSpace B] [T2Space B] {L : LinearLift R C}


open ACSP.Arithmetic Detection
variable {S Y : Type} [Group S] [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
    [T2Space Y] [TotallyDisconnectedSpace Y] {ρ : S →* Y} {U : OpenSubgroup Y}
local notation "Λ" => ACSP.Arithmetic.lattice ρ U
local notation "pr₀" => ACSP.Arithmetic.p ρ U

namespace AdelicLevel
variable (M : AdelicLevel L ρ U B)
local notation "E₀" => ACSP.Arithmetic.level ρ U
local notation "K₀" => MonoidHom.ker (ACSP.Arithmetic.p ρ U)
local notation "T₀" => GroupOf ρ U
variable {k : Type} [Field k]

include M in
omit [T2Space B] [TotallyDisconnectedSpace Y] in
theorem onto : Function.Surjective pr₀ := (properties ρ U M.cp M.dense).1

def localAction (k : Type) [Field k] :
    GroupSp (Fin 3) ℚ_[p] →* Kernel.X T₀ K₀ k ≃ₗ[k] Kernel.X T₀ K₀ k :=
  (Kernel.adelic k M.onto (ker_inner pr₀)).comp M.place.incl

def toQuotient (k : Type) [Field k] : Kernel.V M.projection.π.ker k →ₗ[k] Kernel.X T₀ K₀ k :=
  (invariants T₀ K₀ k).mkQ.comp M.transfer

set_option maxHeartbeats 800000 in
omit [T2Space B] in
theorem quotient_action (k : Type) [Field k] :
    M.projection.QuotientAction (M.localAction k) (M.toQuotient k) := by
  constructor
  · intro f hf a
    have inv : M.transfer f ∈ invariants T₀ K₀ k :=
      (Submodule.Quotient.mk_eq_zero _).mp hf
    apply M.transfer_injective
    rw [M.transfer_action,inv a.val]
  intro g a ha f
  have e : pr₀ a.val = M.place.incl (embed p g) := M.pure (toOpen ρ U a) g ha
  change (invariants T₀ K₀ k).mkQ (M.transfer _) =
    Kernel.adelic k M.onto (ker_inner pr₀) (M.place.incl (embed p g))
      ((invariants T₀ K₀ k).mkQ (M.transfer f))
  rw [M.transfer_action,← e,adelic_apply,onX_apply]

end AdelicLevel

end
end ACSP.Hurwitz.Arithmetic
