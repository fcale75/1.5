import ACSP.SymbolOrder
import ACSP.SymplecticMetaplectic

/-! # Reduction of the local metaplectic bound to an algebraic splitting -/
namespace ACSP.Sp.RankOne
open Picard Picard.Sim IsLocalRing Kernel
noncomputable section
variable {p : ℕ} [Fact p.Prime]

open Kernel.CircleExtension TopologicalSpace
variable {I : Type} [Fintype I] [DecidableEq I] (i : I)

section
variable {K : Type} [Field K] [CharZero K] [MeasurableSpace (GroupSp I K)]
local notation "H" => GroupSp I K

theorem torus_mul_iff (c : localCocycles (H)) (a b : Kˣ) :
    T i c a * T i c b = T i c (a*b) ↔
      symbol i (QuotientAddGroup.mk' (borelBoundaries (1 : Unit →* H)) c) a b = 0 := by
  rw [symbol_word,← mul_inv_eq_one]
  refine ⟨fun e => by rw [e]; rfl,fun e => ?_⟩
  apply CircleExtension.ext _ e
  change proj (T i c a * T i c b * (T i c (a*b))⁻¹) = 1
  rw [map_mul,map_mul,map_inv,proj_t,proj_t,proj_t,h_mul,mul_inv_cancel]

def PlaneSplitting (K : Type) [Field K] [CharZero K] [MeasurableSpace (GroupSp I K)] : Prop :=
  ∀ c : localCocycles (GroupSp I K), (∀ a b, T i c a * T i c b = T i c (a*b)) →
    ∃ σ : GroupSp I K →* CircleExtension c, ∀ x, proj (σ x) = x

theorem detects_iff [TopologicalSpace K] [IsTopologicalRing K] [PolishSpace K]
    [BorelSpace (GroupSp I K)] :
    Function.Injective (symbol (K := K) i) ↔ PlaneSplitting i K := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro f c e
    rw [← abstract_split_iff,← QuotientAddGroup.eq_zero_iff]
    apply f
    exact funext fun a => funext fun b => (torus_mul_iff i c a b).mp (e a b)
  intro h z
  obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective (borelBoundaries (1 : Unit →* H)) z
  intro e
  change (↑c : BorelKernel (1 : Unit →* H)) = 0
  rw [QuotientAddGroup.eq_zero_iff,abstract_split_iff]
  exact h c (fun a b => (torus_mul_iff i c a b).mpr (congrFun (congrFun e a) b))
end

open Arithmetic.FiniteIsometries

theorem bound_of_splitting
    (split : ∀ (p : ℕ) [Fact p.Prime], 2 < p →
      let _ : MeasurableSpace (GroupSp I ℚ_[p]) := borel _
      PlaneSplitting i ℚ_[p]) : SymplecticBound I := by
  refine ⟨2,fun p _ hp => ?_⟩
  let : MeasurableSpace (GroupSp I ℚ_[p]) := borel _
  have : BorelSpace (GroupSp I ℚ_[p]) := ⟨rfl⟩
  exact local_order_of_injective i hp.ne' ((detects_iff i).mpr (split p hp))

end
end ACSP.Sp.RankOne

