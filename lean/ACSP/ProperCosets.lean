import ACSP.FreeQuotients
import ACSP.ProperLabels
import ACSP.SimilitudeOrders

/-!
# Reducing proper discontinuity to the integral stabilizer

The labels are arbitrary independent cosets away from t and at t.
For proper discontinuity it suffices to test a single stabilizer,
even if its orbit is only one of many.
-/
namespace ACSP.Picard.Sim.Cosets
open Transport Ball
noncomputable section

variable {I T B D : Type} [Group T] [TopologicalSpace T] [IsTopologicalGroup T] [Group B]
    {t : ℕ} [Fact t.Prime] [Finite I] {Γ : Subgroup B} [TopologicalSpace D] [MulAction Γ D]
    [ContinuousConstSMul Γ D] {δ : Γ →* T} {r : B →* GroupAt ℚ_[t] I} {K U : Subgroup T}
local notation "G" => GroupAt ℚ_[t] I

theorem proper {q : ℕ} (cp : IsCompact (K : Set T)) (op : IsOpen (U : Set T))
    (h : FiniteAt (δ.prod (r.comp Γ.subtype)) (U.prod (fullLevel t I q)) D) :
    let _ : MulAction Γ (T ⧸ K) := left δ K
    ProperlyDiscontinuousSMul Γ (Copies (r.comp Γ.subtype) (T ⧸ K) D 0) := by
  intro act
  apply h.proper (op.prod (full_open _))
  intro x y
  obtain ⟨S,s,u⟩ := coset_bound K cp x.away y.away
  have hc : IsCompact (fullLevel t I 0 : Set G) :=
    isCompact_iff_compactSpace.mpr (full_compact _)
  obtain ⟨V,v,w⟩ := coset_bound _ hc x.localCoset y.localCoset
  refine ⟨S ×ˢ V,s.prod v,?_⟩
  intro γ e
  exact ⟨u _ (congrArg Labels.away e),w _ (congrArg Labels.localCoset e)⟩

end
end ACSP.Picard.Sim.Cosets
