import ACSP.TwoCharts
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! # Simple connectedness of the spheres occurring in quaternionic frames -/
namespace ACSP.TwoCharts
open Set Metric Module
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "S" => sphere (0 : E) 1

def pole_chart (n : ℕ) [Fact (finrank ℝ E = n + 1)] (p : S) :
    (↑({p}ᶜ : Set S)) ≃ₜ EuclideanSpace ℝ (Fin n) := by
  have e := (stereographic' n p).toHomeomorphSourceTarget
  rw [stereographic'_source,stereographic'_target] at e
  exact e.trans (Homeomorph.Set.univ _)

theorem overlap (n : ℕ) [Fact (finrank ℝ E = n + 1)] (big : 1 < n)
    (p q : S) (ne : q ≠ p) : IsPathConnected (({p}ᶜ : Set S) ∩ {q}ᶜ) := by
  have dim : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [← finrank_eq_rank,finrank_euclideanSpace_fin]
    exact_mod_cast big
  let e := pole_chart n p
  let x : (↑({p}ᶜ : Set S)) := ⟨q,ne⟩
  have h := e.isPathConnected_preimage.mpr
    (isPathConnected_compl_singleton_of_one_lt_rank dim (e x))
  have a := h.image continuous_subtype_val
  convert a using 1
  ext z
  constructor
  · rintro ⟨hz,hq⟩
    exact ⟨⟨z,hz⟩,fun eq => hq (congrArg Subtype.val (e.injective eq)),rfl⟩
  rintro ⟨w,hw,rfl⟩
  exact ⟨w.property,fun hz => hw (congrArg e (Subtype.ext hz))⟩

theorem sphere_simply_connected [Nontrivial E] (n : ℕ) (big : 1 < n)
    (dim : finrank ℝ E = n + 1) : SimplyConnectedSpace S := by
  have : Fact (finrank ℝ E = n + 1) := ⟨dim⟩
  obtain ⟨x,hx⟩ := NormedSpace.sphere_nonempty (x := (0:E)).mpr zero_le_one
  let p : S := ⟨x,hx⟩
  let q : S := ⟨-x,by simpa using hx⟩
  have ne : q ≠ p := by
    intro e
    have z : -x = x := congrArg Subtype.val e
    have sm : (2 : ℝ) • x = 0 := by rw [two_smul]; simpa only [z] using neg_add_cancel x
    exact ne_zero_of_mem_unit_sphere p ((smul_eq_zero.mp sm).resolve_left two_ne_zero)
  have chart (v : S) : IsSimplyConnected ({v}ᶜ : Set S) :=
    (pole_chart n v).toHomotopyEquiv.simplyConnectedSpace
  exact simply_connected isClosed_singleton.isOpen_compl isClosed_singleton.isOpen_compl
    (fun y => by by_cases h : y = p; · exact Or.inr (h ▸ ne.symm)
                 exact Or.inl h) (chart p) (chart q) (overlap n big p q ne)

end
end ACSP.TwoCharts
