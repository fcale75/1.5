import ACSP.RootContraction
import ACSP.NormalSubgroups
import Mathlib.Topology.MetricSpace.Ultra.Basic
import Mathlib.Topology.Piecewise

/-! # Weighted curves and generic conjugates of a torus

One only needs an algebraically generic factorization along each
conjugate of the torus. Two good parameters give any prescribed ratio.
-/
namespace ACSP.Detection
open Filter Topology IsUltrametricDist
noncomputable section
variable {G K : Type} [Group G] [TopologicalSpace G] [NontriviallyNormedField K]
    (τ : Kˣ →* G)

namespace WeightGroups

structure Curve (τ : Kˣ →* G) where
  x : K → G
  cont : Continuous x
  zero : x 0 = 1
  weight : ℤ
  scale : ∀ a (u : Kˣ), τ u * x a * (τ u)⁻¹ = x ((u:K)^weight * a)

def generated : Subgroup G :=
  Subgroup.closure (Set.range fun z : Curve τ × K => z.1.x z.2)

theorem on_curve (x : Curve τ) (a : K) : x.x a ∈ generated τ :=
  Subgroup.subset_closure ⟨(x,a),rfl⟩

theorem centralizes [IsUltrametricDist K] {g : G} (h : ∀ u, Commute (τ u) g) :
    g ∈ generated τ := by
  classical
  let S := Metric.ball (0:K) 1
  let x := S.piecewise (fun _ => (1:G)) (fun _ => g)
  have near : x 0 = 1 := by simp [x,S]
  have far : x 1 = g := by simp [x,S,Metric.mem_ball]
  have ct : Continuous x := by
    refine continuous_piecewise ?_ continuousOn_const continuousOn_const
    rw [(isClopen_ball (0:K) 1).frontier_eq]
    simp
  have eq (a : K) (u : Kˣ) : τ u * x a * (τ u)⁻¹ = x ((u:K)^(0:ℤ) * a) := by
    rw [zpow_zero,one_mul]
    by_cases ha : a ∈ S
    · simp [x,ha]
    simp only [x,Set.piecewise,ite_eq_right ha,(h u).eq,mul_inv_cancel_right]
  rw [← far]
  exact on_curve τ ⟨x,ct,near,0,eq⟩ 1

theorem core [Infinite Kˣ]
    (generic : ∀ g : G, ∀ᶠ u in (cofinite : Filter Kˣ), g * τ u * g⁻¹ ∈ generated τ)
    (t : Kˣ) : τ t ∈ (generated τ).normalCore := by
  intro g
  have tend : Tendsto (fun u => t*u) cofinite cofinite :=
    (show Function.Injective (fun u => t*u) from fun _ _ => mul_left_cancel).tendsto_cofinite
  obtain ⟨u,hu,htu⟩ := ((generic g).and (tend.eventually (generic g))).exists
  convert (generated τ).mul_mem htu ((generated τ).inv_mem hu) using 1
  rw [map_mul]
  group

theorem of_generic [Infinite Kˣ] [IsUltrametricDist K]
    (normal : CentralOrFull G)
    (generic : ∀ g : G, ∀ᶠ u in (cofinite : Filter Kˣ), g * τ u * g⁻¹ ∈ generated τ) :
    Nonempty (RootGroups τ) := by
  have gen : generated τ = ⊤ := by
    rcases normal (generated τ).normalCore inferInstance with z|full
    · apply top_unique
      intro g _
      exact centralizes τ (fun u => (Subgroup.mem_center_iff.mp (z (core τ generic u)) g).symm)
    exact top_unique (full ▸ (generated τ).normalCore_le)
  exact ⟨⟨Curve τ,Curve.x,Curve.cont,Curve.zero,Curve.weight,Curve.scale,gen⟩⟩

end WeightGroups
end
end ACSP.Detection
