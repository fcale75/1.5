import ACSP.ProductCosets
import ACSP.FullTowerVanishing

/-! # Singular cohomology of the full tower of double quotients -/
namespace ACSP.Picard.Sim.Ball
open Filter Topology
open scoped Classical
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime]
local notation "G" => GroupAt ℚ_[t] I

open Singular
namespace DoubleCosets
variable {Γ R D : Type} [Group Γ] [Group R] [TopologicalSpace D] [MulAction Γ D]
    {δ : Γ →* R} {τ : Γ →* GroupAt ℚ_[t] I} {U : Subgroup R}
    {V W L : LocalLevel t I} {a b c : GroupAt ℚ_[t] I}

theorem project_comp (h : V.allows W a) (j : L.allows V b) (p : L.allows W c)
    (e : b*a = c) :
    (project (δ := δ) (τ := τ) (U := U) (D := D) h).comp (project j) = project p := by
  apply ContinuousMap.ext
  intro y
  obtain ⟨r,g,d,rfl⟩ := point_rep y
  rw [ContinuousMap.comp_apply,project_point,project_point,project_point,mul_assoc,e]

theorem project_fix (h : V.allows V a) (ha : a ∈ V.group) :
    project (δ := δ) (τ := τ) (U := U) (D := D) h = ContinuousMap.id _ := by
  apply ContinuousMap.ext
  intro y
  obtain ⟨r,g,d,rfl⟩ := point_rep y
  rw [project_point,ContinuousMap.id_apply]
  have mem : ((1:R),a) ∈ U.prod V.group := ⟨U.one_mem,ha⟩
  have eq := QuotientGroup.mk_mul_of_mem (r,g) mem
  rw [Prod.mk_mul_mk,mul_one] at eq
  exact congrArg (fun z => Quotient.mk (MulAction.orbitRel Γ _) ((⟨z⟩ : Label δ τ U V),d)) eq

def cohomology (δ : Γ →* R) (τ : Γ →* G) (U : Subgroup R) (D k : Type)
    [TopologicalSpace D] [MulAction Γ D] [Field k] :
    LocalTower t I k (fun V => H1 (Space δ τ U D V) k) where
  pull h := pullback (project h) k
  fix := by
    intro V a h ha x
    rw [project_fix h ha]
    obtain ⟨z,rfl⟩ := (Singular.boundary (Space δ τ U D V) k).range.mkQ_surjective x
    rfl
  comp := by
    intro V W L a b c h j p e x
    rw [← project_comp h j p e]
    obtain ⟨z,rfl⟩ := (Singular.boundary (Space δ τ U D W) k).range.mkQ_surjective x
    rfl

end DoubleCosets

end
end ACSP.Picard.Sim.Ball
