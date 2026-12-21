import ACSP.TorusGeneration

/-!
# Split tori with an arbitrary set of active coordinates

On each chosen symplectic pair the eigenvalues are a and a⁻¹.
All other pairs are fixed. The result passes through any continuous
surjection, in particular a choice of local symplectic coordinates.
-/
namespace ACSP
open Matrix Filter Topology Detection
open scoped Matrix

theorem Detection.map_contracted {G H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] {t : G}
    (j : G →* H) (ct : Continuous j) (onto : Function.Surjective j)
    (gen : Subgroup.closure (contracted t) = ⊤) :
    Subgroup.closure (contracted (j t)) = ⊤ := by
  have le : Subgroup.closure (contracted t) ≤
      (Subgroup.closure (contracted (j t))).comap j := by
    apply (Subgroup.closure_le _).mpr
    intro g hg
    change j g ∈ Subgroup.closure _
    apply Subgroup.subset_closure
    intro U hU
    have near := ct.tendsto 1
    rw [map_one] at near
    obtain ⟨n,hn⟩ := hg _ (near hU)
    refine ⟨n,?_⟩
    change j (t^n * g * (t^n)⁻¹) ∈ U at hn
    rwa [map_mul,map_mul,map_inv,map_zpow] at hn
  rw [gen] at le
  apply top_unique
  intro h _
  obtain ⟨g,rfl⟩ := onto h
  exact le (Subgroup.mem_top g)

namespace Sp
variable {P I : Type*} [Field P] [Fintype I] [DecidableEq I]
    [TopologicalSpace P] [IsTopologicalRing P]

theorem diagonal_contraction {A : GL I P} {a : I → P} (diag : A.val = diagonal a)
    (powers : ∀ i, a i = 1 ∨ Tendsto (fun n : ℕ => a i ^ n) atTop (𝓝 0))
    (active : ∃ i, a i ≠ 1) : Subgroup.closure (contracted (levi A)) = ⊤ := by
  classical
  let d := fun i => if a i = 1 then (1:P) else 0
  have lim : Tendsto (fun n : ℕ => A.val^n) atTop (𝓝 (diagonal d)) := by
    have h : Tendsto (fun n : ℕ => a^n) atTop (𝓝 d) := by
      apply tendsto_pi_nhds.mpr
      intro i
      by_cases e : a i = 1
      · simp [d,e,tendsto_const_nhds]
      simpa [d,e] using (powers i).resolve_left e
    simp_rw [diag,diagonal_pow]
    exact (continuous_id.matrix_diagonal.tendsto d).comp h
  have fixed : A.val * diagonal d = diagonal d := by
    rw [diag,diagonal_mul_diagonal]
    apply congrArg diagonal
    funext i
    by_cases e : a i = 1 <;> simp [d,e]
  obtain ⟨i,ne⟩ := active
  have nx : (Pi.single i 1 : I → P) ≠ 0 := fun e => by simpa using congrFun e i
  apply contracted_generate (by rw [diag]; exact isSymm_diagonal a) lim fixed nx
  rw [diagonal_mulVec_single]
  simp [d,ne]

end Sp
end ACSP
