import ACSP.PowerLevels

/-! # Lifting finitely many independent classes to a common level -/
namespace ACSP.Levels.Chain
open Module
noncomputable section
variable {K E Γ k Y : Type} [Group K] [Group E] [Group Γ] [Field k]
    [TopologicalSpace K] [AddCommGroup Y] [Module k Y]
    (S : Chain K) (d : Γ →* E) (p : E →* K)

def toTower (k : Type) [Field k] (n : ℕ) :
    S.Classes d p k n →ₗ[k] S.Cohomology d p k :=
  Module.DirectLimit.of k ℕ (S.Classes d p k) (S.res d p k) n

theorem persistent (π : S.Cohomology d p k →ₗ[k] Y) (f : ℕ → S.Cohomology d p k)
    (li : LinearIndependent k (π ∘ f)) (r : ℕ) :
    ∃ n : ℕ, ∃ z : Fin r → S.Classes d p k n,
      (∀ i, S.toTower d p k n (z i) = f i) ∧
      ∀ m (h : n ≤ m),
        LinearIndependent k (fun i => π (S.toTower d p k m (S.res d p k n m h (z i)))) ∧
        LinearIndependent k (fun i => S.res d p k n m h (z i)) := by
  choose a y hy using fun i : Fin r => Module.DirectLimit.exists_of (f i)
  let n := Finset.univ.sup a
  have hn (i : Fin r) : a i ≤ n := Finset.le_sup (f := a) (Finset.mem_univ i)
  let z := fun i => S.res d p k (a i) n (hn i) (y i)
  have eq (i) : S.toTower d p k n (z i) = f i :=
    (Module.DirectLimit.of_f (hij := hn i)).trans (hy i)
  refine ⟨n,z,eq,fun m h => ?_⟩
  have e (i) : S.toTower d p k m (S.res d p k n m h (z i)) = f i :=
    (Module.DirectLimit.of_f (hij := h)).trans (eq i)
  have ind : LinearIndependent k (fun i => π (S.toTower d p k m (S.res d p k n m h (z i)))) := by
    simp only [e]
    exact li.comp (fun i : Fin r => i.val) Fin.val_injective
  exact ⟨ind,LinearIndependent.of_comp (π.comp (S.toTower d p k m)) ind⟩

end
end ACSP.Levels.Chain

