import ACSP.BlockClosure
import ACSP.LargerPlane

/-!
# A single auxiliary place for reduction to the plane

No places are prescribed. The same split factor therefore suffices
both to move the original character and to supply a contracting element.
-/
namespace ACSP.Hermitian.QuaternionModel.Place
open Sp Module Topology Matrix Detection Kernel Picard
open scoped Matrix
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section

variable {F D J : Type} [Field F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} [Fintype J] [DecidableEq J]
    {d : Fin 3 ⊕ J → Fˣ} {n : ℕ} [Fact n.Prime] (v : Place B ℚ_[n])
    {E G : Type} [Group E] [Group G] [TopologicalSpace E]
    [TopologicalSpace G] {p : E →* G} {j : (B.hermitian d).group →* E}
    (w : Factor (GroupSp (Fin 3 ⊕ J) ℚ_[n]) G)

theorem padic_dense [CharZero F] : DenseRange v.σ := by
  apply DenseRange.of_comp (g := fun x : ℚ => (x : F))
  simpa only [Function.comp_def,map_ratCast] using Padic.denseRange_ratCast n

theorem block_torus [CharZero D] (onto : Function.Surjective p)
    (ct : Continuous w.incl) (central : Centrality p.ker p w.incl.range)
    (atRat : ∀ g, w.proj (p (j g)) = v.splitMap d g) :
    let s := j (B.pointAt d (.inl 0))
    SplitReflection p w w s ∧ ∃ t : E, SplitTorus p w s t ∧
      p t ∈ (v.splitBlock d).range.map w.incl := by
  let s := j (B.pointAt d (.inl 0))
  have eq : w.proj (p s) = v.splitMap d (B.pointAt d (.inl 0)) := atRat _
  refine ⟨⟨central,central,?_,ct⟩,?_⟩
  · rw [eq]
    exact v.point_signs d _ (j := .inl 1) (by simp)
  let z := Units.mk0 (n : ℚ_[n]) (padic_nz n)
  let a : Fin 3 ⊕ J → ℚ_[n]ˣ := fun i => if i = .inl 1 then z else 1
  obtain ⟨t,ht⟩ := onto (w.incl (levi (gramMatrix a)))
  have comm : Commute (p t) (p s) := by
    rw [ht]
    apply w.commutes
    rw [eq,map_point]
    exact torus_commute _ _
  refine ⟨t,⟨comm,1,gramMatrix a,fun i => (a i).val,by simpa using ht,rfl,?_,.inl 1,?_⟩,
    _,v.torus_block d a (by intro k; simp [a]),ht.symm⟩
  · intro i
    by_cases h : i = .inl 1
    · subst i
      exact Or.inr (padic_lim n)
    exact Or.inl (by simp [a,h])
  intro h
  change (a (.inl 1)).val = 1 at h
  have small : ‖(a (.inl 1)).val‖ < 1 := Padic.norm_p_lt_one
  rw [h,norm_one] at small
  exact lt_irrefl _ small

end
end ACSP.Hermitian.QuaternionModel.Place
