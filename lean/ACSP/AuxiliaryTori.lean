import ACSP.PlaneReflection
import ACSP.SplitTopology

/-!
# Constructing both elements in the covering group

Lift the two local diagonal matrices at v. Their commutation with
the point reflection is required only after projection. The first
factor w is used only to test noncentrality of the same reflection.
-/
namespace ACSP
open Matrix Sp Topology Filter Kernel Hermitian.QuaternionModel
open scoped Matrix
noncomputable section

namespace Sp
variable {I P : Type*} [Field P] [Fintype I] [DecidableEq I]
def specialLevi (I P : Type*) [Field P] [Fintype I] [DecidableEq I] :
    SpecialLinearGroup I P →* GroupSp I P := levi.comp SpecialLinearGroup.toGL

theorem embedding_specialLevi [TopologicalSpace P] [IsTopologicalRing P] :
    IsEmbedding (specialLevi I P) := by
  have a : Continuous (fun X : SpecialLinearGroup I P => X.val) := continuous_subtype_val
  have c : Continuous (specialLevi I P) := by
    apply continuous_induced_rng.mpr
    exact a.matrix_fromBlocks continuous_const continuous_const
      (a.comp continuous_inv).matrix_transpose
  have r : Continuous (fun g : GroupSp I P => g.val.toBlocks₁₁) :=
    continuous_matrix fun i j => (show Continuous (fun g : GroupSp I P => g.val) from continuous_subtype_val).matrix_elem (Sum.inl i) (Sum.inl j)
  apply IsEmbedding.of_comp c r
  exact IsEmbedding.subtypeVal

end Sp
namespace Detection
variable {L G E : Type*} [Group L] [Group G] [Group E]

theorem Factor.commutes (v : Factor L G) (g : G) (x : L) (h : Commute x (v.proj g)) :
    Commute (v.incl x) g := by
  have e := v.conjugates g (v.image x)
  change g * v.incl x = v.incl (v.proj g) * v.incl x * (v.incl (v.proj g))⁻¹ * g at e
  rw [← map_mul,← h.eq,map_mul,mul_inv_cancel_right] at e
  exact e.symm

variable {P Q : Type*} [Field P] [Field Q] [TopologicalSpace Q]
    [TopologicalSpace G] {p : E →* G} {s : E}
    {w : Factor (GroupSp (Fin 3) P) G} {v : Factor (GroupSp (Fin 3) Q) G}

attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous

theorem reflection_at [TopologicalSpace E] [IsTopologicalGroup E] (cw : Centrality p.ker p w.incl.range)
    (cv : Centrality p.ker p v.incl.range) (ct : Continuous v.incl)
    (eq : w.proj (p s) = twoSigns P) : SplitReflection p w v s :=
  ⟨cw,cv,by rw [eq]; exact twoSigns_vectors P,ct⟩

omit [TopologicalSpace G] in
theorem auxiliary_tori (onto : Function.Surjective p) (eq : v.proj (p s) = twoSigns Q)
    (r : Qˣ) (ne : r.val ≠ 1) (lim : Tendsto (fun n : ℕ => r.val^n) atTop (𝓝 0)) :
    ∃ t u : E, SplitTorus p v s t ∧ SplitTorus p v s u ∧
      p t = v.incl (levi (gramMatrix ![1,r,1])) ∧
      p u ∈ (v.incl.comp (specialLevi (Fin 3) Q)).range := by
  obtain ⟨t,ht⟩ := onto (v.incl (levi (gramMatrix ![1,r,1])))
  obtain ⟨u,hu⟩ := onto (v.incl (levi (SpecialLinearGroup.toGL (positivePair r))))
  have h (a : Fin 3 → Qˣ) : Commute (v.incl (levi (gramMatrix a))) (p s) :=
    v.commutes _ _ (by rw [eq]; exact torus_commute _ _)
  refine ⟨t,u,coordinate_torus r ne lim ?_ ht,unitary_torus r ne lim ?_ hu,
    ht,positivePair r,hu.symm⟩
  · rw [ht]; exact h _
  · have e : SpecialLinearGroup.toGL (positivePair r) = gramMatrix ![1,r,r⁻¹] := Units.ext rfl
    rw [hu,e]; exact h _

end Detection
end
end ACSP
