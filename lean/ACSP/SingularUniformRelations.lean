import ACSP.SingularCoefficients
import ACSP.CompactAnnihilator

/-! # Extending a relation of pullbacks without finite-dimensionality of H¹

For each path in the target of pullback only finitely many numbers need
to be tested. No single finite field of definition for a class is required.
-/
namespace ACSP.Picard.Singular
open scoped unitInterval
noncomputable section
variable {X Y J : Type} [TopologicalSpace X] [TopologicalSpace Y] [Fintype J]
    (F k : Type) [Field F] [Field k] [Algebra F k]

theorem cocycles_compact [Finite F] [TopologicalSpace F] [DiscreteTopology F] :
    CompactSpace (cocycles Y F) := by
  have cl : IsClosed (cocycles Y F : Set (C(I,Y) → F)) := by
    change IsClosed {w : C(I,Y) → F | ∀ s : C(triangle,Y),
      w (s.comp e₀₁) + w (s.comp e₁₂) = w (s.comp e₀₂)}
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro s
    apply isClosed_eq <;> fun_prop
  exact isCompact_iff_compactSpace.mp cl.isCompact

theorem finite_test (c y : J → k)
    (h : ∀ φ : k →ₗ[F] F, ∑ i, c i * algebraMap F k (φ (y i)) = 0) :
    ∑ i, c i * y i = 0 := by
  classical
  let b := Module.Free.chooseBasis F k
  let T := Finset.univ.biUnion fun i => (b.repr (y i)).support
  have expr (i : J) : y i = ∑ j ∈ T, algebraMap F k (b.coord j (y i)) * b j := by
    have le : (b.repr (y i)).support ⊆ T :=
      Finset.subset_biUnion_of_mem (fun l => (b.repr (y l)).support) (Finset.mem_univ i)
    have eq := b.linearCombination_repr (y i)
    rw [Finsupp.linearCombination_apply,Finsupp.sum_of_support_subset _ le _ (by simp)] at eq
    simpa only [Module.Basis.coord_apply,Algebra.smul_def] using eq.symm
  conv_lhs => arg 2; ext i; rw [expr i]
  simp_rw [Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  rw [← Finset.sum_mul,h (b.coord j),zero_mul]

variable (g : J → C(X,Y)) (c : J → k)

def changeCycle (Y : Type) [TopologicalSpace Y] : cocycles Y F →+ H1 Y k :=
  ((extendClass k F Y).comp (boundary Y F).range.mkQ).toAddMonoidHom

theorem pull_period (u : C(X,Y)) (p : C(I,X)) (w : cocycles Y F) :
    period k p (pullback u k (changeCycle F k Y w)) =
      algebraMap F k (w.val (u.comp p) -
        (w.val (u.comp (spoke (p 1))) - w.val (u.comp (spoke (p 0))))) := by
  change algebraMap F k _ - (algebraMap F k _ - algebraMap F k _) = _
  rw [map_sub,map_sub]

theorem closed_relation [TopologicalSpace F] [DiscreteTopology F] :
    IsClosed {w : cocycles Y F | ∑ i, c i • pullback (g i) k (changeCycle F k Y w) = 0} := by
  let _ : TopologicalSpace k := ⊥
  have : DiscreteTopology k := discreteTopology_bot k
  have eq (x : H1 X k) : x = 0 ↔ ∀ p, period k p x = 0 :=
    ⟨by rintro rfl p; exact map_zero _,periods_detect k x⟩
  simp only [eq,Set.ofPred_forall,map_sum,map_smul,pull_period]
  apply isClosed_iInter
  intro p
  apply isClosed_eq _ continuous_const
  apply continuous_finsetSum
  intro i _
  have ct (r : C(I,Y)) : Continuous (fun a : cocycles Y F => a.val r) :=
    (continuous_apply r).comp continuous_subtype_val
  exact (continuous_of_discreteTopology (f := fun z : F => c i • algebraMap F k z)).comp
    ((ct ((g i).comp p)).sub ((ct ((g i).comp (spoke (p 1)))).sub
      (ct ((g i).comp (spoke (p 0))))))

theorem extend_relation
    (h : ∀ w : cocycles Y F, ∑ i, c i • pullback (g i) k (changeCycle F k Y w) = 0)
    (x : H1 Y k) : ∑ i, c i • pullback (g i) k x = 0 := by
  obtain ⟨w,rfl⟩ := (boundary Y k).range.mkQ_surjective x
  apply periods_detect k
  intro p
  simp only [map_sum,map_smul,smul_eq_mul]
  apply finite_test F k
  intro φ
  let u : cocycles Y F := ⟨fun r => φ (w.val r),fun s => by rw [← map_add,w.property]⟩
  have e := congrArg (period k p) (h u)
  simp only [map_sum,map_smul,smul_eq_mul,pull_period,map_zero] at e
  have step (i : J) : φ (period k p (pullback (g i) k ((boundary Y k).range.mkQ w))) =
      u.val ((g i).comp p) -
        (u.val ((g i).comp (spoke (p 1))) - u.val ((g i).comp (spoke (p 0)))) := by
    change φ (_ - (_ - _)) = _
    rw [map_sub,map_sub]
    rfl
  simp only [step]
  exact e

end
end ACSP.Picard.Singular
