import ACSP.FiniteCharacterOrbits
import ACSP.CentralAwayFixed

/-! # Finite actions in which the congruence kernel has abelian image

On dividing by the image of the kernel the action factors through the
adelic group. If this has no continuous finite quotient, the original
image is abelian. Density of the commutator subgroup finishes the proof.
-/
namespace ACSP.Arithmetic
open Topology Kernel
noncomputable section

variable {E G A : Type} [Group E] [Group G] [Group A] [Finite A]
    [TopologicalSpace E] [IsTopologicalGroup E] [TopologicalSpace G]
    (π : E →* G) (onto : Function.Surjective π) (op : IsOpenMap π)
    (trivial : ∀ {B : Type} [Group B] [Finite B] (f : G →* B),
      IsClosed (f.ker : Set G) → ∀ x, f x = 1)
    (perf : Dense (commutator E : Set E))

include onto op trivial perf in
theorem finite_action_descent (μ : E →* A) (openμ : IsOpen (μ.ker : Set E))
    (ab : ∀ x y : π.ker, μ x.val * μ y.val = μ y.val * μ x.val) (g : E) :
    μ g = 1 := by
  let S := π.ker.map μ.rangeRestrict
  have : S.Normal := (inferInstance : π.ker.Normal).map _ μ.rangeRestrict_surjective
  let q := (QuotientGroup.mk' S).comp μ.rangeRestrict
  have le : π.ker ≤ q.ker := fun x hx =>
    MonoidHom.mem_ker.mpr ((QuotientGroup.eq_one_iff _).mpr ⟨x,hx,rfl⟩)
  let ν := π.liftOfSurjective onto ⟨q,le⟩
  have eq (a : E) : ν (π a) = q a :=
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨q,le⟩ _
  have cl : IsClosed (ν.ker : Set G) := by
    rw [← isOpen_compl_iff]
    have e : (ν.ker : Set G)ᶜ = π '' (q.ker : Set E)ᶜ := by
      ext y
      obtain ⟨a,rfl⟩ := onto y
      constructor
      · exact fun h => ⟨a,fun m => h (MonoidHom.mem_ker.mpr
          ((eq a).trans (MonoidHom.mem_ker.mp m))),rfl⟩
      rintro ⟨b,h,hb⟩ m
      exact h (MonoidHom.mem_ker.mpr ((eq b).symm.trans (by rw [hb]; exact m)))
    have inc : μ.ker ≤ q.ker := by
      intro a ha
      have h : μ.rangeRestrict a = 1 := Subtype.ext (MonoidHom.mem_ker.mp ha)
      rw [MonoidHom.mem_ker,MonoidHom.comp_apply,h,map_one]
    rw [e]
    exact op _ (Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_of_mem_nhds _
      (Filter.mem_of_superset (openμ.mem_nhds μ.ker.one_mem) inc))).isOpen_compl
  have repr (x : E) : ∃ c : π.ker, μ c.val = μ x := by
    have h : μ.rangeRestrict x ∈ S :=
      (QuotientGroup.eq_one_iff _).mp ((eq x).symm.trans (trivial ν cl _))
    obtain ⟨a,ha,e⟩ := h
    exact ⟨⟨a,ha⟩,congrArg Subtype.val e⟩
  have sub : commutator E ≤ μ.ker := by
    rw [commutator_def]
    apply Subgroup.commutator_le.mpr
    intro x _ y _
    obtain ⟨a,ha⟩ := repr x
    obtain ⟨b,hb⟩ := repr y
    rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm,← ha,← hb]
    exact ab a b
  exact MonoidHom.mem_ker.mp (closure_minimal (show (commutator E : Set E) ⊆ μ.ker from sub)
    (Subgroup.isClosed_of_isOpen _ openμ) (perf g))

end
end ACSP.Arithmetic
