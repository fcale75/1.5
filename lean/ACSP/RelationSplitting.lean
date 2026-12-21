import ACSP.CocycleRelations
import ACSP.AutomaticSplitting

/-! # Balanced relations detect Borel classes on the symplectic group -/
namespace ACSP.Kernel
open scoped commutatorElement
noncomputable section
variable {G E : Type} [Group G] [Group E]

namespace Relations
open CircleExtension
variable [MeasurableSpace G]

def readings : localCocycles G →+ (relations G → Circle) where
  toFun b w := (evaluate b w.val.val).coord
  map_zero' := funext (boundary_word _ (AddSubgroup.zero_mem _))
  map_add' b c := funext fun w => coord_add b c w.val.val

def test (G : Type) [Group G] [MeasurableSpace G] :
    BorelKernel (1 : Unit →* G) →+ (relations G → Circle) :=
  QuotientAddGroup.lift (borelBoundaries _) readings (by
    intro b h
    exact AddMonoidHom.mem_ker.mpr (funext (boundary_word b h)))

theorem test_apply (b : localCocycles G) (w : relations G) :
    test G (QuotientAddGroup.mk' (borelBoundaries (1 : Unit →* G)) b) w =
      (evaluate b w.val.val).coord := rfl

/-- Surjectivity of the derived group downstairs lets us descend
the word evaluation as soon as its kernel acts trivially. -/
theorem section_of_zero [Group.IsPerfect G] (b : localCocycles G) (zero : readings b = 0) :
    ∃ σ : G →* CircleExtension b, ∀ x, proj (σ x) = x := by
  let f := (evaluate b).comp (derived G).subtype
  have sub : (projection G).ker ≤ f.ker := by
    intro w hw
    apply MonoidHom.mem_ker.mpr
    apply CircleExtension.ext
    · exact (base_word b w.val).trans (show value G w.val = 1 from hw)
    exact congrFun zero ⟨w,hw⟩
  let σ := (projection G).liftOfSurjective full ⟨f,sub⟩
  have eq (w : derived G) : σ (projection G w) = f w :=
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨_,sub⟩ _
  refine ⟨σ,fun x => ?_⟩
  obtain ⟨w,rfl⟩ := full x
  rw [eq]
  exact base_word b w.val

open Sp
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] [CharZero K]
    [TopologicalSpace K] [IsTopologicalRing K] [PolishSpace K]
    [MeasurableSpace (GroupSp I K)] [BorelSpace (GroupSp I K)]

theorem detects : Function.Injective (test (GroupSp I K)) := by
  have : Group.IsPerfect (GroupSp I K) := Sp.perfect
  apply (injective_iff_map_eq_zero _).mpr
  intro z
  obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective
    (borelBoundaries (1 : Unit →* GroupSp I K)) z
  change readings b = 0 → (↑b : BorelKernel (1 : Unit →* GroupSp I K)) = 0
  rw [QuotientAddGroup.eq_zero_iff,abstract_split_iff]
  exact section_of_zero b

end Relations

end
end ACSP.Kernel

