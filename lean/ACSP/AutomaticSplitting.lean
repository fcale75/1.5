import ACSP.BorelShears
import ACSP.LocalMetaplectic

/-! # Every abstract splitting of a measurable symplectic extension is measurable -/
namespace ACSP.Sp
open Matrix Kernel Kernel.CircleExtension
open scoped Matrix commutatorElement
noncomputable section
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]

open TopologicalSpace
variable [CharZero K] [TopologicalSpace K] [IsTopologicalRing K] [PolishSpace K]
    [MeasurableSpace (GroupSp I K)] [BorelSpace (GroupSp I K)]
local notation "H" => GroupSp I K
local notation "V" => symmetricSpace I K

theorem measurable_splitting {E : Type} [Group E] [MeasurableSpace E]
    [MeasurableMul₂ E] [MeasurableInv E]
    {p : E →* H} (cen : p.ker ≤ Subgroup.center E)
    {s : H → E} (sec : ∀ g, p (s g) = g) (ms : Measurable s)
    (σ : H →* E) (right : ∀ g, p (σ g) = g) : Measurable σ := by
  let : MeasurableSpace (V) := borel (V)
  have : BorelSpace (V) := ⟨rfl⟩
  apply measurable_of_shears
  let d := levi (twiceMatrix I K)
  have eq : Dilation.lift K upperShear d s = σ ∘ upperShear :=
    funext (Dilation.unique K cen sec (right d) (σ ∘ upperShear)
      (fun x => right _) (Dilation.of_section σ upperShear_dilation))
  rw [← eq]
  exact Dilation.measurable K ms upperShear_continuous.measurable
    (continuous_const.smul continuous_id).measurable d

theorem abstract_split_iff (b : localCocycles (H)) :
    b ∈ borelBoundaries (1 : Unit →* H) ↔
      ∃ σ : H →* CircleExtension b, ∀ x, proj (σ x) = x := by
  rw [split_iff]
  have : IsTopologicalGroup H := symplectic_topology
  have : SecondCountableTopology H := symplectic_second
  exact ⟨fun ⟨σ,_,h⟩ => ⟨σ,h⟩,fun ⟨σ,h⟩ =>
    ⟨σ,measurable_splitting (central b) (projects b) (measurable_section b) σ h,h⟩⟩

theorem measurable_primitive (b : localCocycles (H)) (t : H → Kernel.Circle)
    (eq : ∀ x y, b.val (x,y) = t x + t y - t (x*y)) : Measurable t := by
  have : IsTopologicalGroup H := symplectic_topology
  have : SecondCountableTopology H := symplectic_second
  let σ := MonoidHom.mk' (fun x => (⟨x,t x⟩ : CircleExtension b)) (by
    intro x y
    refine CircleExtension.ext rfl ?_
    change t (x*y) = t x + t y - b.val (x,y)
    rw [eq,sub_sub_cancel])
  have h := measurable_splitting (central b) (projects b) (measurable_section b) σ (fun _ => rfl)
  exact measurable_coord.comp h

end
end ACSP.Sp

