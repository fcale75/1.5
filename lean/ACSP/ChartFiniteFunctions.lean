import ACSP.ChartRatios
import ACSP.ValuationChartSpan

namespace ACSP.Polarization.Finiteness
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem PointFrames
noncomputable section
set_option maxHeartbeats 1800000
variable {X : Scheme.{0}} {L H : X.Modules} {U V : X.Opens}
    {B : Type} [AddCommGroup B] {Q : PicardSystem X B} {a : B}

variable [AlgebraicGeometry.IsIntegral X] {ι : Type} {W : ι → X.Opens}

namespace LineCover
variable (D : LineCover H L ι) (o : ι)
attribute [local instance] LineCover.ne

variable {k : Type} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
    [Algebra k X.functionField]
    (hk : ∀ c : k, algebraMap k X.functionField c = (fieldMap p) c)

include hk in
theorem finite_functions [IsProper p] (i : ι) :
    ∃ s : Finset X.functionField, ∀ x : X.functionField,
      (∃ a : Γ(X,D.U i), X.germToFunctionField (D.U i) a = x) ↔
      x ∈ Submodule.span (Algebra.adjoin k (Set.range (fun j => D.u o j / D.u o i)))
        (s : Set X.functionField) := by
  apply chart_span hk (D.affine i)
  · rintro _ ⟨j,rfl⟩
    exact ⟨_,D.ratio_germ o i j⟩
  · intro x
    obtain ⟨j,m⟩ := D.cover x
    refine ⟨D.U j,D.ne j,m,D.ratio j i,?_,_,Set.mem_range_self j,?_⟩
    · rw [D.basic]
      exact fun h => h.2
    · rw [D.ratio_germ o]
      exact div_mul_div_cancel₀ (D.u_ne o j) |>.trans (div_self (D.u_ne o i))

def space (U : X.Opens) [Nonempty U] : Submodule k X.functionField :=
  LinearMap.range (Generic.linear D.frames o U hk)

theorem finite_sections [IsProper p] (i : ι) :
    ∃ (s : Finset X.functionField) (z : X.functionField), ∀ x, x ∈ D.space o hk (D.U i) ↔
      ∃ y ∈ Submodule.span (Algebra.adjoin k (Set.range (fun j => D.u o j / D.u o i)))
        (s : Set X.functionField), y * z = x := by
  obtain ⟨s,hs⟩ := D.finite_functions o hk i
  refine ⟨s,Generic.read D.frames o (D.U i) (D.e i),fun x => ?_⟩
  rw [space,Generic.range D.frames o hk (D.frame i)]
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨_,(hs _).mp ⟨b,rfl⟩,rfl⟩
  · rintro ⟨y,m,rfl⟩
    obtain ⟨b,rfl⟩ := (hs y).mpr m
    exact ⟨b,rfl⟩

end LineCover
end
end ACSP.Polarization.Finiteness
