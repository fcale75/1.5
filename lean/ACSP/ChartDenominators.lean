import ACSP.ChartFiniteFunctions
import ACSP.LineExtensionAffine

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

theorem space_anti [Nonempty U] [Nonempty V] (h : V ≤ U) :
    D.space o hk U ≤ D.space o hk V := by
  rintro _ ⟨x,rfl⟩
  exact ⟨LocalFrameMap.res L h x,Generic.restrict D.frames o h x⟩

theorem space_mul [Nonempty U] (f : Γ(X,U)) (x : X.functionField) (hx : x ∈ D.space o hk U) :
    X.germToFunctionField U f * x ∈ D.space o hk U := by
  obtain ⟨s,rfl⟩ := hx
  exact ⟨f • s,Generic.smul D.frames o f s⟩

theorem space_clear [Nonempty U] [Nonempty V] (l : locallyFreeOne L) (aff : IsAffineOpen U)
    (f : Γ(X,U)) (eq : V = X.basicOpen f) (x : X.functionField) (hx : x ∈ D.space o hk V) :
    ∃ n : ℕ, (X.germToFunctionField U f)^n * x ∈ D.space o hk U := by
  subst V
  obtain ⟨s,rfl⟩ := hx
  have m : ((X.basicOpen f) : Set X).Nonempty :=
    Set.nonempty_coe_sort.mp (inferInstance : Nonempty (X.basicOpen f))
  obtain ⟨n,t,e⟩ := LineExtension.extend l aff.isCompact f m s
  refine ⟨n,t,?_⟩
  change Generic.read D.frames o U t = _ * Generic.read D.frames o _ s
  rw [← Generic.restrict D.frames o (X.basicOpen_le f),e,LineExtension.multiple,
    Generic.smul,map_pow,germ_res]

end LineCover
end
end ACSP.Polarization.Finiteness
