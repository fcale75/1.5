import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Tactic.Abel

/-! # Integration of locally additive increments on a simply connected group -/
namespace ACSP.Kernel
noncomputable section
open Topology Filter Set
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {A : Type} [AddCommGroup A] {U : Set G} {r : G → G → A}
  (op : IsOpen U) (one : (1 : G) ∈ U)
  (zero : ∀ x, r x x = 0)
  (add : ∀ i x y, i⁻¹*x ∈ U → x⁻¹*y ∈ U → r i y = r i x + r x y)

theorem transport_open (i : G) (op : IsOpen U) : IsOpen {x : G | i⁻¹*x ∈ U} :=
  op.preimage (continuous_const.mul continuous_id)

variable [TopologicalSpace A] [DiscreteTopology A]

def transportBundle (r : G → G → A) (op : IsOpen U) (one : (1 : G) ∈ U)
    (add : ∀ i x y, i⁻¹*x ∈ U → x⁻¹*y ∈ U → r i y = r i x + r x y) :
    FiberBundleCore G G A where
  baseSet i := {x | i⁻¹*x ∈ U}
  isOpen_baseSet i := transport_open i op
  indexAt := id
  mem_baseSet_at x := by simpa using one
  coordChange i j x v := v + r i x - r j x
  coordChange_self _ _ _ _ := add_sub_cancel_right _ _
  coordChange_comp _ _ _ _ _ _ := by abel
  continuousOn_coordChange i j := by
    rintro ⟨x,v⟩ ⟨⟨hi,hj⟩,_⟩
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.congr_of_eventuallyEq (continuousAt_snd.add_const (r i x) |>.sub_const (r j x))
    have h : x⁻¹*x ∈ U := by simpa using one
    have ct : ContinuousAt (@Prod.fst G A) (x,v) := continuous_fst.continuousAt
    filter_upwards [ct.preimage_mem_nhds
      ((transport_open x op).mem_nhds h)] with z hz
    rw [add _ x _ hi hz,add j x _ hj hz]
    abel

omit [TopologicalSpace A] [DiscreteTopology A] in
include op one zero add in
theorem transport_exists [SimplyConnectedSpace G] [LocallyPathConnectedSpace G] :
    ∃ f : G → A, f 1 = 0 ∧ ∀ x, ∀ᶠ y in 𝓝 x, f y = f x + r x y := by
  let : TopologicalSpace A := ⊥
  let : DiscreteTopology A := ⟨rfl⟩
  let Z := transportBundle r op one add
  have cov : IsCoveringMap Z.proj :=
    IsCoveringMap.mk Z.proj (fun _ => A) Z.localTriv (fun x => Z.mem_baseSet_at x)
  obtain ⟨s,⟨hs,ps⟩,_⟩ := cov.existsUnique_continuousMap_lifts (ContinuousMap.id G)
    1 ⟨1,(0:A)⟩ rfl
  have base (x : G) : (s x).1 = x := congrFun ps x
  let f : G → A := fun x => (s x).2
  refine ⟨f,congrArg (fun w : Z.TotalSpace => (w.2 : A)) hs,fun x => ?_⟩
  have hx : s x ∈ (Z.localTriv x).source := by
    change (s x).1 ∈ Z.baseSet x
    rw [base]
    exact Z.mem_baseSet_at x
  have ct : ContinuousAt (fun y => (Z.localTriv x (s y)).2) x :=
    ((Z.localTriv x).toOpenPartialHomeomorph.continuousAt hx).comp s.continuous.continuousAt |>.snd
  filter_upwards [ct.preimage_mem_nhds (isOpen_discrete _ |>.mem_nhds
    (Set.mem_singleton (Z.localTriv x (s x)).2))] with y hy
  change f y + r (s y).1 (s y).1 - r x (s y).1 =
    f x + r (s x).1 (s x).1 - r x (s x).1 at hy
  rw [base,base,zero,zero,add_zero,add_zero,sub_zero] at hy
  exact sub_eq_iff_eq_add.mp hy

end
end ACSP.Kernel
