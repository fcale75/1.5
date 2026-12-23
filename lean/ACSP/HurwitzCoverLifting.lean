import ACSP.HurwitzOpenCover

/-!
# A section of the covering gives the required vertex values

Lift the identity of a simply connected base. In a connected open
set the index of the lift is constant. On each overlap these two
constants differ by the label of the edge.
-/
namespace ACSP.Hurwitz.Complex
noncomputable section
variable {V X P : Type} [Group P] [TopologicalSpace X] {E : V → V → Prop}

namespace OpenCover
variable (C : OpenCover E X) {f : V → V → P}

section
variable [TopologicalSpace P] [DiscreteTopology P]

omit [Group P] in
theorem chart_constants (Z : FiberBundleCore V X P)
    (connected : ∀ i, IsConnected (Z.baseSet i))
    (s : C(X,Z.TotalSpace)) (hs : ∀ x, (s x).proj = x) :
    ∃ F : V → P, ∀ i j x, x ∈ Z.baseSet i → x ∈ Z.baseSet j →
      Z.coordChange i j x (F i) = F j := by
  let value := fun i x => (Z.localTriv i (s x)).2
  have cont (i) : ContinuousOn (value i) (Z.baseSet i) := by
    apply ContinuousOn.snd
    apply (Z.localTriv i).continuousOn.comp s.continuous.continuousOn
    intro x hx
    change (s x).proj ∈ Z.baseSet i
    rwa [hs]
  let y := fun i => (connected i).nonempty.choose
  have eq (i x) (h : x ∈ Z.baseSet i) : value i (y i) = value i x :=
    (connected i).isPreconnected.constant (cont i) (connected i).nonempty.choose_spec h
  refine ⟨fun i => value i (y i),?_⟩
  intro i j x hi hj
  change Z.coordChange i j x (value i (y i)) = value j (y j)
  rw [eq i x hi,eq j x hj]
  simp only [value,Z.localTriv_apply]
  have h : (s x).proj ∈ Z.baseSet (Z.indexAt (s x).proj) ∩ Z.baseSet i ∩ Z.baseSet j := by
    rw [hs]; exact ⟨⟨Z.mem_baseSet_at _,hi⟩,hj⟩
  have k := Z.coordChange_comp _ i j (s x).proj h (s x).snd
  exact (congrArg (fun y => Z.coordChange i j y
    (Z.coordChange (Z.indexAt (s x).proj) i (s x).proj (s x).snd)) (hs x).symm).trans k

variable [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]

theorem exists_section (Z : FiberBundleCore V X P) :
    ∃ s : C(X,Z.TotalSpace), ∀ x, (s x).proj = x := by
  let x := Classical.arbitrary X
  have cov : IsCoveringMap Z.proj := FiberBundle.isCoveringMap (F := P) (E := Z.Fiber)
  obtain ⟨s,⟨_,hs⟩,_⟩ := cov.existsUnique_continuousMap_lifts
    (ContinuousMap.id X) x ⟨x,(1:P)⟩ rfl
  exact ⟨s,fun y => congrFun hs y⟩

include C in
theorem labels (h : Flat E f) : ∃ F : V → P, ∀ i j, E i j → f i j = (F i)⁻¹ * F j := by
  let Z := C.bundle h
  obtain ⟨s,hs⟩ := exists_section Z
  obtain ⟨F,hF⟩ := chart_constants Z C.connected s hs
  refine ⟨F,?_⟩
  intro i j hij
  obtain ⟨ne,x,a,b⟩ := (C.edges i j).mp hij
  have e : F i * transition f i j = F j := hF i j x a b
  rw [different ne] at e
  rw [← e,inv_mul_cancel_left]

end

include C in
theorem trivializes [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] (P : Type)
    [Group P] : Trivializes E P := by
  let _ : TopologicalSpace P := ⊥
  let _ : DiscreteTopology P := discreteTopology_bot P
  exact fun _ h => C.labels h

end OpenCover
end
end ACSP.Hurwitz.Complex
