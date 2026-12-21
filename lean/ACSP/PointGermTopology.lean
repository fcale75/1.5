import ACSP.PointGermLocal

/-! # The topology induced on the rational points -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ACSP.Arithmetic.HamiltonSplit
noncomputable section
variable {k P : Type} [Field k] {X : Scheme.{0}} {U V : X.Opens}
    {p : X ⟶ Spec (CommRingCat.of k)} {r : P → (Spec (CommRingCat.of k) ⟶ X)}
    {L : X.Modules}
set_option maxHeartbeats 1200000
open LocalFrameMap RationalValue

namespace PointGerm
variable (r : P → (Spec (CommRingCat.of k) ⟶ X))

abbrev top : TopologicalSpace P := TopologicalSpace.induced (fun y => origin (r y)) inferInstance

theorem preirreducible [PreirreducibleSpace X] [JacobsonSpace X]
    (cover : ∀ z : X, IsClosed ({z} : Set X) → ∃ x, origin (r x) = z) :
    @PreirreducibleSpace P (top r) := by
  let _ := top r
  apply PreirreducibleSpace.of_forall_nonempty_inter
  rintro U V ⟨A,hA,rfl⟩ ⟨B,hB,rfl⟩ ⟨x,hx⟩ ⟨y,hy⟩
  have ne := (hA.dense ⟨origin (r x),hx⟩).inter_open_nonempty B hB ⟨origin (r y),hy⟩
  obtain ⟨z,hz,cl⟩ := nonempty_inter_closedPoints ne (hB.inter hA).isLocallyClosed
  obtain ⟨t,rfl⟩ := cover z cl
  exact ⟨t,hz.2,hz.1⟩

theorem continuous_lift (t : P → P) (j : X ⟶ X) (hj : ∀ y, r y ≫ j = r (t y)) :
    @Continuous P P (top r) (top r) t := by
  let _ := top r
  let z : P → X := fun y => origin (r y)
  have e : z ∘ t = j.base ∘ z := by
    funext y
    change origin (r (t y)) = origin (r y ≫ j)
    rw [hj]
  apply continuous_induced_rng.mpr
  rw [e]
  exact j.continuous.comp continuous_induced_dom

theorem nonzero {x : P} {f : P → k} (hf : Regular r x f) (hx : f x ≠ 0) :
    {y | f y ≠ 0} ∈ @nhds P (top r) x := by
  let _ := top r
  obtain ⟨W,hw,a,h⟩ := hf
  let z : P → X := fun y => origin (r y)
  have op : IsOpen (z ⁻¹' (X.basicOpen a : Set X)) :=
    (X.basicOpen a).isOpen.preimage (show Continuous z from continuous_induced_dom)
  have mem : z x ∈ X.basicOpen a := by
    by_contra bad
    exact hx ((h x hw).symm.trans ((RationalValue.basic (r x) hw a).mp bad))
  apply Filter.mem_of_superset (op.mem_nhds (show x ∈ z ⁻¹' (X.basicOpen a : Set X) from mem))
  intro y hy e
  have m : origin (r y) ∈ W := X.basicOpen_le a hy
  exact (RationalValue.basic (r y) m a).mpr ((h y m).trans e) hy

end PointGerm
end
end ACSP.Inversion.ProjectivePair.Cech
