import ACSP.DiscreteTransport
import ACSP.LocalRectangle

/-! # Continuing a local splitting and checking the measurable group law -/
namespace ACSP.Kernel
noncomputable section
open Topology Filter Set
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [SimplyConnectedSpace G] [LocallyPathConnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]

omit [Group G] [IsTopologicalGroup G] [SimplyConnectedSpace G] [LocallyPathConnectedSpace G] in
theorem measurable_near {f : G → Circle}
    (h : ∀ x, ∃ g : G → Circle, Measurable g ∧ ∀ᶠ y in 𝓝 x, f y = g y) :
    Measurable f := by
  choose g mg eg using h
  choose V sub op mem using fun x => mem_nhds_iff.mp (eg x)
  obtain ⟨T,ct,eq⟩ := TopologicalSpace.isOpen_iUnion_countable V op
  intro S hs
  have e : f ⁻¹' S = ⋃ x ∈ T, V x ∩ g x ⁻¹' S := by
    ext y
    constructor
    · intro hy
      have m : y ∈ ⋃ x ∈ T, V x := eq.symm ▸ (mem_iUnion.mpr ⟨y,mem y⟩ : y ∈ ⋃ x, V x)
      obtain ⟨x,hx,xy⟩ := mem_iUnion₂.mp m
      have a : f y = g x y := sub x xy
      exact mem_iUnion₂.mpr ⟨x,hx,xy,show g x y ∈ S from a ▸ (show f y ∈ S from hy)⟩
    intro hy
    obtain ⟨x,_,xy,gy⟩ := mem_iUnion₂.mp hy
    have a : f y = g x y := sub x xy
    exact show f y ∈ S from a.symm ▸ (show g x y ∈ S from gy)
  rw [e]
  exact MeasurableSet.biUnion ct fun x _ => (op x).measurableSet.inter (mg x hs)

theorem continue_splitting {c : G × G → Circle} (m : Measurable c)
    (right : ∀ x, c (x,1) = 0)
    (coc : ∀ x y z, c (x,y) + c (x*y,z) = c (y,z) + c (x,y*z))
    {U : Set G} (op : IsOpen U) (one : (1:G) ∈ U)
    {t : G → Circle} (mt : Measurable t)
    (law : ∀ x ∈ U, ∀ y ∈ U, t x + t y - t (x*y) = c (x,y)) :
    ∃ f : G → Circle, Measurable f ∧ ∀ x y, c (x,y) = f x + f y - f (x*y) := by
  let r := fun i x : G => t (i⁻¹*x) - c (i,i⁻¹*x)
  have z : t 1 = 0 := by simpa [right] using law 1 one 1 one
  have zero (x : G) : r x x = 0 := by simp [r,right,z]
  have add (i x y : G) (hx : i⁻¹*x ∈ U) (hy : x⁻¹*y ∈ U) :
      r i y = r i x + r x y := by
    have e := law _ hx _ hy
    have d := coc i (i⁻¹*x) (x⁻¹*y)
    rw [mul_assoc, mul_inv_cancel_left] at e
    rw [mul_inv_cancel_left,mul_assoc,mul_inv_cancel_left,← e] at d
    unfold r
    rw [eq_sub_of_add_eq' d.symm]
    abel
  obtain ⟨f,hf,loc⟩ := transport_exists op one zero add
  refine ⟨f,measurable_near (fun x => ⟨fun y => f x + r x y,?_,loc x⟩),fun x y => ?_⟩
  · have a : Measurable (fun y => x⁻¹*y) := (continuous_const.mul continuous_id).measurable
    exact measurable_const.add ((mt.comp a).sub (m.comp (measurable_const.prodMk a)))
  let d := fun u => f (x*u) - f u + c (x,u)
  have lc : IsLocallyConstant d := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro u
    have ct : ContinuousAt (fun y => x*y) u := (continuous_const.mul continuous_id).continuousAt
    filter_upwards [loc u,ct.eventually (loc (x*u))] with v a b
    have h := coc x u (u⁻¹*v)
    rw [mul_inv_cancel_left] at h
    unfold d
    rw [a,b]
    unfold r
    rw [mul_inv_rev,mul_assoc,inv_mul_cancel_left,eq_sub_of_add_eq' h.symm]
    abel
  have e := lc.apply_eq_of_preconnectedSpace y 1
  unfold d at e
  rw [right,hf,mul_one,sub_zero,add_zero] at e
  rw [← e]
  abel

end
end ACSP.Kernel
