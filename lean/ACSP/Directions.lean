import ACSP.RationalIsometry

/-!
# Prescribing an open set of directions

Give the rational algebra and the rational space the topology at the
chosen finite set of places. Every neighborhood of the identity meets
the required open set of matrices. Passing to the adeles only uses that
projection to these places is open and continuous.
-/
namespace ACSP.Hermitian.Form
open Filter Topology

variable {D V : Type*} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module D V]
    (H : Form D V)

def matrix (g : H.group) : V → V := g.val

def directions (e : V) (U : Set V) : Set (V → V) :=
  {f | ∃ b : D, b ≠ 0 ∧ b • H.perp e (f e) ∈ U}

variable {H} [TopologicalSpace D] [TopologicalSpace V] [IsTopologicalRing D]
    [IsTopologicalAddGroup V] [ContinuousSMul D V]
    (ct : Continuous (fun z : V × V => H.h z.1 z.2))

include ct in
theorem open_directions (e : V) {U : Set V} (op : IsOpen U) :
    IsOpen (H.directions e U) := by
  have cp : Continuous (fun x => H.perp e x) :=
    continuous_id.sub (((ct.comp (continuous_id.prodMk continuous_const)).mul
      continuous_const).smul continuous_const)
  rw [isOpen_iff_forall_mem_open]
  rintro f ⟨b,hb,h⟩
  have c : Continuous (fun g : V → V => b • H.perp e (g e)) :=
    continuous_const.smul (cp.comp (continuous_apply e))
  exact ⟨_,fun _ hg => ⟨b,hb,hg⟩,op.preimage c,h⟩

variable [CharZero D] [ContinuousInv₀ D] [T1Space D] [NeBot (𝓝[≠] (0:D))]
    {e u : V}

omit [NeBot (𝓝[≠] (0:D))] in
include ct in
theorem reflections_near (he : H.h e e ≠ 0) (u : V)
    {W : Set (V → V)} (near : W ∈ 𝓝 id) :
    ∀ᶠ r in 𝓝 (0:D), ∃ nw : H.h (e+r • u) (e+r • u) ≠ 0,
      H.matrix (reflection nw * (reflection he)⁻¹) ∈ W := by
  let w := fun r : D => e + r • u
  let a := fun r : D => H.h (w r) (w r)
  let z := (reflection he).val.symm
  let f := fun (r : D) (x : V) => H.step (w r) (a r / 2)⁻¹ (z x)
  have w0 : w 0 = e := by simp [w]
  have a0 : a 0 ≠ 0 := by simpa only [a,w0] using he
  have cw : Continuous w := continuous_const.add (continuous_id.smul continuous_const)
  have ca : Continuous a := ct.comp (cw.prodMk cw)
  have cf : ContinuousAt f 0 := by
    apply continuousAt_pi.mpr
    intro x
    have left : Continuous (fun r => H.h (z x) (w r)) :=
      ct.comp (continuous_const.prodMk cw)
    have right := (ca.continuousAt.div_const (2:D)).inv₀ (div_ne_zero a0 two_ne_zero)
    exact continuousAt_const.sub ((left.continuousAt.mul right).smul cw.continuousAt)
  have f0 : f 0 = id := by
    funext x
    simp only [f,a,w0]
    exact (reflection he).val.apply_symm_apply x
  have t := cf.tendsto
  rw [f0] at t
  filter_upwards [(ca.tendsto 0).eventually_ne a0,t near] with r nr hr
  exact ⟨nr,hr⟩

include ct in
theorem meets (he : H.h e e ≠ 0) (eu : H.h e u = 0) {U : Set V} (hu : u ∈ U)
    {W : Set (V → V)} (near : W ∈ 𝓝 id) :
    ∃ g : H.group, H.matrix g ∈ W ∧ H.matrix g ∈ H.directions e U := by
  have near' := (reflections_near ct he u near).filter_mono (nhdsWithin_le_nhds
    (s := {0}ᶜ))
  obtain ⟨r,nr,nw,hw⟩ := (eventually_mem_set.mpr self_mem_nhdsWithin |>.and near').exists
  obtain ⟨b,nb,eq⟩ := displacement he eu nr nw
  exact ⟨reflection nw * (reflection he)⁻¹,hw,b,nb,eq.symm ▸ hu⟩

variable {G A : Type*} [Group G] [Group A] [TopologicalSpace G] [TopologicalSpace A]

omit [TopologicalSpace D] [IsTopologicalRing D] [IsTopologicalAddGroup V] [ContinuousSMul D V]
    [CharZero D] [ContinuousInv₀ D] [T1Space D] [NeBot (𝓝[≠] (0:D))] in
theorem transfer_open {Ω : Set (V → V)} (openΩ : IsOpen Ω)
    (hit : ∀ W ∈ 𝓝 (id : V → V), ∃ g : H.group, H.matrix g ∈ W ∧ H.matrix g ∈ Ω)
    (ρ : H.group →* G) (π : G →* A) (op : IsOpenMap π) (cp : Continuous π)
    (top : TopologicalSpace.induced H.matrix inferInstance =
      TopologicalSpace.induced (π.comp ρ) inferInstance) :
    ∃ O : Set G, IsOpen O ∧ (1:G) ∈ closure O ∧ ∀ g, ρ g ∈ O → H.matrix g ∈ Ω := by
  have eq (W : Set (V → V)) (hw : IsOpen W) :
      ∃ T : Set A, IsOpen T ∧ (π.comp ρ) ⁻¹' T = H.matrix ⁻¹' W := by
    rw [← isOpen_induced_iff,← top]
    exact isOpen_induced_iff.mpr ⟨W,hw,rfl⟩
  obtain ⟨T,ht,hT⟩ := eq _ openΩ
  refine ⟨π ⁻¹' T,ht.preimage cp,?_,?_⟩
  · rw [mem_closure_iff_nhds]
    intro Z hZ
    have hπ := op.image_mem_nhds hZ
    have o : IsOpen[TopologicalSpace.induced H.matrix inferInstance]
        ((π.comp ρ) ⁻¹' interior (π '' Z)) := by
      rw [top]
      exact isOpen_induced_iff.mpr ⟨_,isOpen_interior,rfl⟩
    obtain ⟨W,hw,eW⟩ := isOpen_induced_iff.mp o
    have one : id ∈ W := by
      change 1 ∈ H.matrix ⁻¹' W
      rw [eW]
      change π (ρ 1) ∈ interior (π '' Z)
      rw [map_one]
      exact mem_interior_iff_mem_nhds.mpr hπ
    obtain ⟨g,gw,gd⟩ := hit W (hw.mem_nhds one)
    have p : (π.comp ρ) g ∈ interior (π '' Z) := (Set.ext_iff.mp eW g).mp gw
    obtain ⟨y,hy,ey⟩ := interior_subset p
    exact ⟨y,hy,show π y ∈ T by rw [ey]; exact (Set.ext_iff.mp hT g).mpr gd⟩
  · exact fun g h => (Set.ext_iff.mp hT g).mp h

include ct in
theorem prescribe (he : H.h e e ≠ 0) (eu : H.h e u = 0) {U : Set V} (hu : U ∈ 𝓝 u)
    (ρ : H.group →* G) (π : G →* A) (op : IsOpenMap π) (cp : Continuous π)
    (top : TopologicalSpace.induced H.matrix inferInstance =
      TopologicalSpace.induced (π.comp ρ) inferInstance) :
    ∃ O : Set G, IsOpen O ∧ (1:G) ∈ closure O ∧
      ∀ g, ρ g ∈ O → H.matrix g ∈ H.directions e U := by
  obtain ⟨O,ho,acc,test⟩ := transfer_open (open_directions ct e (isOpen_interior (s := U)))
    (fun _ h => meets ct he eu (mem_interior_iff_mem_nhds.mpr hu) h) ρ π op cp top
  refine ⟨O,ho,acc,?_⟩
  intro g h
  obtain ⟨b,nb,hb⟩ := test g h
  exact ⟨b,nb,interior_subset hb⟩

end ACSP.Hermitian.Form
