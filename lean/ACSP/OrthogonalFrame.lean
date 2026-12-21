import ACSP.ScalarDirections
import ACSP.ScalarBasis

/-!
# An orthogonal rational basis for the unitary subgroup

The second positive vector is projected off the first. By continuity
its squared length stays nonzero and the new pair approaches the
prescribed one. This choice needs no rational norm equation.
-/
namespace ACSP.Hermitian.Form
open Filter Topology
open scoped Matrix commutatorElement

variable {D V : Type*} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module D V]
    {H : Form D V} {e u z : V}

structure Frame (H : Form D V) (e : V) where
  w : V
  z : V
  ww : H.h w w ≠ 0
  zz : H.h z z ≠ 0
  ew : H.h e w = 0
  ze : H.h z e = 0
  zw : H.h z w = 0

namespace Frame
variable (f : H.Frame e)

def vectors : Fin 3 → V := ![e,f.w,f.z]

theorem independent (he : H.h e e ≠ 0) : LinearIndependent D f.vectors := by
  apply Fintype.linearIndependent_iff.mpr
  intro c eq
  have diag (x : V) : c 0 * H.h e x + c 1 * H.h f.w x + c 2 * H.h f.z x = 0 := by
    have zero : H.h 0 x = 0 := by
      simpa using (H.mul (0:D) e x)
    have h := congrArg (fun v => H.h v x) eq
    simpa [Fin.sum_univ_three,vectors,H.add,H.mul,zero] using h
  intro i
  fin_cases i
  · apply (mul_eq_zero.mp (show c 0 * H.h e e = 0 from ?_)).resolve_right he
    have we : H.h f.w e = 0 := by rw [H.symm e f.w,f.ew,star_zero]
    simpa [we,f.ze] using diag e
  · apply (mul_eq_zero.mp (show c 1 * H.h f.w f.w = 0 from ?_)).resolve_right f.ww
    simpa [f.ew,f.zw] using diag f.w
  · apply (mul_eq_zero.mp (show c 2 * H.h f.z f.z = 0 from ?_)).resolve_right f.zz
    have ez : H.h e f.z = 0 := by rw [H.symm f.z e,f.ze,star_zero]
    have wz : H.h f.w f.z = 0 := by rw [H.symm f.z f.w,f.zw,star_zero]
    simpa [ez,wz] using diag f.z

noncomputable def basis (he : H.h e e ≠ 0) (dim : Module.finrank D V = 3) :
    Module.Basis (Fin 3) D V :=
  basisOfLinearIndependentOfCardEqFinrank (f.independent he) (by rw [Fintype.card_fin,dim])

end Frame

variable [TopologicalSpace D] [IsTopologicalRing D] [ContinuousInv₀ D] [T1Space D]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul D V]
    (ct : Continuous (fun p : V × V => H.h p.1 p.2))

include ct in
theorem project_near (uu : H.h u u ≠ 0) (zz : H.h z z ≠ 0)
    (ze : H.h z e = 0) (uz : H.h u z = 0) {W : Set (V × V)} (near : W ∈ 𝓝 (u,z)) :
    ∀ᶠ w in 𝓝 u, H.h e w = 0 →
      ∃ f : H.Frame e, f.w = w ∧ (f.w,f.z) ∈ W := by
  have len : Continuous (fun w => H.h w w) := ct.comp (continuous_id.prodMk continuous_id)
  have pair : Continuous (H.h z) := ct.comp (continuous_const.prodMk continuous_id)
  have proj : ContinuousAt (fun w => H.perp w z) u :=
    continuousAt_const.sub ((pair.continuousAt.mul (len.continuousAt.inv₀ uu)).smul continuousAt_id)
  have t : Tendsto (fun w => H.perp w z) (𝓝 u) (𝓝 z) := by
    simpa only [perp_fixed uz] using proj.tendsto
  have p : Tendsto (fun w => (w,H.perp w z)) (𝓝 u) (𝓝 (u,z)) :=
    tendsto_id.prodMk_nhds t
  filter_upwards [p near, (len.tendsto u).eventually_ne uu,
    ((len.tendsto z).comp t).eventually_ne zz] with w hw nw nz ew
  have pe : H.h (H.perp w z) e = 0 := by
    change H.h (z - (H.h z w * (H.h w w)⁻¹) • w) e = 0
    rw [H.sub_left,H.mul,ze,H.symm e w,ew,star_zero,mul_zero,sub_zero]
  exact ⟨⟨w,H.perp w z,nw,nz,ew,pe,perp_orthogonal nw z⟩,rfl,hw⟩

variable {F K G A : Type*} [Field F] [Field K] [Algebra F D] [Algebra F K]
    [CharZero D] [CharZero F] [Group G] [TopologicalSpace G] [Group A] [TopologicalSpace A]

include ct in
theorem unitary_frame (B : QuaternionModel F D) (ι : K →+* D)
    (base : ∀ a : F, ι (algebraMap F K a) = algebraMap F D a)
    (smallF : ∀ W ∈ 𝓝 (0:D), ∃ r : F, r ≠ 0 ∧ algebraMap F D r ∈ W)
    (he : H.h e e ≠ 0) (eu : H.h e u = 0) (uu : H.h u u ≠ 0) (zz : H.h z z ≠ 0)
    (ze : H.h z e = 0) (uz : H.h u z = 0)
    (ρ : H.group →* G) (π : G →* A) (op : IsOpenMap π) (cp : Continuous π)
    (top : TopologicalSpace.induced H.matrix inferInstance =
      TopologicalSpace.induced (π.comp ρ) inferInstance)
    {W : Set (V × V)} (near : W ∈ 𝓝 (u,z)) :
    ∃ O : Set G, IsOpen O ∧ (1:G) ∈ closure O ∧ ∀ g, ρ g ∈ O →
      ∃ f : H.Frame e, (f.w,f.z) ∈ W ∧ ⁅g,point he⁆ ∈ H.special ι f.vectors := by
  obtain ⟨U,hU,proj⟩ := (project_near ct uu zz ze uz near).exists_mem
  obtain ⟨O,ho,acc,dir⟩ := scalar_direction B ct smallF he eu hU ρ π op cp top
  refine ⟨O,ho,acc,?_⟩
  intro g hg
  obtain ⟨w,hw,ew,a,b,na,nb,line⟩ := dir g hg
  obtain ⟨f,rfl,fw⟩ := proj w hw ew
  exact ⟨f,fw,scaled_commutator ι base B he ew f.ze f.zw g na nb line⟩

end ACSP.Hermitian.Form
