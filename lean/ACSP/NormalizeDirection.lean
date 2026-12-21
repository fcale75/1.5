import ACSP.Directions

/-!
# Normalizing the direction of the second axis

The global norm input is needed only on the perpendicular. The
approximation input says that a represented scalar sufficiently close
to one can be represented by a quaternion close to one. The topology
here is the one at the prescribed finite set of places.
-/
namespace ACSP.Hermitian
open Filter Topology
variable {D V : Type*} [DivisionRing D] [StarRing D]

def Represented (a : D) : Prop := ∃ b : D, b * a * star b = 1

def NormApproximation (D : Type*) [DivisionRing D] [StarRing D] [TopologicalSpace D] : Prop :=
  ∀ B ∈ 𝓝 (1:D), ∀ᶠ a in 𝓝 (1:D), Represented a → ∃ b ∈ B, b * a * star b = 1

namespace Form
variable [AddCommGroup V] [Module D V] {H : Form D V} {u e : V}
    [TopologicalSpace D] [TopologicalSpace V] [IsTopologicalRing D]
    [IsTopologicalAddGroup V] [ContinuousSMul D V] [T1Space D]
    (ct : Continuous (fun z : V × V => H.h z.1 z.2))
    (hu : H.h u u = 1) (pos : ∀ x, H.h e x = 0 → H.h x x ≠ 0 → Represented (H.h x x))
    (approx : NormApproximation D)

omit [IsTopologicalRing D] [IsTopologicalAddGroup V] in
include ct hu pos approx in
theorem normalize {U : Set V} (near : U ∈ 𝓝 u) :
    ∀ᶠ x in 𝓝 u, H.h e x = 0 →
      ∃ v ∈ U, H.h e v = 0 ∧ H.h v v = 1 ∧ ∃ a : D, x = a • v := by
  have c := (continuous_smul : Continuous (fun p : D × V => p.1 • p.2)).tendsto (1,u)
  rw [one_smul] at c
  obtain ⟨B,hB,W,hW,sub⟩ := mem_nhds_prod_iff.mp (c near)
  have t : Tendsto (fun x => H.h x x) (𝓝 u) (𝓝 1) := by
    rw [← hu]
    exact (ct.comp (continuous_id.prodMk continuous_id)).tendsto u
  filter_upwards [hW,t.eventually_ne one_ne_zero,t.eventually (approx B hB)] with x hx nx lift ex
  obtain ⟨b,hb,good⟩ := lift (pos x ex nx)
  have nb : b ≠ 0 := by rintro rfl; simp at good
  exact ⟨b • x,sub (show (b,x) ∈ B ×ˢ W from ⟨hb,hx⟩),
    by rw [H.mul_right,ex,zero_mul],by rw [H.mul_right,H.mul,good],
    b⁻¹,by rw [← mul_smul,inv_mul_cancel₀ nb,one_smul]⟩

variable [CharZero D] [ContinuousInv₀ D]

include ct hu in
theorem complete_vector (eu : H.h e u = 0) {W : Set (V → V)} (near : W ∈ 𝓝 id) :
    ∀ᶠ v in 𝓝 u, H.h e v = 0 → H.h v v = 1 →
      ∃ T : H.group, H.matrix T ∈ W ∧ T.val e = e ∧ T.val u = v := by
  let a := fun v => 1 + H.h u v
  have nz : a u ≠ 0 := by simp [a,hu,one_add_one_eq_two]
  have ca : Continuous a := continuous_const.add (ct.comp (continuous_const.prodMk continuous_id))
  let d := (a u)⁻¹
  have ld : d * (1 + H.h u u) = 1 := inv_mul_cancel₀ nz
  have rd : (1 + H.h u u) * d = 1 := mul_inv_cancel₀ nz
  let z := (isometry (parameter hu hu ld rd)).symm
  let T := fun (v : V) (x : V) => H.step (u+v) (a v)⁻¹ (z x)
  have t : Tendsto T (𝓝 u) (𝓝 id) := by
    apply tendsto_pi_nhds.mpr
    intro x
    have c : Continuous (fun v => H.h (z x) (u+v)) :=
      ct.comp (continuous_const.prodMk (continuous_const.add continuous_id))
    have f : ContinuousAt (fun v => T v x) u :=
      continuousAt_const.sub ((c.continuousAt.mul (ca.continuousAt.inv₀ nz)).smul
        (continuousAt_const.add continuousAt_id))
    have eq : T u x = x := (isometry (parameter hu hu ld rd)).apply_symm_apply x
    rw [← show T u x = id x from eq]
    exact f.tendsto
  filter_upwards [t near,(ca.tendsto u).eventually_ne nz] with v hv nv ev vv
  have lc := inv_mul_cancel₀ nv
  have rc := mul_inv_cancel₀ nv
  exact ⟨⟨carry hu vv ld rd lc rc,carry_form hu vv ld rd lc rc⟩,
    hv,fixes_perp hu vv ld rd lc rc eu ev,carry_apply hu vv ld rd lc rc⟩

include ct hu pos approx in
theorem change_basis (eu : H.h e u = 0) {W : Set (V → V)} (near : W ∈ 𝓝 id) :
    ∃ U ∈ 𝓝 u, ∀ x ∈ U, H.h e x = 0 →
      ∃ T : H.group, H.matrix T ∈ W ∧ T.val e = e ∧ ∃ a : D, x = a • T.val u := by
  obtain ⟨Z,hZ,complete⟩ := (complete_vector ct hu eu near).exists_mem
  obtain ⟨U,hU,norm⟩ := (normalize ct hu pos approx hZ).exists_mem
  refine ⟨U,hU,?_⟩
  intro x hx ex
  obtain ⟨v,hv,ev,vv,b,eq⟩ := norm x hx ex
  obtain ⟨T,ht,fix,move⟩ := complete v hv ev vv
  exact ⟨T,ht,fix,b,by rw [move,eq]⟩

end Form
end ACSP.Hermitian
