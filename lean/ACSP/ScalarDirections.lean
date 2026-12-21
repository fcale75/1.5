import ACSP.SpecialSubgroup
import ACSP.Directions

/-!
# Approaching the first positive axis by scalar rescalings

For the unitary subgroup the rescaling must be over F. First prescribe
the direction of the perpendicular component up to an F-scalar. Then
divide by the negative coordinate, which is arbitrarily close to one.
-/
namespace ACSP.Hermitian.Form
open Filter Topology

variable {F D V : Type*} [Field F] [DivisionRing D] [StarRing D] [Algebra F D]
    [AddCommGroup V] [Module D V] (H : Form D V)

def pivot (e x : V) := H.h x e * (H.h e e)⁻¹

variable {H} {u e : V}

theorem image_line {x : V} (a : H.pivot e x ≠ 0) :
    x = H.pivot e x • (e + (H.pivot e x)⁻¹ • H.perp e x) := by
  rw [smul_add,← mul_smul,mul_inv_cancel₀ a,one_smul]
  change x = H.pivot e x • e + (x - H.pivot e x • e)
  rw [add_comm,sub_add_cancel]

variable [CharZero D] [CharZero F] (B : QuaternionModel F D)

include B in
theorem scalar_displacement (he : H.h e e ≠ 0) (eu : H.h e u = 0)
    {r : F} (nr : r ≠ 0)
    (hw : H.h (e+algebraMap F D r • u) (e+algebraMap F D r • u) ≠ 0) :
    ∃ b : F, b ≠ 0 ∧ algebraMap F D b •
      H.perp e ((reflection hw * (reflection he)⁻¹).val e) = u := by
  let w := e + algebraMap F D r • u
  obtain ⟨d,hd⟩ := B.fixed (H.symm e e).symm
  obtain ⟨c,hc⟩ := B.fixed (H.symm w w).symm
  have nd : d ≠ 0 := by rintro rfl; rw [map_zero] at hd; exact he hd.symm
  have nc : c ≠ 0 := by rintro rfl; rw [map_zero] at hc; exact hw hc.symm
  refine ⟨(d * (c/2)⁻¹ * r)⁻¹,inv_ne_zero
    (mul_ne_zero (mul_ne_zero nd (inv_ne_zero (div_ne_zero nc two_ne_zero))) nr),?_⟩
  rw [map_inv₀,map_mul,map_mul,map_inv₀,map_div₀,map_ofNat,hd,hc]
  exact displacement_formula he eu ((map_ne_zero (algebraMap F D)).mpr nr) hw

variable [TopologicalSpace D] [IsTopologicalRing D] [ContinuousInv₀ D] [T1Space D]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul D V]
    (ct : Continuous (fun z : V × V => H.h z.1 z.2))
    (smallF : ∀ W ∈ 𝓝 (0:D), ∃ r : F, r ≠ 0 ∧ algebraMap F D r ∈ W)
    {G A : Type*} [Group G] [Group A] [TopologicalSpace G] [TopologicalSpace A]

include B ct smallF in
theorem scalar_direction (he : H.h e e ≠ 0) (eu : H.h e u = 0) {U : Set V} (hu : U ∈ 𝓝 u)
    (ρ : H.group →* G) (π : G →* A) (op : IsOpenMap π) (cp : Continuous π)
    (top : TopologicalSpace.induced H.matrix inferInstance =
      TopologicalSpace.induced (π.comp ρ) inferInstance) :
    ∃ O : Set G, IsOpen O ∧ (1:G) ∈ closure O ∧
      ∀ g, ρ g ∈ O → ∃ w ∈ U, H.h e w = 0 ∧ ∃ (a : D) (b : F), a ≠ 0 ∧ b ≠ 0 ∧
        g.val e = a • (e + algebraMap F D b • w) := by
  have inv : ContinuousAt (fun p : D × V => p.1⁻¹ • p.2) (1,u) :=
    (continuous_fst.continuousAt.inv₀ one_ne_zero).smul continuous_snd.continuousAt
  have nh := inv.tendsto
  rw [inv_one,one_smul] at nh
  obtain ⟨C,hC,W,hW,safe⟩ := mem_nhds_prod_iff.mp (nh hu)
  let Z := interior C ∩ ({0} : Set D)ᶜ
  have oz : IsOpen Z := isOpen_interior.inter isClosed_singleton.isOpen_compl
  have iz : (1:D) ∈ Z := ⟨mem_interior_iff_mem_nhds.mpr hC,one_ne_zero⟩
  let l := fun g : V → V => H.pivot e (g e)
  let y := fun g : V → V => H.perp e (g e)
  have cl : Continuous l := by
    have t : Continuous (fun g : V → V => H.h (g e) e) :=
      ct.comp (show Continuous (fun g : V → V => (g e,e)) from
        (continuous_apply e).prodMk continuous_const)
    exact t.mul continuous_const
  have cy : Continuous y := (continuous_apply e).sub (cl.smul continuous_const)
  let Ω := {g : V → V | l g ∈ Z ∧ ∃ b : F, b ≠ 0 ∧ algebraMap F D b • y g ∈ interior W}
  have o : IsOpen Ω := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro g ⟨h, b, nb, hb⟩
    have c : Continuous (fun g => algebraMap F D b • y g) := continuous_const.smul cy
    refine ⟨_,?_,(oz.preimage cl).inter (isOpen_interior.preimage c),h,hb⟩
    exact fun _ h' => ⟨h'.1,b,nb,h'.2⟩
  have hit : ∀ S ∈ 𝓝 (id : V → V), ∃ g : H.group, H.matrix g ∈ S ∧ H.matrix g ∈ Ω := by
    intro S hS
    have one : l id ∈ Z := by simpa [l,pivot,he] using iz
    have sel := reflections_near ct he u (inter_mem hS ((oz.preimage cl).mem_nhds one))
    obtain ⟨r,nr,hw,hs,hz⟩ := smallF _ sel
    obtain ⟨b,nb,eq⟩ := scalar_displacement B he eu nr hw
    exact ⟨reflection hw * (reflection he)⁻¹,hs,hz,b,nb,eq.symm ▸ mem_interior_iff_mem_nhds.mpr hW⟩
  obtain ⟨O,ho,acc,test⟩ := transfer_open o hit ρ π op cp top
  refine ⟨O,ho,acc,?_⟩
  intro g hg
  obtain ⟨⟨hc,nc⟩,b,nb,hb⟩ := test g hg
  let a := H.pivot e (g.val e)
  let z := H.perp e (g.val e)
  have na : a ≠ 0 := nc
  refine ⟨a⁻¹ • (algebraMap F D b • z),safe (show (a,algebraMap F D b • z) ∈ C ×ˢ W from
    ⟨interior_subset hc,interior_subset hb⟩),?_,a,b⁻¹,na,inv_ne_zero nb,?_⟩
  · rw [H.mul_right,H.mul_right,H.symm z e,perp_orthogonal he,star_zero,zero_mul,zero_mul]
  rw [map_inv₀,← mul_smul,← mul_smul,mul_assoc,← Algebra.commutes (R := F) b a⁻¹,
    ← mul_assoc,inv_mul_cancel₀ ((map_ne_zero (algebraMap F D)).mpr nb),one_mul]
  exact image_line na

end ACSP.Hermitian.Form
