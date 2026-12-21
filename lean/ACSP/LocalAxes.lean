import ACSP.LocalAdjustment
import ACSP.QuaternionPlaces

/-!
# Local conjugators for two positive axes

First normalize the two vectors independently by scalars of the
ground field. Move u to the first unit vector and then move the
image of z to the second while fixing the first. Both changes of
basis fix e and tend to the identity.
-/
namespace ACSP.Hermitian.Form
open Filter Topology

variable {D V : Type*} [NormedRing D] [CompleteSpace D] [StarRing D] [ContinuousStar D]
    [AddCommGroup V] [Module D V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul D V] {H : Form D V} {e u z : V}
    (ct : Continuous (fun p : V × V => H.h p.1 p.2))

include ct in
theorem unit_pair (two : IsUnit (2:D)) (uu : H.h u u = 1) (zz : H.h z z = 1)
    (eu : H.h e u = 0) (ez : H.h e z = 0) (uz : H.h u z = 0)
    {U : Set (V → V)} (near : U ∈ 𝓝 id) :
    ∀ᶠ p : V × V in 𝓝 (u,z),
      H.h p.1 p.1 = 1 → H.h p.2 p.2 = 1 → H.h e p.1 = 0 → H.h e p.2 = 0 → H.h p.1 p.2 = 0 →
      ∃ T : V ≃ₗ[D] V, (T : V → V) ∈ U ∧ H.Preserves T ∧ T e = e ∧ T u = p.1 ∧ T z = p.2 := by
  let l := 𝓝 (u,z)
  have x : Tendsto Prod.fst l (𝓝 u) := continuous_fst.tendsto _
  have y : Tendsto Prod.snd l (𝓝 z) := continuous_snd.tendsto _
  let R := fun p : V × V => H.adjust u p.1
  have t (a : V) : Tendsto (fun p => R p a) l (𝓝 a) :=
    adjust_limit ct uu two tendsto_const_nhds x tendsto_const_nhds
  let S := fun p : V × V => fun a => H.adjust (R p z) p.2 (R p a)
  have s : Tendsto S l (𝓝 id) := tendsto_pi_nhds.mpr fun a =>
    adjust_limit ct zz two (t z) y (t a)
  filter_upwards [s near,nearby_unit ct uu two tendsto_const_nhds x,
    nearby_unit ct zz two (t z) y] with p small n₁ n₂ xx yy ex ey xy
  obtain ⟨A,fA,hA,move,fix⟩ := correct two uu xx n₁
  have ae := fix e eu ex
  have az : H.h (A z) (A z) = 1 := (hA z z).trans zz
  have first : H.h p.1 (A z) = 0 := by rw [← move,hA,uz]
  have perp : H.h e (A z) = 0 := by rw [← ae,hA,ez]
  obtain ⟨B,fB,hB,move',fix'⟩ := correct two az yy (by rw [fA]; exact n₂)
  refine ⟨A.trans B,?_,fun a b => (hB _ _).trans (hA a b),?_,?_,move'⟩
  · have eq : (A.trans B : V → V) = S p := by
      funext a
      rw [LinearEquiv.trans_apply,fB,fA,fA]
    rwa [eq]
  · rw [LinearEquiv.trans_apply,ae,fix' e perp ey]
  rw [LinearEquiv.trans_apply,move,fix' _ first xy]

variable {P : Type*} [NontriviallyNormedField P] [CharZero P] [NormedAlgebra P D]
    (B : QuaternionModel P D)

omit [IsTopologicalAddGroup V] in
include B ct in
theorem scalar_unit (uu : H.h u u = 1) {W : Set V} (near : W ∈ 𝓝 u) :
    ∀ᶠ w in 𝓝 u, ∃ b : P, b ≠ 0 ∧ algebraMap P D b • w ∈ W ∧
      H.h (algebraMap P D b • w) (algebraMap P D b • w) = 1 := by
  have c := (continuous_smul : Continuous (fun p : D × V => p.1 • p.2)).tendsto (1,u)
  rw [one_smul] at c
  obtain ⟨C,hC,Z,hZ,sub⟩ := mem_nhds_prod_iff.mp (c near)
  have len : Tendsto (fun w => H.h w w) (𝓝 u) (𝓝 1) := by
    rw [← uu]
    exact (ct.comp (continuous_id.prodMk continuous_id)).tendsto u
  filter_upwards [hZ,len.eventually (local_self_adjoint P D _ hC)] with w hw corr
  obtain ⟨a,ha,unit,self,norm⟩ := corr (H.symm w w).symm
  obtain ⟨b,rfl⟩ := B.fixed self
  have : Nontrivial D := B.equiv.surjective.nontrivial
  have nb : b ≠ 0 := fun h => unit.ne_zero (by rw [h,map_zero])
  exact ⟨b,nb,sub (show (algebraMap P D b,w) ∈ C ×ˢ Z from ⟨ha,hw⟩),
    by rw [H.mul_right,H.mul,norm]⟩

include B ct in
theorem local_pair (uu : H.h u u = 1) (zz : H.h z z = 1)
    (eu : H.h e u = 0) (ez : H.h e z = 0) (uz : H.h u z = 0)
    {U : Set (V → V)} (near : U ∈ 𝓝 id) :
    ∀ᶠ p : V × V in 𝓝 (u,z), H.h e p.1 = 0 → H.h e p.2 = 0 → H.h p.1 p.2 = 0 →
      ∃ (a b : P) (T : V ≃ₗ[D] V), a ≠ 0 ∧ b ≠ 0 ∧ (T : V → V) ∈ U ∧
        H.Preserves T ∧ T e = e ∧ T u = algebraMap P D a • p.1 ∧ T z = algebraMap P D b • p.2 := by
  have two : IsUnit (2:D) := by
    simpa only [map_ofNat] using IsUnit.map (algebraMap P D) (isUnit_iff_ne_zero.mpr (two_ne_zero : (2:P) ≠ 0))
  obtain ⟨Z,hZ,move⟩ := (unit_pair ct two uu zz eu ez uz near).exists_mem
  obtain ⟨X,hX,Y,hY,sub⟩ := mem_nhds_prod_iff.mp hZ
  have x : Tendsto Prod.fst (𝓝 (u,z)) (𝓝 u) := continuous_fst.tendsto _
  have y : Tendsto Prod.snd (𝓝 (u,z)) (𝓝 z) := continuous_snd.tendsto _
  filter_upwards [x.eventually (scalar_unit ct B uu hX),y.eventually (scalar_unit ct B zz hY)]
    with p hx hy ex ey xy
  obtain ⟨a,na,ax,xx⟩ := hx
  obtain ⟨b,nb,by',yy⟩ := hy
  have mem : (algebraMap P D a • p.1,algebraMap P D b • p.2) ∈ Z := sub ⟨ax,by'⟩
  obtain ⟨T,small,pres,fix,first,second⟩ := move _ mem xx yy
    (by change H.h e (_ • _) = 0; rw [H.mul_right,ex,zero_mul])
    (by change H.h e (_ • _) = 0; rw [H.mul_right,ey,zero_mul])
    (by change H.h (_ • _) (_ • _) = 0; rw [H.mul_right,H.mul,xy,mul_zero,zero_mul])
  exact ⟨a,b,T,na,nb,small,pres,fix,first,second⟩

end ACSP.Hermitian.Form
