import ACSP.DenseIsometry

/-!
# Local neighborhoods for rational elementary isometries

A step is controlled by one vector and one quaternion. At the places
where the identity is wanted we can still use such parameters by
taking the vector zero and the quaternion invertible and skew.
-/
namespace ACSP.Hermitian
open Topology Filter Module
noncomputable section
variable {D A I : Type} [DivisionRing D] [StarRing D] [CharZero D]
    [Fintype I] [DecidableEq I] {H : Form D (I → D)}

variable [NormedRing A] [CompleteSpace A] [StarRing A] [ContinuousStar A] [Nontrivial A]
    (f : D →+* A) {K : Form A (I → A)} (star_map : ∀ x, f (star x) = star (f x))
    (compat : ∀ u v, K.h (f ∘ u) (f ∘ v) = f (H.h u v))


include star_map in
theorem step_neighborhood
    (ct : Continuous (fun v : (I → A) × (I → A) => K.h v.1 v.2))
    {w : I → A} {a c : A} (e : K.Parameter w a c)
    {V : Set ((I → A) → I → A)} (hV : V ∈ 𝓝 (K.step w c : (I → A) → I → A)) :
    ∃ W ∈ 𝓝 (w,a), ∀ (x : I → D) (z : D), (f ∘ x, f z) ∈ W →
      ∃ ne : (H.h x x + z - star z) * (2 : D)⁻¹ ≠ 0,
        ((extendGroup f compat (step_parameter (H := H) x z ne).element).val :
          (I → A) → I → A) ∈ V := by
  let X := (I → A) × A
  let b : X → A := fun u => (K.h u.1 u.1 + u.2 - star u.2) * f ((2 : D)⁻¹)
  let L : X → (I → A) → I → A := fun u => K.step u.1 (Ring.inverse (b u))
  have eq : b (w,a) = a := by
    change (K.h w w + a - star a) * f ((2 : D)⁻¹) = a
    rw [e.norm,show a + star a + a - star a = a * 2 by rw [mul_two]; abel,
      mul_assoc,← map_ofNat f 2,← map_mul,mul_inv_cancel₀ two_ne_zero,map_one,mul_one]
  let unit : Aˣ := ⟨a,c,e.right,e.left⟩
  have cb : Continuous b :=
    (((ct.comp (continuous_fst.prodMk continuous_fst)).add continuous_snd).sub
      continuous_snd.star).mul continuous_const
  have cinv : ContinuousAt Ring.inverse (b (w,a)) := by
    rw [eq]
    exact NormedRing.inverse_continuousAt unit
  have cL : ContinuousAt L (w,a) := by
    apply continuousAt_pi.mpr
    intro v
    have cv : Continuous (fun u : X => K.h v u.1) := ct.comp (continuous_const.prodMk continuous_fst)
    exact continuousAt_const.sub ((cv.continuousAt.mul
      (cinv.comp cb.continuousAt)).smul continuous_fst.continuousAt)
  have value : L (w,a) = (K.step w c : (I → A) → I → A) := by
    unfold L
    rw [eq,show Ring.inverse a = c from Ring.inverse_unit unit]
  have nz : ∀ᶠ u in 𝓝 (w,a), b u ≠ 0 :=
    (cb.tendsto _).eventually_ne (by rw [eq]; exact unit.ne_zero)
  rw [← value] at hV
  refine ⟨_,inter_mem (cL hV) nz,?_⟩
  rintro x z ⟨mem,ne⟩
  have p : f ((H.h x x + z - star z) * (2 : D)⁻¹) = b (f ∘ x,f z) := by
    rw [map_mul,map_sub,map_add,star_map,← compat]
  have ht := step_parameter (H := H) x z (fun q => ne (p.symm.trans (by rw [q,map_zero])))
  refine ⟨fun q => ne (p.symm.trans (by rw [q,map_zero])),?_⟩
  have t := extend_step f compat ht
  rw [mapped_inverse,p] at t
  exact (congrArg DFunLike.coe t).symm ▸ mem

end
end ACSP.Hermitian

namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter
open scoped NumberField.AdeleRing Quaternion
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F D I : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] [Fintype I] [DecidableEq I] {B : QuaternionModel F D} {d : I → Fˣ}
    {M : LocalGroups (HeightOneSpectrum (𝓞 F))}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
namespace IsometryFactors
variable (T : IsometryFactors B d M) (v : HeightOneSpectrum (𝓞 F))
local notation "K" => v.adicCompletion F
local notation "A" => B.completed v
local notation "σ" => algebraMap F (v.adicCompletion F)
local notation "C" => B.localModel (σ)
local notation "H" => completedForm B d v
local notation "H₀" => B.hermitian d
variable [CharZero D]

def Hit (U : Set (M.G v)) : Prop :=
  ∃ u : (I → A) × A, ∃ W ∈ 𝓝 u, ∀ (x : I → D) (z : D),
    ((B.toLocal (σ)) ∘ x, B.toLocal (σ) z) ∈ W →
    ∃ ne : ((H₀).h x x + z - star z) * (2 : D)⁻¹ ≠ 0,
      T.loc v (step_parameter («H» := H₀) x z ne).element ∈ U

set_option maxHeartbeats 850000 in
theorem step_hit {w : I → A} {a c : A} (e : (H).Parameter w a c)
    {U : Set (M.G v)} (near : U ∈ 𝓝 ((T.model v).symm e.element)) : T.Hit v U := by
  rw [(T.topology v).nhds_eq_comap,mem_comap] at near
  obtain ⟨V,hV,sub⟩ := near
  rw [MulEquiv.apply_symm_apply] at hV
  obtain ⟨W,hw,hit⟩ := step_neighborhood (B.toLocal (σ)) (B.local_star (σ))
    (B.local_form d (σ)) (form_continuous v) e hV
  refine ⟨(w,a),W,hw,?_⟩
  intro x z h
  obtain ⟨ne,ok⟩ := hit x z h
  refine ⟨ne,sub ?_⟩
  rw [Set.mem_preimage,T.loc_apply]
  exact ok

theorem identity_hit {U : Set (M.G v)} (near : U ∈ 𝓝 1) : T.Hit v U := by
  obtain ⟨x,nx⟩ := B.nontriv
  let y := star x - x
  let f := B.toLocal (σ)
  have nz : y ≠ 0 := sub_ne_zero.mpr nx
  have sy : star (f y) = -f y := by
    rw [← B.local_star,show star y = -y by simp [y],map_neg]
  have e : (H).Parameter 0 (f y) (f y⁻¹) := by
    refine ⟨?_,by rw [← map_mul,inv_mul_cancel₀ nz,map_one],
      by rw [← map_mul,mul_inv_cancel₀ nz,map_one]⟩
    rw [sy,add_neg_cancel]
    simp [completedForm,hermitian]
  have id : e.element = 1 := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro u
    rw [e.apply,smul_zero,sub_zero]
    rfl
  exact T.step_hit v e (by rw [id,map_one]; exact near)

end IsometryFactors
end
end ACSP.Arithmetic
