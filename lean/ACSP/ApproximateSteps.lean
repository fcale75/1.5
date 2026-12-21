import ACSP.LocalSteps
import ACSP.RationalTopology

/-!
# Approximating a local isometry in one direction

The parameters w and a of a step satisfy h(w,w) = a + star a.
Approximate w and the skew part of a independently. Reconstructing
a from them keeps the identity exact.
-/
namespace ACSP.Hermitian
open Topology Filter Module
noncomputable section
variable {D A I : Type} [DivisionRing D] [StarRing D] [CharZero D]
    [Fintype I] [DecidableEq I] {H : Form D (I → D)}

omit [Fintype I] [DecidableEq I] in
theorem step_parameter (w : I → D) (z : D)
    (ne : (H.h w w + z - star z) * (2 : D)⁻¹ ≠ 0) :
    let a := (H.h w w + z - star z) * (2 : D)⁻¹
    H.Parameter w a a⁻¹ := by
  refine ⟨?_,inv_mul_cancel₀ ne,mul_inv_cancel₀ ne⟩
  rw [star_mul,star_inv₀,star_ofNat,star_sub,star_add,star_star,← H.symm,
    (Commute.ofNat_left 2 _).inv_left₀.eq,← add_mul,
    show H.h w w + z - star z + (H.h w w + star z - z) = H.h w w * 2 by rw [mul_two]; abel,
    mul_inv_cancel_right₀ two_ne_zero]

section
variable [Ring A] [StarRing A] (f : D →+* A) {K : Form A (I → A)}
    (compat : ∀ u v, K.h (f ∘ u) (f ∘ v) = f (H.h u v))

omit [CharZero D] in
theorem extend_step {w : I → D} {a c : D} (e : H.Parameter w a c) :
    (extendGroup f compat e.element).val.toLinearMap = K.step (f ∘ w) (f c) := by
  apply (Pi.basisFun A I).ext
  intro i
  rw [← basis_map f i,LinearEquiv.coe_coe,extendGroup_point,e.apply]
  change _ = f ∘ Pi.basisFun D I i - (K.h _ _ * f c) • (f ∘ w)
  rw [compat]
  funext j
  simp [Function.comp_def]

end

variable [NormedRing A] [CompleteSpace A] [StarRing A] [ContinuousStar A] [Nontrivial A]
    (f : D →+* A) {K : Form A (I → A)} (star_map : ∀ x, f (star x) = star (f x))
    (compat : ∀ u v, K.h (f ∘ u) (f ∘ v) = f (H.h u v))

include star_map in
theorem approximate_step (dense : DenseRange f)
    (ct : Continuous (fun v : (I → A) × (I → A) => K.h v.1 v.2))
    {w : I → A} {a c : A} (e : K.Parameter w a c) :
    (K.step w c : (I → A) → I → A) ∈ closure (Set.range fun g : H.group =>
      ((extendGroup f compat g).val : (I → A) → I → A)) := by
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
  let res := Prod.map (Pi.map fun _ : I => f) f
  have full : DenseRange res := (DenseRange.piMap fun _ => dense).prodMap dense
  apply mem_closure_iff_nhds.mpr
  intro U nU
  rw [← value] at nU
  obtain ⟨_,⟨mem,ne⟩,⟨v,z⟩,rfl⟩ := mem_closure_iff_nhds.mp (full (w,a)) _
    (inter_mem (cL nU) nz)
  have p : f ((H.h v v + z - star z) * (2 : D)⁻¹) = b (res (v,z)) := by
    rw [map_mul,map_sub,map_add,star_map,← compat]
    rfl
  have h := step_parameter (H := H) v z (fun q => ne (p.symm.trans (by rw [q,map_zero])))
  refine ⟨_,mem,h.element,?_⟩
  have t := extend_step f compat h
  rw [mapped_inverse,p] at t
  exact congrArg DFunLike.coe t

end
end ACSP.Hermitian
