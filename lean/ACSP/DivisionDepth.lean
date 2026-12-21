import ACSP.TwistedDepth
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Field.Basic

/-!
# The first principal subgroup in a division algebra

Conjugation preserves the distance from one. Every translate of a
vector fixed by the principal norm-one subgroup is therefore fixed
by the same subgroup.
-/
namespace ACSP.ClassSet
open DoubleCoset
noncomputable section
variable {D K A N : Type} [NormedDivisionRing D] [Field K] [Group A] [TopologicalSpace A]
    [CommGroup N] {ν : Dˣ →* N} {j : Dˣ →* A} {d : Dˣ}

def principalUnits (D : Type) [NormedDivisionRing D] : Set Dˣ := {d | ‖d.val - 1‖ < 1}

theorem principal_conjugate (h : Dˣ) (hd : d ∈ principalUnits D) :
    h⁻¹*d*h ∈ principalUnits D := by
  change ‖(h⁻¹*d*h).val - 1‖ < 1
  have eq : (h⁻¹*d*h).val - 1 = h.val⁻¹ * (d.val - 1) * h.val := by
    rw [Units.val_mul,Units.val_mul,Units.val_inv_eq_inv_val,mul_sub,sub_mul,
        mul_one,inv_mul_cancel₀ h.ne_zero]
  rw [eq,norm_mul,norm_mul,norm_inv,mul_comm _ ‖h.val‖,← mul_assoc,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr h.ne_zero),one_mul]
  exact hd

theorem division_fixed (hd : d ∈ principalUnits D) (nd : ν d = 1)
    {f : A → K} (hf : f ∈ twistedDepth j ν (principalUnits D) K) :
    right K (j d) f = f := by
  suffices le : twistedDepth j ν (principalUnits D) K ≤
      ((right K (j d)).toLinearMap - LinearMap.id).ker from
    sub_eq_zero.mp (LinearMap.mem_ker.mp (le hf))
  apply twistedDepth_le
  intro v _ fix h
  apply LinearMap.mem_ker.mpr
  apply sub_eq_zero.mpr
  funext a
  change v (a*j d*j h) = v (a*j h)
  have hg : ν (h⁻¹*d*h) = 1 := by rw [map_mul,map_mul,nd,map_inv,mul_one,inv_mul_cancel]
  have e := fix _ (principal_conjugate h hd) hg (a*j h)
  rw [map_mul,map_mul,map_inv,← mul_assoc,← mul_assoc,mul_inv_cancel_right] at e
  exact e

theorem division_translate {Γ U : Subgroup A} (hd : d ∈ principalUnits D) (nd : ν d = 1)
    {f : Classes Γ U → K} (hf : f ∘ mk Γ U ∈ twistedDepth j ν (principalUnits D) K) :
    translate K Γ U (j d) f = f := by
  funext c
  have h := congrFun (division_fixed hd nd hf) c.out
  change f (mk Γ U (c.out*j d)) = f (mk Γ U c.out) at h
  rw [out_eq'] at h
  exact h

end
end ACSP.ClassSet
