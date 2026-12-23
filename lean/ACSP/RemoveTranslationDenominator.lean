import ACSP.TranslationCoefficients

/-! # Removing a common denominator by translation

If d clears all right translates of b, then d(xy)b(x) is regular in x
for each fixed y. Write d(xy) as a finite sum of products. A linear
projection onto the regular functions replaces the x-coefficients by
regular ones without changing the sum. Now set y = x⁻¹z with d(z) ≠ 0. -/
namespace ACSP.GenericPoint
noncomputable section
variable {G : Type} [Group G] (A : Subalgebra ℚ (G → ℚ))
set_option maxHeartbeats 1700000

theorem remove (h : stable A) (d : A) (nz : d ≠ 0) (b : G → ℚ)
    (clear : ∀ y, (fun x => d.val x * b (x*y)) ∈ A) : b ∈ A := by
  obtain ⟨z,hz⟩ : ∃ z, d.val z ≠ 0 := by
    by_contra! e
    exact nz (Subtype.ext (funext e))
  obtain ⟨I,i,a,c,e⟩ := (h _ d.property).1
  obtain ⟨p,hp⟩ := A.toSubmodule.subtype.exists_leftInverse_of_injective A.toSubmodule.ker_subtype
  let u := fun j => p ((a j).val * b)
  have point (x y : G) :
      d.val (x*y) * b x = ∑ j, (c j).val y * (u j).val x := by
    let w : G → ℚ := fun t => d.val (t*y) * b t
    have hw : w ∈ A := by
      simpa only [mul_inv_cancel_right,w] using translate A h _ (clear y⁻¹) y
    have pe : p w = ⟨w,hw⟩ := DFunLike.congr_fun hp (⟨w,hw⟩ : A.toSubmodule)
    have ew : w = ∑ j, (c j).val y • ((a j).val * b) := by
      funext t
      simp only [w,e,Finset.sum_apply,Finset.sum_mul,Pi.smul_apply,Pi.mul_apply,smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ => by rw [mul_comm _ ((c j).val y),mul_assoc]
    change w x = _
    calc
      _ = (p w).val x := by rw [pe]
      _ = _ := by rw [ew,map_sum];simp [u]
  have eq : d.val z • b =
      ∑ j, (fun x => (c j).val (x⁻¹*z)) * (u j).val := by
    funext x
    simpa only [mul_inv_cancel_left,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,Pi.mul_apply]
      using point x (x⁻¹*z)
  have mem : d.val z • b ∈ A := by
    rw [eq]
    exact A.sum_mem fun j _ => A.mul_mem (h _ (translate A h _ (c j).property z)).2 (u j).property
  simpa only [inv_smul_smul₀ hz] using A.smul_mem mem (d.val z)⁻¹


theorem equal (B : Subalgebra ℚ (G → ℚ)) (ha : stable A) (hb : stable B)
    (ab : A ≤ B) (ep : determined (Subalgebra.inclusion ab).toRingHom) : B = A := by
  let : Algebra A B := (Subalgebra.inclusion ab).toAlgebra
  refine le_antisymm ?_ ab
  intro b h
  obtain ⟨I,i,a,c,e⟩ := (hb _ h).1
  have : IsReduced A := isReduced_of_injective A.val Subtype.val_injective
  obtain ⟨d,nz,hd⟩ := common (A := A) (B := B) ep Finset.univ a
  apply remove A ha d nz b
  intro y
  have eq : (fun x => d.val x * b (x*y)) = ∑ j, (c j).val y • (d.val * (a j).val) := by
    funext x
    simp only [e,Finset.mul_sum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [← mul_assoc,mul_comm _ ((c j).val y)]
  rw [eq]
  apply A.sum_mem
  intro j hj
  obtain ⟨t,ht⟩ := hd j hj
  have he : d.val * (a j).val = t.val := congrArg Subtype.val ht
  rw [he]
  exact A.smul_mem t.property _

end
end ACSP.GenericPoint
