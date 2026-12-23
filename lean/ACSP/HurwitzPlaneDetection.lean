import ACSP.HurwitzEvenCochains

/-!
# Detecting the coefficient by a central lift

Subtract the assumed primitive on the lattice from the primitive
on the three planes. The result is a genuine cocycle on the common
subgroup. Commuting with the central lift makes its value there
agree with the vector defining the symmetrized cocycle on the
outer plane, up to an invariant. Only the value at zero is needed.
-/
namespace ACSP.Hurwitz.Inflation
open ProductCohomology Module
noncomputable section

variable {G L P F k : Type} [Group G] [Group L] [Group P] [Field F] [Field k]

def DetectsOrigin (τ : P →* Functions F k ≃ₗ[k] Functions F k)
    (plane : Set (Space F)) : Prop :=
  ∀ f : Functions F k, (∀ g x, x ∈ plane → τ g f x = f x) → f 0 = 0

theorem detects [Fintype F] (τ : P →* Functions F k ≃ₗ[k] Functions F k)
    (plane : Set (Space F)) (i : Fin 3)
    (axis : ∀ t : F, Function.update (0 : Space F) i t ∈ plane)
    (ψ : F → kˣ) (nt : ∃ a, ψ a ≠ 1)
    (shear : ∀ t : F, ∃ g, ∀ f x, τ g f x = (ψ (t * (x i)^2) : k) * f x)
    (fourier : ∃ w, ∀ f, τ w f = partialFourier ψ i f) : DetectsOrigin τ plane := by
  classical
  intro f fix
  let y (t : F) := Function.update (0 : Space F) i t
  have off (t : F) (ht : t ≠ 0) : f (y t) = 0 := by
    obtain ⟨a,ha⟩ := nt
    obtain ⟨g,hg⟩ := shear (a/t^2)
    have e := hg f (y t)
    rw [fix g _ (axis t),show y t i = t from Function.update_self _ _ _,
      div_mul_cancel₀ _ (pow_ne_zero _ ht)] at e
    have z : ((ψ a : k)-1) * f (y t) = 0 := by rw [sub_mul,← e,one_mul,sub_self]
    exact (mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr (fun u => ha (Units.ext u)))
  obtain ⟨w,hw⟩ := fourier
  have h := congrFun (hw f) (y 1)
  rw [fix w _ (axis 1),off 1 one_ne_zero,partialFourier,Residue.fourier,Finset.sum_eq_single 0] at h
  · have eq : Function.update (y 1) i 0 = 0 := by
      unfold y
      rw [Function.update_idem]
      exact Function.update_eq_self _ _
    rw [eq,smul_eq_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (Units.ne_zero _)
  · intro t _ ne
    have e : Function.update (y 1) i t = y t := Function.update_idem _ _ _
    rw [e,off t ne,smul_zero]
  simp

variable [CharP k 2] (ρ : L →* Functions F k ≃ₗ[k] Functions F k)

theorem detect_coefficient (q : P →* L) (z : P) (central : ∀ g, z*g = g*z)
    (plane : Set (Space F)) (det : DetectsOrigin (ρ.comp q) plane)
    (neg : ∀ f x, x ∈ plane → ρ (q z) f x = f (-x))
    (d : L → Functions F k) (dz : d (q z) 0 = 0)
    (v : Functions F k) (hv : ∀ g, symmetrize F k (d g) = diff ρ g v)
    (a : P → Functions F k) (mem : ∀ g, a g ∈ S F k)
    (pull : ∀ g h, boundary ρ d (q g) (q h) = boundary (ρ.comp q) a g h) :
    v 0 = 0 := by
  let τ := ρ.comp q
  let u (g : P) := d (q g) - a g
  have one : One τ u := by
    intro g h
    have e := pull g h
    rw [boundary,boundary,← map_mul] at e
    change d (q (g*h)) - a (g*h) = d (q g) - a g + τ g (d (q h) - a h)
    rw [map_sub,sub_add_sub_comm]
    exact sub_eq_sub_iff_add_eq_add.mpr ((add_comm _ _).trans
      (sub_eq_sub_iff_add_eq_add.mp e).symm)
  have sym (g : P) : symmetrize F k (u g) = diff τ g v := by
    unfold u
    rw [map_sub,hv,(norm_zero _).mpr (mem g).2,sub_zero]
    rfl
  have van : (v - u z) 0 = 0 := by
    apply det
    intro g x hx
    have e := one z g
    rw [central,one _ _] at e
    have w : diff τ g (u z) = diff τ z (u g) := by
      unfold diff
      exact sub_eq_sub_iff_add_eq_add.mpr (by simpa only [add_comm] using e)
    have t : diff τ g (u z) x = diff τ g v x := by
      rw [w,← sym]
      change ρ (q z) (u g) x - u g x = u g x + u g (-x)
      rw [neg (u g) x hx,sub_eq_add_neg,CharTwo.neg_eq (u g x),add_comm]
    change τ g (v - u z) x = _
    rw [map_sub,Pi.sub_apply,Pi.sub_apply]
    rw [diff,diff,Pi.sub_apply,Pi.sub_apply,sub_eq_sub_iff_add_eq_add] at t
    rw [sub_eq_sub_iff_add_eq_add]
    exact t.symm.trans (add_comm _ _)
  simpa only [Pi.sub_apply,u,dz,(mem z).1,sub_zero] using van

end
end ACSP.Hurwitz.Inflation
