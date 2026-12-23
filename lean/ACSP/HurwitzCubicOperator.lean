import ACSP.HurwitzCharacterAction

/-!
# Removing the cubic character from a product action

The operator is the action of the inverse of the distinguished
generator. Its t-eigenspace therefore carries the inverse cubic
character, in accordance with the convention on cohomology.
-/
namespace ACSP.Hurwitz.LevelSpace
open Module Module.End Words
noncomputable section
variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : C₃ × G →* V ≃ₗ[k] V) (t : k)

def operator : Module.End k V := (ρ (unit⁻¹,1)).toLinearMap

theorem operator_cube (v : V) :
    operator ρ (operator ρ (operator ρ v)) = v := by
  change ρ (unit⁻¹,1) (ρ (unit⁻¹,1) (ρ (unit⁻¹,1) v)) = v
  rw [← LinearEquiv.mul_apply,← LinearEquiv.mul_apply,← map_mul,← map_mul,mul_assoc,
    show ((unit⁻¹,(1:G)) * ((unit⁻¹,1) * (unit⁻¹,1))) = 1 by
      exact Prod.ext (by change unit⁻¹ * (unit⁻¹ * unit⁻¹) = 1; decide) (by simp),
    map_one]
  rfl

abbrev part := eigenspace (operator ρ) t

theorem stable_part (g : G) (v : part ρ t) : ρ (1,g) v.val ∈ part ρ t := by
  apply mem_eigenspace_iff.mpr
  have h : ρ (unit⁻¹,1) v.val = t • v.val := mem_eigenspace_iff.mp v.property
  change ρ (unit⁻¹,1) (ρ (1,g) v.val) = _
  rw [← LinearEquiv.mul_apply,← map_mul,
    show ((unit⁻¹,(1:G)) * (1,g)) = (1,g) * (unit⁻¹,1) by simp [Prod.mk_mul_mk],
    map_mul,LinearEquiv.mul_apply,h,map_smul]

def remaining : G →* (part ρ t) ≃ₗ[k] (part ρ t) where
  toFun g := {
    toFun := fun v => ⟨_,stable_part ρ t g v⟩
    invFun := fun v => ⟨_,stable_part ρ t g⁻¹ v⟩
    map_add' := fun x y => Subtype.ext (map_add (ρ (1,g)) x.val y.val)
    map_smul' := fun r x => Subtype.ext (map_smul (ρ (1,g)) r x.val)
    left_inv := by
      intro x
      apply Subtype.ext
      change ρ (1,g⁻¹) (ρ (1,g) x.val) = x.val
      rw [← LinearEquiv.mul_apply,← map_mul,show ((1:C₃),g⁻¹)*(1,g) = 1 by simp,map_one]
      rfl
    right_inv := by
      intro x
      apply Subtype.ext
      change ρ (1,g) (ρ (1,g⁻¹) x.val) = x.val
      rw [← LinearEquiv.mul_apply,← map_mul,show ((1:C₃),g)*(1,g⁻¹) = 1 by simp,map_one]
      rfl }
  map_one' := by
    apply LinearEquiv.ext
    intro x
    apply Subtype.ext
    change ρ 1 x.val = x.val
    rw [map_one]
    rfl
  map_mul' g h := by
    apply LinearEquiv.ext
    intro x
    apply Subtype.ext
    change ρ (1,g*h) x.val = ρ (1,g) (ρ (1,h) x.val)
    rw [← LinearEquiv.mul_apply,← map_mul,Prod.mk_mul_mk,one_mul]

theorem remaining_apply (c : C₃) (g : G) (v : part ρ t) :
    (remaining ρ t g v).val = t^c.toAdd.val • ρ (c,g) v.val := by
  have powers (n : ℕ) : ρ ((unit⁻¹,(1:G))^n) v.val = t^n • v.val := by
    induction n with
    | zero => rw [pow_zero,map_one,pow_zero,one_smul]; rfl
    | succ n ih =>
      have h : ρ (unit⁻¹,1) v.val = t • v.val := mem_eigenspace_iff.mp v.property
      rw [pow_succ',map_mul,LinearEquiv.mul_apply,ih,map_smul,h,← mul_smul,pow_succ]
  have e : unit^c.toAdd.val = c := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow,nsmul_eq_mul]
    change (c.toAdd.val : ZMod 3) * 1 = _
    rw [mul_one,ZMod.natCast_zmod_val]
  change ρ (1,g) v.val = _
  rw [← map_smul,← powers,← LinearEquiv.mul_apply,← map_mul,
    show (c,g) * (unit⁻¹,(1:G))^c.toAdd.val = (1,g) by
      apply Prod.ext <;> simp [inv_pow,e]]

end
end ACSP.Hurwitz.LevelSpace
