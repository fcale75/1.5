import ACSP.InvariantSign

/-!
# Invariant characters with arbitrary field coefficients

An additive character of the field to the rational circle can detect any
specified nonzero value. This avoids a choice of basis of the image.
-/
namespace ACSP.Kernel
open Characters
noncomputable section
variable {C E : Type*} [Group C] [TopologicalSpace C] [Group E] [MulDistribMulAction E C]
    [ContinuousConstSMul E C] {κ : C →* Multiplicative (ZMod 2)}
    {k : Type*} [Field k]

theorem Metaplectic.vanish (h : Metaplectic E κ) {f : V C k}
    (inv : f ∈ invariants E C k) (x : C) (zero : κ x = 1) : f.val x = 0 := by
  by_contra ne
  obtain ⟨χ,z⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero ne
  let g : k →+ Tor := χ
  apply z
  refine h (g ∘ f.val) (fun a b => ?_) (f.property.2.comp g) (fun a y => ?_) x zero
  · simp only [Function.comp_apply,f.property.1,map_add]
  have e := congrArg (fun t : V C k => t.val y) (inv a⁻¹)
  simp only [onV_apply,inv_inv] at e
  exact congrArg g e

theorem Metaplectic.same (h : Metaplectic E κ) {f : V C k}
    (inv : f ∈ invariants E C k) {x y : C} (e : κ x = κ y) : f.val x = f.val y := by
  have v := h.vanish inv (x*y⁻¹) (by rw [map_mul,map_inv,e,mul_inv_cancel])
  rwa [f.property.1,at_inv,← sub_eq_add_neg,sub_eq_zero] at v

theorem Metaplectic.odd (h : Metaplectic E κ) (k : Type*) [Field k] (ne : (2:k) ≠ 0) :
    invariants E C k = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f inv
  apply Subtype.ext
  funext x
  have bit : ∀ a : Multiplicative (ZMod 2), a*a = 1 := by decide
  have v := h.vanish inv (x*x) (by rw [map_mul,bit])
  rw [f.property.1,← two_mul] at v
  exact (mul_eq_zero.mp v).resolve_left ne

variable (k : Type*) [Field k] [CharP k 2]

def signCharacter (κ : C →* Multiplicative (ZMod 2)) (c : Continuous κ) : V C k :=
  let ι := ZMod.castHom (dvd_refl 2) k
  ⟨fun x => ι (κ x).toAdd,fun x y => by simp only [map_mul,toAdd_mul,map_add],
    ((IsLocallyConstant.iff_continuous κ).mpr c).comp (fun a => ι a.toAdd)⟩

theorem sign_nonzero (c : Continuous κ) (onto : Function.Surjective κ) :
    signCharacter k κ c ≠ 0 := by
  obtain ⟨x,hx⟩ := onto (Multiplicative.ofAdd 1)
  intro h
  have e := congrArg (fun t : V C k => t.val x) h
  change (ZMod.castHom (dvd_refl 2) k) (κ x).toAdd = 0 at e
  rw [hx,toAdd_ofAdd,map_one] at e
  exact one_ne_zero e

theorem Metaplectic.line (h : Metaplectic E κ) (c : Continuous κ)
    (onto : Function.Surjective κ) (fixed : ∀ g : E, ∀ x, κ (g • x) = κ x) :
    invariants E C k = Submodule.span k {signCharacter k κ c} := by
  apply le_antisymm
  · intro f inv
    obtain ⟨y,hy⟩ := onto (Multiplicative.ofAdd 1)
    apply Submodule.mem_span_singleton.mpr
    refine ⟨f.val y,?_⟩
    apply Subtype.ext
    funext x
    change f.val y * (ZMod.castHom (dvd_refl 2) k) (κ x).toAdd = f.val x
    have bit : ∀ a : Multiplicative (ZMod 2), a = 1 ∨ a = Multiplicative.ofAdd 1 := by decide
    rcases bit (κ x) with z | z
    · rw [z, toAdd_one,map_zero,mul_zero,h.vanish inv x z]
    rw [z,toAdd_ofAdd,map_one,mul_one]
    exact h.same inv (hy.trans z.symm)
  apply Submodule.span_le.mpr
  rintro _ rfl
  intro g
  apply Subtype.ext
  funext x
  rw [onV_apply]
  simp only [signCharacter,fixed]

end
end ACSP.Kernel
