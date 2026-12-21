import ACSP.SphericalQuadratic

/-! # The two diagonal characters from a single eigenline -/
namespace ACSP.ClassSet.Neighbor
open Matrix SplitCoordinates Weil Filter
noncomputable section
variable {P k X : Type} [Field P] [Field k] [AddCommGroup X] [Module k X]
    {O : Subring P} (ρ : GL (Fin 2) P →* X ≃ₗ[k] X)

variable (D : Pˣ →* X ≃ₗ[k] X) (f : X →ₗ[k] k)

def onLine : Subgroup Pˣ where
  carrier := {u | ∃ d : kˣ, ∀ y, f (D u y) = d.val * f y}
  one_mem' := ⟨1,fun y => by simp⟩
  mul_mem' := by
    rintro a b ⟨d,h⟩ ⟨e,g⟩
    exact ⟨d*e,fun y => by rw [map_mul,LinearEquiv.mul_apply,h,g,Units.val_mul,mul_assoc]⟩
  inv_mem' := by
    rintro a ⟨d,h⟩
    refine ⟨d⁻¹,fun y => ?_⟩
    have z := h (D a⁻¹ y)
    rw [← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one] at z
    change f y = d.val * f (D a⁻¹ y) at z
    rw [z,← mul_assoc,← Units.val_mul,inv_mul_cancel,Units.val_one,one_mul]

theorem character (nf : f ≠ 0) (all : ∀ u, u ∈ onLine D f) :
    ∃ χ : Pˣ →* kˣ, ∀ u y, f (D u y) = (χ u).val * f y := by
  choose d h using (show ∀ u, ∃ d : kˣ, ∀ y, f (D u y) = d.val * f y from all)
  obtain ⟨y,hy⟩ : ∃ y, f y ≠ 0 := by
    by_contra! z
    exact nf (LinearMap.ext z)
  refine ⟨⟨⟨d,Units.ext (mul_right_cancel₀ hy ?_)⟩,fun u v =>
    Units.ext (mul_right_cancel₀ hy ?_)⟩,h⟩
  · rw [← h,map_one,Units.val_one,one_mul]
    rfl
  rw [← h,map_mul,LinearEquiv.mul_apply,h,h,Units.val_mul,mul_assoc]

theorem character_uniformizer (nf : f ≠ 0) (π : Pˣ)
    (gen : ∀ a : Pˣ, ∃ n : ℤ, ∃ u : Pˣ, u.val ∈ O ∧ u.inv ∈ O ∧ a = π^n*u)
    (units : ∀ u : Pˣ, u.val ∈ O → u.inv ∈ O → ∀ y, f (D u y) = f y)
    (t : k) (eig : ∀ y, f (D π y) = t * f y) :
    ∃ χ : Pˣ →* kˣ, ∀ u y, f (D u y) = (χ u).val * f y := by
  have nt : t ≠ 0 := by
    intro z
    apply nf
    apply LinearMap.ext
    intro y
    obtain ⟨w,rfl⟩ := (D π).surjective y
    rw [eig,z,zero_mul]
    rfl
  have hp : π ∈ onLine D f := ⟨Units.mk0 _ nt,eig⟩
  apply character D f nf
  intro a
  obtain ⟨n,u,hu,hv,rfl⟩ := gen a
  exact (onLine D f).mul_mem ((onLine D f).zpow_mem hp n)
    ⟨1,fun y => by rw [units u hu hv,Units.val_one,one_mul]⟩

theorem borel_of_characters (nf : f ≠ 0) (hf : invariant ρ f)
    (central : ∀ a : Pˣ, ∃ c : kˣ, ∀ y,
      ρ (GeneralLinearGroup.scalar (Fin 2) a) y = c.val • y)
    (χ : Pˣ →* kˣ) (hχ : ∀ a y, f (ρ (scaling P a) y) = (χ a).val * f y) :
    Nonempty (BorelTest (MonoidHom.id (GL (Fin 2) P)) ρ) := by
  let C := ρ.comp (GeneralLinearGroup.scalar (Fin 2))
  have all (a : Pˣ) : a ∈ onLine C f := by
    obtain ⟨c,h⟩ := central a
    exact ⟨c,fun y => by rw [show C a y = _ from h y,map_smul,smul_eq_mul]⟩
  obtain ⟨ω,hω⟩ := character C f nf all
  refine ⟨⟨f,nf,χ,ω / χ,?_⟩⟩
  intro g a b z e d y
  change f (ρ g y) = _
  rw [triangular z e d,map_mul,LinearEquiv.mul_apply,hf _ _,map_mul,LinearEquiv.mul_apply]
  change f (C b (ρ (scaling P (a/b)) y)) = _
  rw [hω,hχ,map_div,MonoidHom.div_apply,Units.val_div_eq_div_val,Units.val_div_eq_div_val]
  ring

end
end ACSP.ClassSet.Neighbor
