import ACSP.ThetaOrbit

/-!
# Rational action on the space of intertwiners

The rational action and the Weil representation conjugate translations
in the same way. Thus they act together on the set of intertwiners whose
values lie in a given stable subspace. If the two actions agree on the
integral vector for every such map then they agree everywhere.
-/
namespace ACSP.Theta
noncomputable section
variable {M k Y Z D : Type} [Field k] [AddCommGroup Y] [Module k Y]
    [AddCommGroup Z] [Module k Z] [Group D] {W : M → Y ≃ₗ[k] Y}
    {u : M → Z ≃ₗ[k] Z} {φ : Y} {T : Y →ₗ[k] Z} {E : Submodule k Z}
    {σ : D →* Y ≃ₗ[k] Y} {τ : D →* Z ≃ₗ[k] Z}

def Transport (W : M → Y ≃ₗ[k] Y) (u : M → Z ≃ₗ[k] Z)
    (σ : D →* Y ≃ₗ[k] Y) (τ : D →* Z ≃ₗ[k] Z) :=
  ∀ d : D, ∀ m, ∃ n, (∀ f, σ d (W m f) = W n (σ d f)) ∧
    (∀ z, τ d (u m z) = u n (τ d z))

def move (σ : D →* Y ≃ₗ[k] Y) (τ : D →* Z ≃ₗ[k] Z) (d : D) (T : Y →ₗ[k] Z) :
    Y →ₗ[k] Z := (τ d).toLinearMap.comp (T.comp (σ d⁻¹).toLinearMap)

theorem move_apply (d : D) (f : Y) : move σ τ d T f = τ d (T (σ d⁻¹ f)) := rfl

theorem move_mul (d e : D) : move σ τ (d*e) T = move σ τ d (move σ τ e T) := by
  apply LinearMap.ext
  intro f
  simp only [move_apply,mul_inv_rev,map_mul,LinearEquiv.mul_apply]

theorem move_one : move σ τ 1 T = T := by
  apply LinearMap.ext
  intro f
  simp [move_apply]

theorem moved (c : Transport W u σ τ) (d : D) (h : Intertwines W u T) :
    Intertwines W u (move σ τ d T) := by
  intro m f
  obtain ⟨n,y,z⟩ := c d⁻¹ m
  rw [move_apply,y,h,move_apply]
  apply (τ d⁻¹).injective
  rw [z,← LinearEquiv.mul_apply (τ d⁻¹) (τ d),← LinearEquiv.mul_apply (τ d⁻¹) (τ d),
    ← map_mul,inv_mul_cancel,map_one]
  rfl

theorem eq_of_ball (c : Transport W u σ τ) (cy : Cyclic W φ) (h : Intertwines W u T)
    (d : D) (s : σ d φ = φ) (t : τ d (T φ) = T φ) : move σ τ d T = T := by
  apply unique cy (moved c d h) h
  have a : σ d⁻¹ φ = φ := by
    apply (σ d).injective
    rw [← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one,s]
    rfl
  rw [move_apply,a,t]

theorem equivariant (d : D) (h : move σ τ d T = T) (f : Y) :
    τ d (T f) = T (σ d f) := by
  have e := LinearMap.congr_fun h (σ d f)
  rw [move_apply,← LinearEquiv.mul_apply,← map_mul,inv_mul_cancel,map_one] at e
  exact e

def kernel (W : M → Y ≃ₗ[k] Y) (u : M → Z ≃ₗ[k] Z)
    (σ : D →* Y ≃ₗ[k] Y) (τ : D →* Z ≃ₗ[k] Z) (E : Submodule k Z) :
    Subgroup D where
  carrier := {d | ∀ T, Intertwines W u T → (∀ y, T y ∈ E) → move σ τ d T = T}
  one_mem' := fun _ _ _ => move_one
  mul_mem' := by
    intro d e hd he T hT heT
    rw [move_mul,he T hT heT,hd T hT heT]
  inv_mem' := by
    intro d hd T hT heT
    conv_lhs => arg 4; rw [← hd T hT heT]
    rw [← move_mul,inv_mul_cancel,move_one]

theorem normal (c : Transport W u σ τ) (stable : ∀ d z, z ∈ E → τ d z ∈ E) :
    (kernel W u σ τ E).Normal := by
  constructor
  intro d hd g T hT heT
  rw [move_mul,move_mul,hd _ (moved c g⁻¹ hT)
    (fun y => stable g⁻¹ _ (heT (σ (g⁻¹)⁻¹ y))),← move_mul,mul_inv_cancel,move_one]

theorem values (cy : Cyclic W φ) (h : Intertwines W u T)
    (init : T φ ∈ E) (stable : ∀ m z, z ∈ E → u m z ∈ E) (y : Y) : T y ∈ E := by
  have le : Submodule.span k (Set.range fun m => W m φ) ≤ E.comap T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨m,rfl⟩
    exact Submodule.mem_comap.mpr ((h m φ).symm ▸ stable m _ init)
  rw [show Submodule.span k (Set.range fun m => W m φ) = ⊤ from cy] at le
  exact le (Submodule.mem_top (x := y))

end
end ACSP.Theta
