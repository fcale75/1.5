import ACSP.HurwitzThreePlanes

/-! # Verifying the one-coordinate hypothesis on generators

Only the shears in one coordinate and its Fourier transform are
needed. Their products still act independently on each parallel
line, by composition of the one-variable maps.
-/
namespace ACSP.Hurwitz.ProductCohomology
open Module
noncomputable section

variable {A B C F k : Type} [Group A] [Group B] [Group C] [Field F] [Field k]
    (ρ : A →* Functions F k ≃ₗ[k] Functions F k) (i : Fin 3)

def actsAlong (g : A) : Prop :=
  ∃ m : (F → k) →ₗ[k] (F → k), ∀ f x,
    ρ g f x = m (fun t => f (Function.update x i t)) (x i)

def alongMonoid : Submonoid A where
  carrier := {g | actsAlong ρ i g}
  one_mem' := by
    refine ⟨LinearMap.id,?_⟩
    intro f x
    rw [map_one]
    change f x = f (Function.update x i (x i))
    rw [Function.update_eq_self]
  mul_mem' := by
    rintro a b ⟨m,hm⟩ ⟨n,hn⟩
    refine ⟨m.comp n,?_⟩
    intro f x
    rw [map_mul,LinearEquiv.mul_apply,hm,LinearMap.comp_apply]
    have eq : (fun t => ρ b f (Function.update x i t)) =
        n (fun t => f (Function.update x i t)) := by
      funext t
      rw [hn]
      simp only [Function.update_idem,Function.update_self]
    rw [eq]

variable [Fintype F] (ψ : F → kˣ)

def fourierLinear : (F → k) →ₗ[k] (F → k) where
  toFun := Residue.fourier ψ
  map_add' x y := by
    funext t
    simp [Residue.fourier,mul_add,Finset.sum_add_distrib]
  map_smul' a x := by
    funext t
    simp only [Residue.fourier,Pi.smul_apply,RingHom.id_apply,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [smul_comm]

theorem plane_generators (nt : ∃ a, ψ a ≠ 1) (n : F → A) (w : A)
    (generate : Submonoid.closure (insert w (Set.range n)) = ⊤)
    (shear : ∀ t f x, ρ (n t) f x = (ψ (t * (x i)^2) : k) * f x)
    (fourier : ∀ f, ρ w f = partialFourier ψ i f) : Plane ρ i := by
  refine ⟨?_,fixed_zero ρ i ψ nt (fun t => ⟨n t,shear t⟩) ⟨w,fourier⟩⟩
  have le : Submonoid.closure (insert w (Set.range n)) ≤ alongMonoid ρ i := by
    apply Submonoid.closure_le.mpr
    rintro g (rfl | ⟨t,rfl⟩)
    · refine ⟨fourierLinear ψ,?_⟩
      intro f x
      rw [fourier]
      rfl
    refine ⟨LinearMap.pi (fun a : F =>
      (ψ (t*a^2) : k) • (LinearMap.proj a : (F → k) →ₗ[k] k)),?_⟩
    intro f x
    rw [shear]
    change _ = (ψ (t*(x i)^2) : k) * f (Function.update x i (x i))
    rw [Function.update_eq_self]
  rw [generate] at le
  have all (g : A) : actsAlong ρ i g := le (Submonoid.mem_top g)
  choose m hm using all
  exact ⟨m,hm⟩

end
end ACSP.Hurwitz.ProductCohomology
