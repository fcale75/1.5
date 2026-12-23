import ACSP.HurwitzAxisRetraction

/-!
# Low degree cohomology of the three plane factors

The only one-variable input is the absence of fixed vectors. A
diagonal shear forces support on the zero slice. Partial Fourier
transform moves any such nonzero function off that slice.
-/
namespace ACSP.Hurwitz.ProductCohomology
open Module
noncomputable section

variable {A B C F k : Type} [Group A] [Group B] [Group C] [Field F] [Field k]
    (ρ : A →* Functions F k ≃ₗ[k] Functions F k) (i : Fin 3)

variable [Fintype F]

theorem fixed_zero (ψ : F → kˣ) (nt : ∃ a, ψ a ≠ 1)
    (shear : ∀ t : F, ∃ g, ∀ f x, ρ g f x = (ψ (t * (x i)^2) : k) * f x)
    (fourier : ∃ w, ∀ f, ρ w f = partialFourier ψ i f) : NoFixed ρ := by
  classical
  intro f fix
  have off (x : Space F) (hx : x i ≠ 0) : f x = 0 := by
    obtain ⟨a,ha⟩ := nt
    obtain ⟨g,hg⟩ := shear (a/(x i)^2)
    have t := hg f x
    rw [fix,div_mul_cancel₀ _ (pow_ne_zero _ hx)] at t
    have h : (ψ a : k) ≠ 1 := fun u => ha (Units.ext u)
    have z : ((ψ a : k)-1) * f x = 0 := by rw [sub_mul,← t,one_mul,sub_self]
    exact (mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr h)
  funext x
  by_cases hx : x i ≠ 0
  · exact off x hx
  have zi : x i = 0 := not_not.mp hx
  let y := Function.update x i 1
  obtain ⟨w,hw⟩ := fourier
  have h := congrFun (hw f) y
  rw [fix,off y (by simp [y]),partialFourier,Residue.fourier,Finset.sum_eq_single 0] at h
  · have eq : Function.update y i 0 = x := by
      unfold y
      rw [Function.update_idem,← zi,Function.update_eq_self]
    rw [eq,smul_eq_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (Units.ne_zero _)
  · intro t _ ne
    rw [off _ (by simpa using ne),smul_zero]
  simp

structure Plane : Prop where
  axis : Along ρ i
  free : NoFixed ρ

omit [Field F] [Fintype F] in
theorem first_factor (σ : A × B →* Functions F k ≃ₗ[k] Functions F k)
    (f : NoFixed (σ.comp left)) : NoFixed σ := by
  intro v h
  exact f v (fun g => h (left g))

omit [Field F] in
theorem two_planes (σ : A × B →* Functions F k ≃ₗ[k] Functions F k)
    (j : Fin 3) (ne : i ≠ j) (a : Plane (σ.comp left) i) (b : Plane (σ.comp right) j) :
    FirstZero σ := by
  obtain ⟨P,r⟩ := axis_inverse _ _ a.axis a.free
  exact first_zero σ ⟨retract i P,r,retract_commutes i _ _ b.axis ne P⟩ b.free

omit [Field F] in
theorem three_planes (σ : A × B × C →* Functions F k ≃ₗ[k] Functions F k)
    (a : Plane (σ.comp left) 0)
    (b : Plane ((σ.comp right).comp left) 1)
    (c : Plane ((σ.comp right).comp right) 2) :
    NoFixed σ ∧ FirstZero σ ∧ SecondZero σ := by
  obtain ⟨P,r⟩ := axis_inverse _ _ a.axis a.free
  let τ := σ.comp (right : B × C →* A × B × C)
  have comm (g : B × C) (x : A → Functions F k) :
      retract 0 P (fun t => τ g (x t)) = τ g (retract 0 P x) := by
    rcases g with ⟨s,t⟩
    rw [← decompose,map_mul]
    have h := retract_commutes 0 (τ.comp left) 1 b.axis (by decide) P s
      (fun u => τ (right t) (x u))
    have l := retract_commutes 0 (τ.comp right) 2 c.axis (by decide) P t x
    simp only [MonoidHom.comp_apply] at h l
    rw [l] at h
    exact h
  let q : Retraction σ := ⟨retract 0 P,r,comm⟩
  have f := first_factor τ b.free
  exact ⟨no_fixed σ q,first_zero σ q f,second_zero σ q f (two_planes 1 τ 2 (by decide) b c)⟩

end
end ACSP.Hurwitz.ProductCohomology
