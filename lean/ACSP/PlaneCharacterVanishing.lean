import ACSP.PlaneFirstRow
import ACSP.PlaneCharacterAction

/-! # Quadratic characters on an anisotropic rational plane

A similitude with prescribed first row puts the axis of an elementary
isometry on the first coordinate. Invariance then reduces the character
to the calculation with four blocks. -/
namespace ACSP.Hermitian.QuaternionModel.PlaneClifford
open Matrix NumberField QuadraticForms
open scoped Matrix
noncomputable section
variable {F D : Type} [Field F] [DivisionRing D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D) {d : Fˣ}
local notation "ι" => algebraMap F D
local notation "L" => B.hermitian ![d,1]
local notation "G" => isom d.val D
local notation "e₀" => (Pi.single (0 : Fin 2) (1 : D))
local notation "e₁" => (Pi.single (1 : Fin 2) (1 : D))

variable [NumberField F] [IsTotallyReal F] [CharZero D]
    (hd : B.definite) (σ : F →+* ℝ)
    (pos : ∀ τ : F →+* ℝ, τ ≠ σ → 0 < τ d.val)
    (an : ∀ w : Fin 2 → D, w ≠ 0 → (B.hermitian ( ![d,1] : Fin 2 → Fˣ)).h w w ≠ 0)
    {T : Type} [CommGroup T]

include hd σ pos an in
theorem invariant_trivial {χ : G →* T} (inv : Invariant χ) : χ = 1 := by
  have steps : HasSteps (χ.ker.map (rows B d)) := by
    intro w a c h
    by_cases wz : w = 0
    · have id : h.element = 1 := by
        apply Subtype.ext
        apply LinearEquiv.ext
        intro x
        rw [h.apply,wz,smul_zero,sub_zero]
        rfl
      rw [id]
      exact Subgroup.one_mem _
    obtain ⟨A,m,first⟩ := first_row B w (an w wz)
    obtain ⟨g,eg⟩ := rows_onto B h.element
    refine ⟨g,MonoidHom.mem_ker.mpr ?_,eg⟩
    have orth : (L).h (e₁ ᵥ* A.val) w = 0 := by
      obtain ⟨t,_,p⟩ := m
      rw [← first,change_pairing B p]
      simp [hermitian,Fin.sum_univ_two]
    have f : (e₁ ᵥ* A.val) ᵥ* g.val.inv = e₁ ᵥ* A.val := by
      change (rows B d g).val (e₁ ᵥ* A.val) = _
      rw [eg,h.apply,orth,zero_mul,zero_smul,sub_zero]
    have fix : e₁ ᵥ* (action m g⁻¹).val.val = e₁ := by
      change e₁ ᵥ* (A.val * g.val.inv * A.inv) = e₁
      rw [← vecMul_vecMul,← vecMul_vecMul,f,vecMul_vecMul,A.val_inv,vecMul_one]
    obtain ⟨u,one,e⟩ := fixes_diagonal B (g := action m g⁻¹) fix
    obtain ⟨r,hr,er⟩ := inv.kill_turn B hd d.ne_zero σ pos one
    have same : action m g⁻¹ = r := Subtype.ext (Units.ext (e.trans er.symm))
    rwa [← same,inv m,map_inv,inv_eq_one] at hr
  have all := steps.full
  ext g
  have h : rows B d g ∈ χ.ker.map (rows B d) := by rw [all]; trivial
  obtain ⟨x,hx,e⟩ := h
  exact rows_injective B e ▸ MonoidHom.mem_ker.mp hx

include hd σ pos an in
theorem no_quadratic [Finite ((L).group →* T)] (two : ∀ x : T, x*x = 1)
    (f : (L).group →* T) : f = 1 := by
  let e : G ≃* (L).group := MulEquiv.ofBijective (rows B d) ⟨rows_injective B,rows_onto B⟩
  have : Finite (G →* T) := Finite.of_injective
    (fun χ : G →* T => χ.comp e.symm.toMonoidHom) (by
      intro χ ψ he
      ext g
      have h := DFunLike.congr_fun he (e g)
      simpa using h)
  by_contra nz
  have n : f.comp (rows B d) ≠ 1 := by
    intro h
    apply nz
    ext x
    obtain ⟨g,rfl⟩ := rows_onto B x
    exact DFunLike.congr_fun h g
  obtain ⟨χ,ne,inv⟩ := invariant_exists B two n
  exact ne (invariant_trivial B hd σ pos an inv)


end
end ACSP.Hermitian.QuaternionModel.PlaneClifford
