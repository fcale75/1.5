import ACSP.LocalNormKernel

/-! # A nontrivial quadratic character trivial on units detects valuation parity -/
namespace ACSP.QuadraticForms
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum FiniteIdeles Hecke LocalGroups TwoLines
open LocalQuaternion LocalInertia IsUltrametricDist
open scoped NumberField.AdeleRing Classical
attribute [local instance] Hermitian.PrimeTopology.field Hermitian.PrimeTopology.charZero
  LocalInertia.closureNorm LocalInertia.ultra FiniteIdeles.proper
variable {F : Type} [Field F] [NumberField F] {q : HeightOneSpectrum (𝓞 F)}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Ad" => 𝔸ᶠ[F]ˣ
local notation "K" => q.adicCompletion F
local notation "Ω" => AlgebraicClosure (q.adicCompletion F)
local notation "ι" => algebraMap K Ω

theorem trivial_even {ρ : (q.adicCompletion F)ˣ →* C2}
    (triv : ∀ x : (K)ˣ, ‖x.val‖ = 1 → ρ x = 1) {y : (q.adicCompletion F)ˣ}
    (h : SquareSize y.val) : ρ y = 1 := by
  obtain ⟨a,e⟩ := h
  have na : a ≠ 0 := by
    rintro rfl
    simp [y.ne_zero] at e
  let x := Units.mk0 a na
  have sq : ρ x ^ 2 = 1 := (by decide : ∀ z : C2, z^2 = 1) _
  have m : ‖(y / x^2).val‖ = 1 := by
    rw [Units.val_div_eq_div_val,norm_div,Units.val_pow_eq_pow_val,norm_pow]
    exact div_eq_of_eq_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr na)) (by rw [one_mul]; exact e)
  have t := triv _ m
  rwa [map_div,map_pow,sq,div_one] at t

theorem trivial_units_iff {ρ : (q.adicCompletion F)ˣ →* C2} (ne : ∃ x, ρ x ≠ 1) :
    (∀ x : (K)ˣ, ‖x.val‖ = 1 → ρ x = 1) ↔ (∀ x, ρ x = 1 → SquareSize x.val) := by
  constructor
  · rintro h x hx
    obtain ⟨y,hy⟩ := ne
    rcases parity q y.ne_zero x.ne_zero with e|e|e
    · exact (hy (trivial_even h e)).elim
    · exact e
    have k : SquareSize (x/y).val := by rwa [Units.val_div_eq_div_val]
    have t := trivial_even h k
    rw [map_div,div_eq_one,hx] at t
    exact (hy t.symm).elim
  intro h x hx
  obtain ⟨π,hπ⟩ := odd_size q
  have nz : π ≠ 0 := fun e => hπ ⟨0,by simp [e]⟩
  let y := Units.mk0 π nz
  have ny : ρ y ≠ 1 := fun t => hπ (h y t)
  by_contra bad
  obtain ⟨a,ha⟩ := h (x*y) (by rw [map_mul]; exact quadratic_mul bad ny)
  rw [Units.val_mul,norm_mul,hx,one_mul] at ha
  exact hπ ⟨a,ha⟩

end
end ACSP.QuadraticForms
