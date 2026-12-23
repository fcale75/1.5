import ACSP.WhittakerSeparation

/-! # From multiplicity at most one to an injective Kirillov realization -/
namespace ACSP.ClassSet.Kirillov
open Matrix IsUltrametricDist
noncomputable section
variable {P : Type} [NontriviallyNormedField P]
local notation "G" => GL (Fin 2) P

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    {τ : GL (Fin 2) P →* Y ≃ₗ[ℂ] Y} {p : Pˣ}

open Picard Weil Topology Filter
open Frequency Multiplicative
variable {ψ : P →+ Additive ℂˣ}

def restriction (τ : G →* Y ≃ₗ[ℂ] Y) (L : Y →ₗ[ℂ] ℂ) : Y →ₗ[ℂ] (Pˣ → ℂ) where
  toFun x u := L (τ (torus u 1) x)
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

variable [IsUltrametricDist P] [ProperSpace P]
    [LocallyCompactSpace (GL (Fin 2) P)] [TotallyDisconnectedSpace (GL (Fin 2) P)]

theorem restriction_injective (sm : Smooth τ) (adm : Admissible τ)
    (ir : ∀ W, Stable τ W → W ≠ ⊥ → W = ⊤) (inf : ¬ FiniteDimensional ℂ Y)
    {t : ℕ} (nt : t ≠ 0) (small : ‖(t:P)‖ < 1)
    (lc : IsLocallyConstant ψ) (non : ∃ a, ψ a ≠ 0)
    (unique : multiplicityOne τ ψ) {L : Y →ₗ[ℂ] ℂ} (h : whittaker τ ψ L) (ne : L ≠ 0) :
    Function.Injective (restriction τ L) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x zero
  by_contra nx
  obtain ⟨T,u,w,nz⟩ := separate sm adm ir inf nt small lc non nx
  obtain ⟨c,rfl⟩ := unique L h ne T w
  exact nz (by rw [LinearMap.smul_apply,show L (τ (torus u 1) x) = 0 from congrFun zero u,smul_zero])

theorem model_of_multiplicity [Nontrivial Y] (sm : Smooth τ) (adm : Admissible τ)
    (ir : ∀ W, Stable τ W → W ≠ ⊥ → W = ⊤) (inf : ¬ FiniteDimensional ℂ Y)
    {t : ℕ} (nt : t ≠ 0) (small : ‖(t:P)‖ < 1)
    (pSmall : ‖p.val‖ < 1)
    (dec : ∀ a : Pˣ, ∃ (i : ℤ) (u : Pˣ), ‖u.val‖ = 1 ∧ a = p^i*u)
    (integ : ∀ a, ‖a‖ ≤ 1 → ψ a = 0)
    (prim : ∃ z : P, ‖z‖ * ‖p.val‖ = 1 ∧ ψ z ≠ 0)
    (unique : multiplicityOne τ ψ) : ∃ M : Model τ p, M.ψ = ψ := by
  obtain ⟨x,nx⟩ := exists_ne (0 : Y)
  have non : ∃ a, ψ a ≠ 0 := ⟨prim.choose,prim.choose_spec.2⟩
  obtain ⟨L,u,w,nz⟩ := separate sm adm ir inf nt small (char_lc integ) non nx
  have nL : L ≠ 0 := by intro z; exact nz (by rw [z]; rfl)
  obtain ⟨ω,_,sc⟩ := gl_central_character τ sm adm ir
  refine ⟨⟨pSmall,dec,ψ,integ,prim,restriction τ L,
    restriction_injective sm adm ir inf nt small (char_lc integ) non unique w nL,
    ?_,?_,ω,?_⟩,rfl⟩
  · intro y a b
    change L (τ (torus a 1) (τ (upper b) y)) = _ * L (τ (torus a 1) y)
    rw [← LinearEquiv.mul_apply,← map_mul,torus_upper,map_mul,LinearEquiv.mul_apply,w]
  · intro y a b
    change L (τ (torus a 1) (τ (torus b 1) y)) = L (τ (torus (a*b) 1) y)
    rw [← LinearEquiv.mul_apply,← map_mul,torus_mul,one_mul]
  intro y a
  have eq : torus a a = GeneralLinearGroup.scalar (Fin 2) a := by
    apply Units.ext
    rw [torus_val,GeneralLinearGroup.coe_scalar]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [scalar_apply]
  rw [eq,sc]

end
end ACSP.ClassSet.Kirillov
