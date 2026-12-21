import ACSP.HilbertSplitTransfer
import ACSP.TensorFactorCoordinates
import ACSP.ParityWD

/-! # Identifying a given local tensor factor with the transferred GL₂ representation -/
namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain Matrix ClassSet FiniteIdeles Hecke
open Hermitian Hermitian.QuaternionModel Weil Picard OddDivision LocalInertia
open Arithmetic Arithmetic.FiniteIsometries Arithmetic.FiniteIsometries.SplitReduction
open scoped NumberField.AdeleRing
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "K₂" => PadicAlgCl 2
variable {v : HeightOneSpectrum (𝓞 F)}
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {A : Type} [DivisionRing A] [StarRing A] [Algebra F A] {B : QuaternionModel F A}
    {Z : LocalNorms (F := F) L} (J : LocalAlgebras B Z)
local notation "K" => v.adicCompletion F
local notation "Spl" => B.completed v ≃ₐ[v.adicCompletion F] Matrix (Fin 2) (Fin 2) (v.adicCompletion F)
variable {X : Type} [AddCommGroup X] [Module ℂ X] (σ : L.H →* X ≃ₗ[ℂ] X)

set_option maxHeartbeats 2400000
variable {J σ} {π : GLFactor v}

theorem splitTransfer.localFactor (h : splitTransfer J σ π)
    (ir : ∀ U, Stable σ U → U ≠ ⊥ → U = ⊤) (δ : Spl)
    {Y : Type} [AddCommGroup Y] [Module ℂ Y] [Nontrivial Y]
    {τ : GL (Fin 2) (K) →* Y ≃ₗ[ℂ] Y} (factor : IsTensorFactor
      (Place.factor (L := L) ⟨v,(chart J δ).symm⟩) σ τ)
    (simple : ∀ U, Stable τ U → U ≠ ⊥ → U = ⊤) :
    ∃ e : Y ≃ₗ[ℂ] π.V, ∀ g y, e (τ g y) = π.act g (e y) := by
  obtain ⟨δ',occ⟩ := h ⟨δ⟩
  have simp' : ∀ U, Stable (π.act.comp (chart J δ').toMulEquiv.toMonoidHom) U →
      U ≠ ⊥ → U = ⊤ := by
    intro U st
    apply π.simple U
    intro g x hx
    obtain ⟨a,rfl⟩ := (chart J δ').surjective g
    exact st a x hx
  obtain ⟨i,act⟩ := factor.equivalent_along occ
    (chart J δ).symm.toMulEquiv (fun _ => rfl) ir simple simp'
  obtain ⟨P,eq⟩ := matrix_inner 0 (δ'.symm.trans δ)
  have changeBasis (g : L.G v) : P * chart J δ' g = chart J δ g * P := by
    apply Units.ext
    have a := eq (δ' (J.model v g).val)
    rw [AlgEquiv.trans_apply,AlgEquiv.symm_apply_apply] at a
    exact a.symm
  refine ⟨i.trans (π.act P),fun g y => ?_⟩
  change π.act P (i (τ g y)) = π.act g (π.act P (i y))
  rw [act]
  change π.act P (π.act (chart J δ' ((chart J δ).symm g)) (i y)) = _
  rw [← LinearEquiv.mul_apply,← map_mul,changeBasis,ContinuousMulEquiv.apply_symm_apply,map_mul,LinearEquiv.mul_apply]

end
end ACSP.LocalGroups
