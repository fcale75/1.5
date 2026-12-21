import ACSP.SplitMatrixInner
import ACSP.HilbertLocalFactor

/-! # Transporting a principal series across an arbitrary splitting

The splitting in the local transfer need not respect the chosen maximal
compact. Conjugating its matrix units corrects the intertwiner. -/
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

def splitTransfer (π : GLFactor v) : Prop :=
  Nonempty (Spl) →
    ∃ δ : Spl, IsTensorFactor (L.factor v) σ
      (π.act.comp (chart J δ).toMulEquiv.toMonoidHom)

set_option maxHeartbeats 2400000
variable {J σ} {π : GLFactor v}

theorem splitTransfer.compare (h : splitTransfer J σ π)
    (ir : ∀ U, Stable σ U → U ≠ ⊥ → U = ⊤) (δ : Spl)
    {Y : Type} [AddCommGroup Y] [Module ℂ Y] [Nontrivial Y]
    {τ : L.G v →* Y ≃ₗ[ℂ] Y} (factor : IsTensorFactor (L.factor v) σ τ)
    (simple : ∀ U, Stable τ U → U ≠ ⊥ → U = ⊤) :
    ∃ e : Y ≃ₗ[ℂ] π.V, ∀ g y, e (τ g y) = π.act (chart J δ g) (e y) := by
  obtain ⟨δ',occ⟩ := h ⟨δ⟩
  have simp' : ∀ U, Stable (π.act.comp (chart J δ').toMulEquiv.toMonoidHom) U →
      U ≠ ⊥ → U = ⊤ := by
    intro U st
    apply π.simple U
    intro g x hx
    obtain ⟨a,rfl⟩ := (chart J δ').surjective g
    exact st a x hx
  obtain ⟨i,act⟩ := factor.equivalent occ ir simple simp'
  obtain ⟨P,eq⟩ := matrix_inner 0 (δ'.symm.trans δ)
  have changeBasis (g : L.G v) : P * chart J δ' g = chart J δ g * P := by
    apply Units.ext
    have a := eq (δ' (J.model v g).val)
    rw [AlgEquiv.trans_apply,AlgEquiv.symm_apply_apply] at a
    exact a.symm
  refine ⟨i.trans (π.act P),fun g y => ?_⟩
  change π.act P (i (τ g y)) = π.act (chart J δ g) (π.act P (i y))
  rw [act]
  change π.act P (π.act (chart J δ' g) (i y)) = _
  rw [← LinearEquiv.mul_apply,← map_mul,changeBasis,map_mul,LinearEquiv.mul_apply]

theorem splitTransfer.principal (h : splitTransfer J σ π)
    (ir : ∀ U, Stable σ U → U ≠ ⊥ → U = ⊤) {s : ℂˣ} {a b : ℂ}
    (roots : sphericalRoots J σ v s a b) :
    s.val = (Real.sqrt (v.asIdeal.absNorm : ℝ) : ℂ) ∧
    ∃ (χ ξ : (K)ˣ →* ℂˣ), π.principal s χ ξ ∧
      ∃ ϖ : (K)ˣ, Valued.v ϖ.val = WithZero.exp (-1 : ℤ) ∧
        a = (χ ϖ).val ∧ b = (ξ ϖ).val := by
  obtain ⟨δ,adj,lev,Y,_,_,_,τ,_,_,simple,fac,_,pos,χ,ξ,⟨unr,f,inj,act,up⟩,data⟩ := roots
  obtain ⟨i,e⟩ := h.compare ir δ fac simple
  refine ⟨pos,χ,ξ,⟨unr,f.comp i.symm.toLinearMap,inj.comp i.symm.injective,?_,?_⟩,data⟩
  · intro g y x
    have t : i.symm (π.act g y) = τ ((chart J δ).symm g) (i.symm y) := by
      apply i.injective
      rw [i.apply_symm_apply,e,i.apply_symm_apply,ContinuousMulEquiv.apply_symm_apply]
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,t]
    exact act g _ _
  exact fun b a d z ha hd y g => up b a d z ha hd (i.symm y) g

end
end ACSP.LocalGroups
