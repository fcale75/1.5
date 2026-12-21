import ACSP.SplitCentralAction
import ACSP.CentralTwistRealization
import ACSP.SymmetryCentralizer

/-! # Restricting the global central twist to a split factor -/
namespace ACSP.ClassSet
open Filter Topology Weil Detection Picard Module
open scoped TensorProduct MonoidAlgebra
noncomputable section
variable {A G K X E : Type} [Group A] [Group G] [Field K]
    [AddCommGroup X] [Module K X] [AddCommGroup E] [Module K E]
    (v : Factor G A) (π : A →* X ≃ₗ[K] X) (τ : G →* E ≃ₗ[K] E)

variable [TopologicalSpace A]

theorem IsTensorFactor.scalar_on_factor (h : IsTensorFactor v π τ) (g : G) (c : K)
    (eq : ∀ y, τ g y = c • y) (x : X) : π (v.incl g) x = c • x := by
  obtain ⟨Y,ay,my,nt,η,sm,ad,ir,e,act⟩ := h
  have one : awayPart v (v.incl g) = 1 := by
    apply Subtype.ext
    change v.incl g * (v.incl (v.proj (v.incl g)))⁻¹ = 1
    rw [v.left,mul_inv_cancel]
  obtain ⟨t,rfl⟩ := e.surjective x
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,map_add,ha,hb,smul_add]
  | tmul a b =>
    rw [act,v.left,one,map_one,eq,TensorProduct.tmul_smul,map_smul]
    rfl

end
end ACSP.ClassSet

namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain Matrix ClassSet FiniteIdeles Hecke DoubleCoset
open Hermitian Hermitian.QuaternionModel Weil Picard Arithmetic
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {Z : LocalNorms (F := F) L}
    {A : Type} [DivisionRing A] [StarRing A] [Algebra F A] {B : QuaternionModel F A}
    (J : LocalAlgebras B Z)
    (e : PadicAlgCl 2 ≃+* ℂ)
local notation "K₂" => PadicAlgCl 2
local notation "Rec" => QuadraticForms.quadraticReciprocity F
local notation "Δ" => J.points.diagonal.range
local notation "N" => Z.norms
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
open Sp.Line OddDivision QuadraticForms ClassSet.Neighbor Arithmetic.FiniteIsometries
variable {t : ℕ} [Fact t.Prime] (s : Split Z.norms ℚ_[t])
    {K : Type} [Field K] [TopologicalSpace K] (r : Split Z.norms K)
local notation "nrZ" => J.points.scalar.comp Z.norms.ν

variable {X Y : Type} [AddCommGroup X] [Module (PadicAlgCl 2) X]
    [AddCommGroup Y] [Module (PadicAlgCl 2) Y]
    (σ : L.H →* X ≃ₗ[PadicAlgCl 2] X)
    (χ : L.H →* (PadicAlgCl 2)ˣ)
    (central : ∀ g x, σ ((J.points.scalar.comp Z.norms.ν) g) x = (χ g).val • x)

include central in
theorem Split.twist_restrict [Nontrivial X] (τ : GL (Fin 2) K →* Y ≃ₗ[K₂] Y)
    (factor : IsTensorFactor r.factor σ τ)
    (ω : Kˣ →* K₂ˣ) (act : ∀ u y, τ (GeneralLinearGroup.scalar (Fin 2) u) y = (ω u).val • y)
    (g : GL (Fin 2) K) : χ (r.factor.incl g) = ω (GeneralLinearGroup.det g) := by
  obtain ⟨x,nx⟩ := exists_ne (0 : X)
  apply Units.ext
  refine smul_left_injective K₂ nx ?_ ; dsimp only
  rw [← central,Split.central_norm J r]
  exact IsTensorFactor.scalar_on_factor _ _ _ factor _ _ (act _) x

include central in
theorem Split.twist_spherical (O : Subring K) (n : ℕ)
    (sph : ∃ x : X, x ≠ 0 ∧ ∀ g, integralGL O g → σ (r.factor.incl g) x = x) :
    ∃ x : X, x ≠ 0 ∧ ∀ g, integralGL O g → twistBy σ (χ^n) (r.factor.incl g) x = x := by
  obtain ⟨x,nx,hx⟩ := sph
  refine ⟨x,nx,?_⟩
  intro g hg
  have val : (χ (r.factor.incl g)).val = 1 := by
    refine smul_left_injective K₂ nx ?_ ; dsimp only
    rw [← central,Split.central_norm J r,one_smul]
    exact hx _ (scalar_integral hg.det.1 hg.det.2)
  rw [twistBy_apply,MonoidHom.pow_apply,Units.val_pow_eq_pow_val,val,one_pow,one_smul,hx g hg]

end
end ACSP.LocalGroups
