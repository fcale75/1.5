import ACSP.CosetKernel

/-!
# Compactness of the characters of the level

The multiplier and determinant on rational points are restrictions
of continuous characters of the adelic group. Their values at the
initial level lie in images of one compact product subgroup.
-/
namespace ACSP.Picard.Sim
open Matrix Depth Shear Topology
open scoped Matrix
noncomputable section
variable {I A T B R k : Type} [Group A] [TopologicalSpace A] [Group T] [TopologicalSpace T]
    [Group B] [Group R] [Field k] {t q : ℕ} [Fact t.Prime]
    {Γ : Subgroup B}
local notation "G" => GroupAt ℚ_[t] I

open NumberField FiniteIdeles
open scoped NumberField.AdeleRing
variable {E : Type} [Field E] [NumberField E] {δ : Γ →* T}
    {r : B →* GroupAt ℚ_[t] I} {χ : B →* Eˣ}

structure AdelicCharacter (δ : Γ →* T) (r : B →* GroupAt ℚ_[t] I)
    (χ : B →* Eˣ) where
  map : T × G →* 𝔸ᶠ[E]ˣ
  cont : Continuous map
  rational : ∀ x : Γ, map (δ x,r x.val) = (FiniteIdeles.data E).δ (χ x.val)

theorem AdelicCharacter.compact (φ : AdelicCharacter δ r χ)
    (K : OpenSubgroup T) (cp : IsCompact (K : Set T)) (q : ℕ) :
    CompactValues (χ.comp (Cosets.lattice δ r K.toSubgroup q).subtype) := by
  let P := K.toSubgroup.prod (fullLevel t I q)
  have cp' : IsCompact (P : Set (T × G)) :=
    cp.prod (isCompact_iff_compactSpace.mpr (full_compact q))
  apply compact_values P cp' φ.map φ.cont
  intro x
  obtain ⟨h,hk,hr⟩ := (Cosets.mem _ _ _ _ _).mp x.property
  let a : Γ := ⟨_,h⟩
  exact ⟨(δ a,r a.val),⟨hk,hr⟩,φ.rational a⟩

section
variable {F : Type} [Field F] [NumberField F] {a : F}
    [Fact (∀ r : F, r ^ 2 ≠ a + 0*r)]
local notation "L" => QuadraticAlgebra F a 0
local instance : NumberField L := NumberField.of_module_finite F L
theorem character_levels {H : Mat L} {σ : I → L →+* ℚ_[t]} {C : I → GL (Fin 3) ℚ_[t]}
    {Δ : GU H →* T}
    (μ : AdelicCharacter Δ (atSplit σ C) (MonoidHom.fst ℚˣ _))
    (det : AdelicCharacter Δ (atSplit σ C) (GeneralLinearGroup.det.comp (MonoidHom.snd _ _)))
    (K : OpenSubgroup T) (cp : IsCompact (K : Set T)) (q : ℕ) :
    ComponentGroup H (Cosets.lattice Δ (atSplit σ C) K.toSubgroup q) q σ C := by
  refine ⟨fun _ h => Cosets.lattice_le Δ (atSplit σ C) K.toSubgroup q h,
    μ.compact K cp q,det.compact K cp q,?_⟩
  intro x h
  exact mem_full.mp ((Cosets.mem _ _ _ _ _).mp h).choose_spec.2

end

end
end ACSP.Picard.Sim

