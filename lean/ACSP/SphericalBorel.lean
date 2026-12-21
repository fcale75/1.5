import ACSP.SphericalCharacters

/-! # Constructing an inducing functional from an unramified Hecke eigenvector -/
namespace ACSP.ClassSet.Neighbor
open Matrix SplitCoordinates Weil
noncomputable section
variable {P k A X : Type} [Field P] [Field k] [Group A] [AddCommGroup X] [Module k X]
    {U : Subgroup A} {O : Subring P} {σ : A →* X ≃ₗ[k] X} {i : GL (Fin 2) P →* A}

local notation "τ" => σ.comp i
local notation "δ" => scaling P
variable (irr : ∀ W, Stable σ W → W ≠ ⊥ → W = ⊤)
    (val : ∀ t : P, t ∈ O ∨ t⁻¹ ∈ O)
    (split : ∀ g : A, ∃ m : GL (Fin 2) P, ∃ a : A,
      g = i m * a ∧ ∀ h, Commute a (i h))
    {x : X} (nx : x ≠ 0) (fixed : ∀ g, integralGL O g → σ (i g) x = x)

variable {κ : Type} [Fintype κ] {π : Pˣ} {b : κ → O} {a c : k}
    (eig : ∑ t : Option κ, σ (i (rep b t * dilation π)) x = a • x)
    (cent : ∀ y, σ (i (GeneralLinearGroup.scalar (Fin 2) π)) y = c • y)

open Filter
include irr val split nx fixed eig in
theorem inducing [CharZero k] [IsAlgClosed k] [Nonempty κ]
    (central : ∀ u : Pˣ, ∃ c : kˣ, ∀ y,
      σ (i (GeneralLinearGroup.scalar (Fin 2) u)) y = c.val • y)
    (small : ∀ t, ∀ᶠ n : ℕ in atTop, π.val^n*t ∈ O)
    (gen : ∀ u : Pˣ, ∃ n : ℤ, ∃ v : Pˣ, v.val ∈ O ∧ v.inv ∈ O ∧ u = π^n*v)
    (l : X →ₗ[k] k) (nl : l x ≠ 0) (hl : ∀ t ∈ O, ∀ y, l (σ (i (shear t)) y) = l y) :
    Nonempty (BorelTest i σ) := by
  obtain ⟨d,hd⟩ := central π
  obtain ⟨f,nf,hf⟩ := jacquet (ρ := τ) fixed eig d.ne_zero hd small l nl hl
  have step := quadratic irr val split nx fixed eig hd hf
  obtain ⟨g,ng,hg,t,e⟩ := eigenline (π := π) (show f ≠ 0 from fun h => nf (by rw [h]; rfl))
    hf (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := κ))) step
  obtain ⟨χ,hχ⟩ := character_uniformizer ((τ).comp (δ)) g ng π gen
    (fun _ hu hv => unit_fixed irr val split nx fixed hg hu hv) t e
  obtain ⟨T⟩ := borel_of_characters (τ) g ng hg central χ hχ
  exact ⟨⟨T.f,T.nz,T.α,T.β,T.upper⟩⟩

end
end ACSP.ClassSet.Neighbor
