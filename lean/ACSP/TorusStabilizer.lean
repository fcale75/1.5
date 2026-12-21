import ACSP.SplitNormalizer

/-! # The stabilizer in the full normalizer of the diagonal torus -/
namespace ACSP.Picard.Sim
open Ball LocalInertia Filter Topology
open scoped Classical
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime]
local notation "T" => Torus ℚ_[t] I
local notation "W" => weil t
open Matrix
open scoped Matrix
local notation "G" => GroupAt ℚ_[t] I
local notation "D" => MonoidHom.range (diag (F := ℚ_[t]) (I := I))
variable {g : GroupAt ℚ_[t] I}

/-- A representative of a Weyl element fixing the character belongs
to the diagonal torus. -/
def RegularCharacter (η : (T) →* kˣ) : Prop :=
  ∀ g : G, g ∈ Subgroup.normalizer (↑(D) : Set (G)) →
    (∀ a b : T, g * diag a = diag b * g → η a = η b) → g ∈ (D)

theorem diagonal_of_entries (h : ∀ i r j, (g.2 i).val r j ≠ 0 → r = j) : g ∈ (D) := by
  have ne (i : I) (j : Fin 3) : (g.2 i).val j j ≠ 0 := by
    obtain ⟨r,hr⟩ := column_nonempty g i j
    rwa [h _ _ _ hr] at hr
  let a : T := (g.1,fun i j => Units.mk0 _ (ne i j))
  refine ⟨a,Prod.ext rfl (funext fun i => Units.ext (Matrix.ext fun r j => ?_))⟩
  change diagonal (fun q => (g.2 i).val q q) r j = (g.2 i).val r j
  rw [diagonal_apply]
  split
  · subst j
    rfl
  · rename_i e
    exact (not_ne_iff.mp fun nz => e (h i r j nz)).symm

theorem character_regular {η : (T) →* kˣ}
    (sep : ∀ i r j, r ≠ j → ∃ u, η (diagonalUnit i r u) ≠ η (diagonalUnit i j u)) :
    RegularCharacter η := by
  intro g hg fix
  apply diagonal_of_entries
  intro i r j h
  by_contra ne
  obtain ⟨u,hu⟩ := sep i r j ne
  exact hu (fix _ _ (normalizer_coordinate hg i h u)).symm

theorem regular_of_wild {η : (T) →* kˣ} {φ : (W) →* Torus k I}
    (matchWild : ∀ i j, ∀ w ∈ weilWild t,
      constituent φ i j w = η (diagonalUnit i j (artin t w)))
    (sep : ∀ i r j, r ≠ j → ∃ w ∈ weilWild t, constituent φ i r w ≠ constituent φ i j w) :
    RegularCharacter η := by
  apply character_regular
  intro i r j ne
  obtain ⟨w,hw,h⟩ := sep i r j ne
  exact ⟨artin t w,by rwa [← matchWild _ _ w hw,← matchWild _ _ w hw]⟩

theorem generic_regular [Fintype I] (μ : kˣ) (ν : I → Fin 3 → kˣ) (ξ : (T) →* kˣ)
    (gen : RamifiedGeneric (fun _ => weilWild t) ((splitParameter ν).characters ξ)) :
    RegularCharacter (normalized μ ν ξ) := by
  apply regular_of_wild (φ := torusParameter (normalized μ ν ξ)) (fun _ _ _ _ => rfl)
  rw [normalized_parameter]
  exact gen.1

end
end ACSP.Picard.Sim
