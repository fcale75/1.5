import ACSP.GaussObstruction
import ACSP.ScalarCoordinates

/-!
# The characteristic assertion for a representation of rank at most one

For a local field with odd residue characteristic the proof uses the
conductor, matrix identities, and finite Fourier inversion. It does
not require the existence or nonsplitting of a metaplectic cover.
-/
namespace ACSP.Sp
open Matrix Shear Slices Parameter
noncomputable section
variable {P k V : Type} [NontriviallyNormedField P] [CharZero P] [ProperSpace P]
    [Field k] [IsAlgClosed k] [AddCommGroup V] [Module k V]
    {O : Subring P} {ψ : P → kˣ} {t : ℕ} [Fact t.Prime]
    {π : O} {r : O →+* ZMod t} {ψ₀ : ZMod t → kˣ}
    {D : CharacterData ψ} {ρ : GroupSp (Fin 3) P →* V ≃ₗ[k] V}

theorem SmallRank.characteristic_two {F : Type} [Field F] [Fintype F] {red : O →+* F}
    (R : SmallRank D ρ) (A : Base O ψ) (res : Gauss.Reduction π red)
    (ℓ : ℕ) [CharP k ℓ] (fixed : ∀ x, (∀ g, ρ g x = x) → x = 0)
    (x : V) (nx : x ≠ 0) : ℓ = 2 := by
  have reps (b : P) (nb : b ≠ 0) : ∃ j : Pˣ, ∃ s : P, s ≠ 0 ∧ b = j.val * s^2 :=
    ⟨Units.mk0 b nb,1,one_ne_zero,by simp⟩
  obtain ⟨j,u,nu,occ⟩ := R.detect fixed (a := fun j : Pˣ => j.val) reps x nx
  obtain ⟨v,hv⟩ := axis_frequency D.add ρ nu occ
  have e : freq D.add ρ (point j.val (first P)) v := by rwa [point_first]
  obtain ⟨ω,hω⟩ := standard_of_frequency R A (c := j) e
  obtain ⟨χ,C⟩ := res.character A
  have two := Gauss.obstruction C hω (A.indicator (Fin 2))
  exact CharP.eq k (inferInstance : CharP k ℓ)
    ((CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by simpa using two))

theorem SmallRank.odd_residue (R : SmallRank D ρ) (A : Base O ψ)
    (C : Picard.Conductor π r ψ ψ₀)
    (ℓ : ℕ) [CharP k ℓ] (fixed : ∀ x, (∀ g, ρ g x = x) → x = 0)
    (x : V) (nx : x ≠ 0) : ℓ = 2 :=
  R.characteristic_two A (Gauss.from_prime C).toReduction ℓ fixed x nx

end
end ACSP.Sp
