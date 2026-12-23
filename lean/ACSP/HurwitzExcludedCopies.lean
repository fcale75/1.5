import ACSP.HurwitzCharacterDual

/-!
# Excluding simple submodules in all three cubic characters

The input for the trivial character is the plane calculation and
the rank on the even module. For the two nontrivial characters
the inputs are the dimensions from the small relation matrices.
-/
namespace ACSP.Hurwitz.LevelCharacters
open Words Presentation CentralRestriction groupCohomology Module Inflation
noncomputable section

variable {k : Type} [Field k] {V : Rep.{0} k H} {N : Subgroup H} [N.Normal]

variable [FiniteDimensional k V]
    (triv : ∀ n : N, ∀ v : V, V.ρ n.val v = v)
    (z : H) (central : ∀ g, z*g*z⁻¹*g⁻¹ ∈ N)
    (t : k) (ne : t ≠ 1) (scalar : ∀ v : V, V.ρ z v = t • v)

include triv central ne scalar in
theorem maps_dimension : finrank k (maps V N) = finrank k (H1 V) := by
  rw [← (characterDual V N).finrank_eq,← (restriction triv z central t ne scalar).finrank_eq]

include central ne scalar in
theorem maps_finite : FiniteDimensional k (maps V N) := by
  have : FiniteDimensional k (cocycles₁ V) :=
    Module.Finite.of_injective (evaluate V) (evaluate_injective V)
  have inj : Function.Injective (extend (V := V) z central t) := by
    intro f g e
    apply Subtype.ext
    funext n
    rw [← extend_apply z central t ne scalar f,← extend_apply z central t ne scalar g,e]
  have := Module.Finite.of_injective _ inj
  exact Module.Finite.of_injective _ (characterDual V N).symm.injective

include triv central ne scalar in
theorem exclude_twisted (zero : finrank k (H1 V) = 0) : Subsingleton (maps V N) := by
  have := maps_finite z central t ne scalar
  exact Module.finrank_zero_iff.mp ((maps_dimension triv z central t ne scalar).trans zero)

variable {G L P F Q : Type} [Group G] [Group L] [Group P] [Field F] [Group Q]
    {A' B' C R D : Type} [Group A'] [Group B'] [Group C] [Group R] [Group D]
    {ρ : G →* Functions F k ≃ₗ[k] Functions F k}

theorem exclude_plain [Finite G] [Fintype F] [CharP k 2] (two : (2 : F) ≠ 0)
    (T : Planes ρ A' B' C R D P) (τ : Q →* (S F k) ≃ₗ[k] (S F k))
    (π : G →* Q) (onto : Function.Surjective π)
    (act : ∀ g v, (τ (π g) v).val = ρ g v.val)
    (center : ∀ x, π x = 1 → ∀ g, x*g = g*x)
    (p : H →* Q) (sur : Function.Surjective p)
    (lift : P →* H) (outer : ∀ u, p (lift u) = π (T.ι (T.outer.q u)))
    (i : V ≃ₗ[k] S F k) (simple : ∀ g v, i (V.ρ g v) = τ (p g) (i v))
    {Y : Rep.{0} k H} (j : S F k →ₗ[k] Y) (inj : Function.Injective j)
    (even : ∀ g x, j (τ (p g) x) = Y.ρ g (j x))
    (level : ∀ n : p.ker, ∀ y : Y, Y.ρ n.val y = y)
    {m : ℕ} (b : Basis (Fin m) k Y)
    (free : ∀ y : Y, Y.ρ A y = y → Y.ρ B y = y → y = 0)
    (rank : (matrix Y b).rank = m) : Subsingleton (maps V p.ker) := by
  have inf := inflation_two T τ π onto act two center p lift outer
  apply no_maps
  have zero (f : equivariant V p.ker) : f = 0 := by
    apply Subtype.ext
    funext n
    apply i.injective
    change i (f.val n) = i 0
    rw [map_zero]
    exact untwisted p sur τ inf j inj even level b free rank (fun x => i (f.val x))
      (fun x y => by rw [f.property.1,map_add])
      (fun g x => by rw [f.property.2,simple]) n
  exact ⟨fun f h => (zero f).trans (zero h).symm⟩

end
end ACSP.Hurwitz.LevelCharacters
