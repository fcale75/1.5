import ACSP.SplitRank

/-! # A single place gives a bound on the entire representation

At a rational prime with a unique place, the auxiliary exclusion
already rules out one high frequency. No smaller invariant subspace
has to be chosen before moving to another prime.
-/
namespace ACSP.Shear
open Matrix Filter Topology Frequency

variable {P G k I V : Type*} [Field P] [TopologicalSpace P] [IsTopologicalRing P]
    [NeZero (2 : P)] [Group G] [Field k] [AddCommGroup V] [Module k V]
    {t : P} {K : Set (Mat P)} {ψ : P → kˣ} {F : Places k G I}
    (ρ : G →* V ≃ₗ[k] V) (A : Coordinates F t K ψ)

theorem single_bound [Subsingleton I] (ht : t ≠ 0)
    (lim : Tendsto (fun n : ℕ => t^n) atTop (𝓝 0)) (compact : IsCompact K)
    (lc : IsLocallyConstant ψ) (add : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (enclose : ∀ i (M : Mat P), M.IsSymm → ∀ T : Set (Mat P), IsCompact T →
      ∃ H : Subgroup (F.N i), (∀ B ∈ T, A.shear i B ∈ H) ∧ CanAverage ρ i (A.char i M) H)
    (smooth : ∀ i U, IsUnit U → ∀ x : V, ∀ᶠ M in 𝓝 (1 : Mat P),
      ρ (A.levi i U M).val x = x)
    (exclude : Exclusion ρ A) (i : I) (x : V) (M : Mat P) (sym : M.IsSymm)
    (occ : Occurs (ρ.comp (F.N i).subtype) (A.char i M) x) : M.rank ≤ 1 := by
  by_contra! high
  obtain ⟨H,good⟩ := choose_level ρ A ht lim compact enclose i (A.char i M)
  obtain ⟨avg,U,C,unit,lev,_,realize⟩ := good ⟨M,sym,high,rfl⟩
  obtain ⟨y,ny,eigen,_⟩ := Frequency.project _ _ H.subtype occ (avg x)
  have small : ∀ᶠ B in 𝓝 (1 : Mat P), ρ (C.levi B) y = y := by
    simp only [lev]
    exact smooth i U unit y
  have eig := local_eigen ρ ψ ht lim compact lc add C y small (by
    intro n X hX
    obtain ⟨h,hval,hchar⟩ := realize n X hX
    rw [← hval,← hchar]
    exact eigen h)
  obtain ⟨m,hm⟩ := eventually_atTop.mp eig
  let z := C.shear (Z t (2*m) (R C.a C.b))
  apply ny
  apply (ρ z).map_eq_zero_iff.mp
  apply exclude (fun _ => U) (fun _ => unit) (2*m) ⟨m,rfl⟩
  intro j X hX
  rw [Subsingleton.elim j i,← lev]
  exact hm _ (by omega) X hX

end ACSP.Shear
