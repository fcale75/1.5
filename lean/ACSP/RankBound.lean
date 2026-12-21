import ACSP.ShearCoordinates

/-!
# Proposition 4.6, conditional on the exclusion for the Levi subgroups

I indexes all the places above t. The exclusion has to hold for every
choice of bases on the Lagrangians. The conclusion is about the actual
matrix rank of every frequency on one nonzero invariant submodule.
-/
namespace ACSP.Shear
open Matrix Filter Topology Frequency

variable {P G k I V : Type*} [Field P] [TopologicalSpace P] [IsTopologicalRing P]
    [NeZero (2 : P)] [Group G] [Field k] [AddCommGroup V] [Module k V]
    {t : P} {K : Set (Mat P)} {ψ : P → kˣ} {F : Places k G I}
    (ρ : G →* V ≃ₗ[k] V) (A : Coordinates F t K ψ)

def Exclusion : Prop :=
  ∀ (U : I → Mat P), (∀ i, IsUnit (U i)) → ∀ n : ℕ, Odd (n+1) → ∀ x : V,
    (∀ i, ∀ X ∈ K, ρ (A.levi i (U i) (g t n X)).val x =
      (ψ ((X 0 0 - X 1 1)/t) : k) • x) → x = 0

theorem rank_bound [Fintype I] (ht : t ≠ 0)
    (lim : Tendsto (fun n : ℕ => t^n) atTop (𝓝 0)) (compact : IsCompact K)
    (lc : IsLocallyConstant ψ) (add : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (enclose : ∀ i (M : Mat P), M.IsSymm → ∀ T : Set (Mat P), IsCompact T →
      ∃ H : Subgroup (F.N i), (∀ B ∈ T, A.shear i B ∈ H) ∧ CanAverage ρ i (A.char i M) H)
    (smooth : ∀ i U, IsUnit U → ∀ x : V, ∀ᶠ M in 𝓝 (1 : Mat P),
      ρ (A.levi i U M).val x = x)
    (exclude : Exclusion ρ A) (v : V) (nz : v ≠ 0) :
    ∃ i : I, ∃ W : Submodule k V, W ≠ ⊥ ∧ (∀ g x, x ∈ W → ρ g x ∈ W) ∧
      ∀ x ∈ W, ∀ M : Mat P, M.IsSymm →
        Occurs (ρ.comp (F.N i).subtype) (A.char i M) x → M.rank ≤ 1 := by
  classical
  choose H good using choose_level ρ A ht lim compact enclose
  let F' : Places k G I := { F with high := High A, level := H }
  have no (x : V) (selected : ∀ i ∈ Finset.univ, Selected ρ F' i x) : x = 0 := by
    have atPlace (i : I) : ∃ (U : Mat P) (C : Chart P G t K), IsUnit U ∧
        (∀ M, C.levi M = (A.levi i U M).val) ∧ (∀ B, C.shear B ∈ F.N i) ∧
        ∀ n, ∀ X ∈ K, ρ (C.shear (diff t n (R C.a C.b) X)) x =
          (ψ (trace (D C.a C.b C.c * diff t n (R C.a C.b) X)) : k) • x := by
      obtain ⟨χ,high,eigen⟩ := selected i (Finset.mem_univ _)
      obtain ⟨U,C,unit,lev,sh,realize⟩ := (good i χ high).2
      refine ⟨U,C,unit,lev,sh,fun n X hX => ?_⟩
      obtain ⟨h,hval,hchar⟩ := realize n X hX
      rw [← hval,← hchar]
      exact eigen h
    choose U C unit lev sh projected using atPlace
    have small (i : I) (_ : i ∈ Finset.univ) :
        ∀ᶠ M in 𝓝 (1 : Mat P), ρ ((C i).levi M) x = x := by
      simp only [lev]
      exact smooth i _ (unit i) x
    obtain ⟨n,u,odd,result⟩ := simultaneous ρ ψ ht lim compact lc add Finset.univ C x
      small (fun i _ => projected i) (by
        intro i _ h _ ne n
        refine ⟨fun X _ => ?_,?_⟩
        · rw [lev]
          exact (F.apart h i ne.symm _ (A.levi h _ _).property _ (sh i _)).symm
        · exact F.apart i h ne _ (F.sub i (sh i _)) _ (sh h _))
    apply (ρ u).map_eq_zero_iff.mp
    apply exclude U unit n odd
    intro i X hX
    rw [← lev]
    exact result i (Finset.mem_univ _) X hX
  obtain ⟨i,_,W,wne,stable,absent⟩ := one_prime ρ F' Finset.univ v nz
    (fun i _ χ high => (good i χ high).1) no
  refine ⟨i,W,wne,stable,fun x hx M sym occ => ?_⟩
  by_contra! gt
  exact absent x hx (A.char i M) ⟨M,sym,gt,rfl⟩ occ

end ACSP.Shear
