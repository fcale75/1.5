import ACSP.OddTowerSelection
import ACSP.SplitRank

/-! # The low rank subrepresentation can meet a prescribed local condition -/
namespace ACSP.Shear
open Matrix Filter Topology Frequency

variable {P G k I V : Type*} [Field P] [TopologicalSpace P] [IsTopologicalRing P]
    [NeZero (2 : P)] [Group G] [Field k] [AddCommGroup V] [Module k V]
    {t : P} {K : Set (Mat P)} {ψ : P → kˣ} {F : Places k G I}
    (ρ : G →* V ≃ₗ[k] V) (A : Coordinates F t K ψ)

theorem rank_bound_meeting [Fintype I]
    (Z : Submodule k V) (inv : ∀ i, ∀ g ∈ F.P i, ∀ y ∈ Z, ρ g y ∈ Z) (ht : t ≠ 0)
    (lim : Tendsto (fun n : ℕ => t^n) atTop (𝓝 0)) (compact : IsCompact K)
    (lc : IsLocallyConstant ψ) (add : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (enclose : ∀ i (M : Mat P), M.IsSymm → ∀ T : Set (Mat P), IsCompact T →
      ∃ H : Subgroup (F.N i), (∀ B ∈ T, A.shear i B ∈ H) ∧ CanAverage ρ i (A.char i M) H)
    (smooth : ∀ i U, IsUnit U → ∀ x : V, ∀ᶠ M in 𝓝 (1 : Mat P),
      ρ (A.levi i U M).val x = x)
    (exclude : Exclusion ρ A) (v : V) (nz : v ≠ 0) (mem : v ∈ Z) :
    ∃ i : I, ∃ W : Submodule k V, (∃ y ∈ W, y ∈ Z ∧ y ≠ 0) ∧ (∀ g x, x ∈ W → ρ g x ∈ W) ∧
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
  obtain ⟨i,_,W,wne,stable,absent⟩ := one_prime_meeting ρ F' Finset.univ Z inv v nz mem
    (fun i _ χ high => (good i χ high).1) no
  refine ⟨i,W,wne,stable,fun x hx M sym occ => ?_⟩
  by_contra! gt
  exact absent x hx (A.char i M) ⟨M,sym,gt,rfl⟩ occ

end ACSP.Shear

namespace ACSP.Sp
open Matrix Frequency Shear Filter Topology
open scoped Matrix

variable {P k G I V : Type*} [Field P] [Field k] [Group G] [AddCommGroup V]
    [Module k V] {ψ : P → kˣ} {K : Set (Mat P)}
    [TopologicalSpace P] [IsTopologicalRing P] [ContinuousInv₀ P] [T2Space P]

namespace Factors

variable (J : Factors P G I) (ρ : G →* V ≃ₗ[k] V)
    (add : ∀ a b, ψ (a+b) = ψ a * ψ b)

theorem choose_meeting [Fintype I] [NeZero (2 : P)] [IsAlgClosed k]
    (Z : Submodule k V) (inv : ∀ i g, ∀ y ∈ Z, ρ (J.j i g) y ∈ Z)
    (t : ℕ) (ht : (t : P) ≠ 0) (tk : (t : k) ≠ 0)
    (lim : Tendsto (fun n : ℕ => (t : P)^n) atTop (𝓝 0))
    (compact : IsCompact K) (units : ∀ n, ∀ X ∈ K, IsUnit (g (t : P) n X))
    (lc : IsLocallyConstant ψ) (sm : ∀ i x, IsLocallyConstant (fun h => ρ (J.j i h) x))
    (exclude : Exclusion ρ (J.coordinates add units)) (v : V) (nz : v ≠ 0) (mem : v ∈ Z) :
    ∃ i : I, ∃ W : Submodule k V, (∃ y ∈ W, y ∈ Z ∧ y ≠ 0) ∧
      ∃ stable : ∀ g y, y ∈ W → ρ g y ∈ W,
      ∀ x : W, ∀ M : Mat P, M.IsSymm →
        freq add ((Shear.restrict ρ W stable).comp (J.j i)) M x → M.rank ≤ 1 := by
  obtain ⟨i,W,ne,stable,rank⟩ := rank_bound_meeting ρ (J.coordinates add units) Z
    (by rintro i _ ⟨g,rfl⟩; exact inv i g) ht lim compact lc add
    (fun i M _ => J.averaging ρ add units lc t tk lim sm i M)
    (fun i U _ x => smooth_change (ρ.comp (J.j i)) (sm i) x U) exclude v nz mem
  refine ⟨i,W,ne,stable,?_⟩
  intro x M sym occ
  apply rank _ x.property M sym
  apply J.frequency_in_image ρ add units i
  let μ := (ρ.comp (J.j i)).comp (N (Fin 3) P).subtype
  have per : LocalPeriods μ := periods_of_smooth μ t tk (shrink lim)
    (fun y => (sm i y).comp_continuous continuous_subtype_val)
  exact (exact_inclusion μ (fun a b => (commute a b).map μ) per
    (((Shear.restrict ρ W stable).comp (J.j i)).comp (N (Fin 3) P).subtype)
    W.subtype Subtype.val_injective (fun _ _ => rfl) (traceChar add M) x).mp occ

end Factors
end ACSP.Sp

