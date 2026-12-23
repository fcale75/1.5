import ACSP.OddTowerInner

/-! # Conjugation at a level specified by the subgroup away from a place -/
namespace ACSP.Sp.Parameter.Depth
open Kernel Levels Arithmetic
noncomputable section
variable {S G k : Type} [Group S] [Group G] [Field k] [TopologicalSpace G]
    [IsTopologicalGroup G]
    {δ : S →* G} {U : OpenSubgroup G} {W : Subgroup G}
variable {I P : Type} [Fintype I] [DecidableEq I] [NontriviallyNormedField P]
    {O : Subring P} {t : P}
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous Sp.symplectic_topology
variable [ProperSpace P] (H : Detection.Factor (GroupSp I P) G)
    (inc : Continuous H.incl) (pr : Continuous H.proj) (int : Integral O)
    (V₀ : OpenSubgroup G) (cp : IsCompact (V₀ : Set G)) (dense : DenseRange δ)

theorem normalizer_at_level (f r : S ≃* S) (a : S) (e : G ≃ₜ* G)
    (rat : ∀ x, f x = a * r x * a⁻¹) (sq : ∀ x, δ (r x) = e (δ x))
    (away : ∀ x, H.outside (δ (f x)) ∈ V₀ ↔ H.outside (δ x) ∈ V₀)
    {s : Pˣ} (T : Vec I P ≃ₗ[P] Vec I P)
    (mult : ∀ x y, form (T x) (T y) = s.val * form x y)
    (local_eq : ∀ g x, T (act (H.proj g) x) = act (H.proj (e g)) (T x)) :
    Nonempty ((atPlace H inc pr int V₀ cp dense).Normalizer s) :=
  (atPlace H inc pr int V₀ cp dense).normalizer_of_inner f r a e rat sq away T mult local_eq

end
end ACSP.Sp.Parameter.Depth
