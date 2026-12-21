import ACSP.IntegralStabilizer
import ACSP.ProperCosets

/-!
# Proper discontinuity from the estimates at infinity

Global integrality follows from integrality away from t together
with the two computations at every pair of split places above t.
-/
namespace ACSP.Picard.Sim
open Matrix Shear NumberField IsDedekindDomain Auxiliary QuasiSplit Transport
open scoped Matrix
noncomputable section
variable {F I T D : Type} [Field F] [NumberField F] {a : F}
    [Fact (∀ r : F, r ^ 2 ≠ a + 0*r)] [Group T] {t q : ℕ} [Fact t.Prime]
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E
local notation "H" => witt (1 : E)
variable {δ : GU (witt (1 : QuadraticAlgebra F a 0)) →* T} {U K : Subgroup T}
    {σ : I → QuadraticAlgebra F a 0 →+* ℚ_[t]}

theorem IntegralAway.integral_entries (h : IntegralAway t δ U) (cov : Covers σ)
    (x : GU H) (u : δ x ∈ U) (g : atSplit σ (fun _ => 1) x.val ∈ fullLevel t I q)
    (j l : Fin 3) : IsIntegral ℤ (x.val.2.val j l) := by
  apply integral_of_bounds
  intro v
  by_cases hv : (t : 𝓞 E) ∈ v.asIdeal
  · obtain ⟨i,rfl|rfl⟩ := cov v hv
    · exact valuation_of_bound _ _ (split_integral g i j l)
    exact valuation_of_bound _ _ (split_star_integral (x := x) g i j l)
  exact h.entries x u v hv j l

variable [TopologicalSpace D] [MulAction (GU (witt (1 : QuadraticAlgebra F a 0))) D]

theorem IntegralAway.finite_at (h : IntegralAway t δ U) (cov : Covers σ)
    (bounds : BoundedAtInfinity E D) :
    FiniteAt (δ.prod ((atSplit σ (fun _ => 1)).comp (GU H).subtype))
      (U.prod (fullLevel t I 0)) D := by
  intro L M l m
  apply (bounds.finite l m).subset
  rintro x ⟨⟨u,g⟩,move⟩
  exact ⟨h.multiplier_one x u g,move,h.integral_entries cov x u g⟩

variable [TopologicalSpace T] [IsTopologicalGroup T] [Finite I]
    [ContinuousConstSMul (GU (witt (1 : QuadraticAlgebra F a 0))) D]

theorem IntegralAway.proper (h : IntegralAway t δ U) (cov : Covers σ)
    (bounds : BoundedAtInfinity E D) (cp : IsCompact (K : Set T)) (op : IsOpen (U : Set T)) :
    let _ : MulAction (GU H) (T ⧸ K) := Cosets.left δ K
    ProperlyDiscontinuousSMul (GU H)
      (Ball.Copies ((atSplit σ (fun _ => 1)).comp (GU H).subtype) (T ⧸ K) D 0) :=
  Cosets.proper cp op (h.finite_at cov bounds)

end
end ACSP.Picard.Sim
