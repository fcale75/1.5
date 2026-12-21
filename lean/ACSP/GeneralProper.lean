import ACSP.DualIntegrality
import ACSP.ProperFrame

/-!
# Proper discontinuity for any nondegenerate ternary form

The stabilizer used in the finiteness proof can be replaced
by one at a deeper level without changing the orbit spaces.
Only the archimedean bound depends on the symmetric space.
-/
namespace ACSP.Picard.Sim
open Matrix Shear NumberField IsDedekindDomain Auxiliary QuasiSplit Transport
open scoped Matrix
noncomputable section
variable {F I T D : Type} [Field F] [NumberField F] {a : F}
    [Fact (∀ r : F, r ^ 2 ≠ a + 0*r)] [Group T] {t q : ℕ} [Fact t.Prime]
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E
variable {H : GL (Fin 3) (QuadraticAlgebra F a 0)} {δ : GU H.val →* T}
    {U K : Subgroup T} {σ : I → QuadraticAlgebra F a 0 →+* ℚ_[t]} [Finite I]
    [TopologicalSpace D] [MulAction (GU H.val) D]

theorem IntegralAway.finite_deep (h : IntegralAway t δ U) (cov : Covers σ)
    (bounds : MatrixBounds H.val D) :
    ∃ n, FiniteAt (δ.prod ((atSplit σ (fun _ => 1)).comp (GU H.val).subtype))
      (U.prod (fullLevel t I n)) D := by
  obtain ⟨n,deep⟩ := conjugate_deep H σ
  refine ⟨n,?_⟩
  intro L M l m
  apply (bounds.finite l m).subset
  rintro x ⟨⟨u,g⟩,move⟩
  have one := h.multiplier_one (σ := σ) (q := n) x u g
  refine ⟨one,move,?_⟩
  intro j l
  apply integral_of_bounds
  intro v
  by_cases hv : (t : 𝓞 E) ∈ v.asIdeal
  · obtain ⟨i,rfl|rfl⟩ := cov v hv
    · exact valuation_of_bound _ _ (split_integral (σ := σ) (q := n) (x := x.val) g i j l)
    exact valuation_of_bound _ _ (deep x one g i j l)
  exact h.entries x u v hv j l

variable [TopologicalSpace T] [IsTopologicalGroup T] [ContinuousConstSMul (GU H.val) D]

theorem IntegralAway.proper_of_bounds (h : IntegralAway t δ U) (cov : Covers σ)
    (bounds : MatrixBounds H.val D) (cp : IsCompact (K : Set T)) (op : IsOpen (U : Set T)) :
    let _ : MulAction (GU H.val) (T ⧸ K) := Cosets.left δ K
    ProperlyDiscontinuousSMul (GU H.val)
      (Ball.Copies ((atSplit σ (fun _ => 1)).comp (GU H.val).subtype) (T ⧸ K) D 0) := by
  obtain ⟨_,fin⟩ := h.finite_deep cov bounds
  exact Cosets.proper cp op fin

end
end ACSP.Picard.Sim
