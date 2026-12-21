import ACSP.SplitIntegralEntries
import ACSP.CompactTransports
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

/-!
# Integral matrices in a compact part of the real group

Uniform bounds on all complex embeddings leave only finitely
many possibilities for each algebraic integer. The rational
multiplier is one at the principal level.
-/
namespace ACSP.Picard.Sim
open Matrix Shear NumberField IsDedekindDomain Auxiliary QuasiSplit Transport
open scoped Matrix
noncomputable section
variable {E I T : Type} [Field E] [StarRing E] [Algebra ℚ E] [Group T]
    {t q : ℕ} [Fact t.Prime]

omit [StarRing E] [Algebra ℚ E] in
theorem integral_of_bounds [NumberField E] (x : E)
    (h : ∀ v : HeightOneSpectrum (𝓞 E), v.valuation E x ≤ 1) : IsIntegral ℤ x := by
  suffices mem : x ∈ (algebraMap (𝓞 E) E).range by
    obtain ⟨y,hy⟩ := mem
    rw [← hy]
    exact y.property
  apply HeightOneSpectrum.mem_integers_of_valuation_le_one
  exact h

variable {H : Mat E}

section
variable [NumberField E] {δ : GU H →* T} {U : Subgroup T} {σ : I → E →+* ℚ_[t]}

theorem IntegralAway.multiplier_one (h : IntegralAway t δ U) (x : GU H)
    (u : δ x ∈ U) (g : atSplit σ (fun _ => 1) x.val ∈ fullLevel t I q) : x.val.1 = 1 := by
  have integral (y : GU H) (v : δ y ∈ U)
      (e : atSplit σ (fun _ => 1) y.val ∈ fullLevel t I q) : IsIntegral ℤ y.val.1.val := by
    apply integral_of_bounds
    intro p
    by_cases hp : (t : 𝓞 ℚ) ∈ p.asIdeal
    · rw [EmbeddingPrime.rational p hp]
      exact valuation_of_bound _ _ (full_units e).1.le
    exact h.multiplier y v p hp
  have inv : atSplit σ (fun _ => 1) (x⁻¹).val ∈ fullLevel t I q := by
    rw [Subgroup.coe_inv,map_inv]
    exact Subgroup.inv_mem _ g
  have v : δ x⁻¹ ∈ U := by rw [map_inv]; exact U.inv_mem u
  exact ((mem_full.mp g).multiplier (integral x u g) (integral x⁻¹ v inv) rfl).1

end

variable {D : Type} [TopologicalSpace D] [MulAction (GU H) D]

def MatrixBounds (H : Mat E)
    (D : Type) [TopologicalSpace D] [MulAction (GU H) D] : Prop :=
  ∀ K L : Set D, IsCompact K → IsCompact L → ∃ M : ℝ, ∀ x : GU H,
    x.val.1 = 1 → meets x K L →
      ∀ i j, ∀ φ : E →+* ℂ, ‖φ (x.val.2.val i j)‖ ≤ M

abbrev BoundedAtInfinity (E : Type) [Field E] [StarRing E] [Algebra ℚ E]
    (D : Type) [TopologicalSpace D] [MulAction (GU (witt (1:E))) D] :=
  MatrixBounds (witt (1:E)) D

theorem MatrixBounds.finite [NumberField E] (h : MatrixBounds H D)
    {K L : Set D} (k : IsCompact K) (l : IsCompact L) :
    {x : GU H | x.val.1 = 1 ∧ meets x K L ∧ ∀ i j, IsIntegral ℤ (x.val.2.val i j)}.Finite := by
  obtain ⟨M,b⟩ := h K L k l
  let S := {a : E | IsIntegral ℤ a ∧ ∀ φ : E →+* ℂ, ‖φ a‖ ≤ M}
  have : Finite S := (Embeddings.finite_of_norm_le E ℂ M).to_subtype
  let R := {x : GU H | x.val.1 = 1 ∧ meets x K L ∧ ∀ i j, IsIntegral ℤ (x.val.2.val i j)}
  let f : R → Fin 3 → Fin 3 → S := fun x i j =>
    ⟨x.val.val.2.val i j,x.property.2.2 i j,b _ x.property.1 x.property.2.1 i j⟩
  have inj : Function.Injective f := by
    intro x y e
    refine Subtype.ext (Subtype.ext (Prod.ext (x.property.1.trans y.property.1.symm)
      (Units.ext (Matrix.ext fun i j => ?_))))
    exact congrArg Subtype.val (congrFun (congrFun e i) j)
  exact Set.finite_coe_iff.mp (Finite.of_injective f inj)

end
end ACSP.Picard.Sim
