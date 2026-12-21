import ACSP.NormPeriod
import Mathlib.Algebra.Module.ZLattice.Summable

/-! # A summable power of the largest absolute value -/
namespace ACSP.PrimeSeries
open NumberField IsDedekindDomain Filter Topology Ideal Asymptotics
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [NumberField K]
local notation "Pl" => HeightOneSpectrum (𝓞 K)
local notation "Idl" => Ideal (𝓞 K)

open NumberField.mixedEmbedding
local notation "d" => Module.finrank ℚ K

def height (x : 𝓞 K) := ‖mixedEmbedding K x‖

theorem height_nonneg (x : 𝓞 K) : 0 ≤ height x := norm_nonneg _

theorem height_pos {x : 𝓞 K} (hx : x ≠ 0) : 0 < height x := by
  unfold height
  rw [norm_pos_iff,map_ne_zero_iff _ (mixedEmbedding K).injective]
  exact_mod_cast hx

theorem height_add (x y : 𝓞 K) : height (x+y) ≤ height x + height y := by
  simp only [height,map_add]
  exact norm_add_le _ _

theorem height_neg (x : 𝓞 K) : height (-x) = height x := by simp [height]

theorem height_le {x : 𝓞 K} {r : ℝ} : height x ≤ r ↔ ∀ φ : K →+* ℂ, ‖φ x‖ ≤ r := by
  rw [height,norm_eq_sup'_normAtPlace,Finset.sup'_le_iff]
  simp only [normAtPlace_apply,Finset.mem_univ,forall_const]
  constructor
  · exact fun h φ => h (InfinitePlace.mk φ)
  · intro h w
    rw [← w.norm_embedding_eq]
    exact h _

theorem le_height (φ : K →+* ℂ) (x : 𝓞 K) : ‖φ x‖ ≤ height x :=
  height_le.mp le_rfl φ

theorem height_finite (K : Type) [Field K] [NumberField K] (r : ℝ) :
    {x : 𝓞 K | height x ≤ r}.Finite := by
  refine ((Embeddings.finite_of_norm_le K ℂ r).preimage
    (RingOfIntegers.coe_injective (K := K)).injOn).subset ?_
  exact fun x hx => ⟨x.property,height_le.mp hx⟩

theorem height_large (K : Type) [Field K] [NumberField K] (r : ℝ) :
    ∀ᶠ x : 𝓞 K in cofinite, r < height x :=
  mem_of_superset (height_finite K r).compl_mem_cofinite fun x h => lt_of_not_ge (show ¬ height x ≤ r from h)

theorem height_summable (K : Type) [Field K] [NumberField K] :
    Summable (fun x : 𝓞 K => (height x ^ (Module.finrank ℚ K + 1))⁻¹) := by
  let e := fun x : 𝓞 K => (⟨mixedEmbedding K x,x,rfl⟩ : mixedEmbedding.integerLattice K)
  have inj : Function.Injective e := fun _ _ h =>
    RingOfIntegers.coe_injective ((mixedEmbedding K).injective (congrArg Subtype.val h))
  have su := ZLattice.summable_norm_rpow (mixedEmbedding.integerLattice K)
    (-((Module.finrank ℚ K + 1 : ℕ) : ℝ)) (by
      rw [ZLattice.rank ℝ,mixedEmbedding.finrank]
      push_cast
      linarith)
  exact (su.comp_injective inj).congr (fun x => by
    change height x ^ (-((Module.finrank ℚ K + 1 : ℕ) : ℝ)) = _
    rw [Real.rpow_neg (height_nonneg _),Real.rpow_natCast])

end
end ACSP.PrimeSeries
