import ACSP.HilbertDivisionDepth
import ACSP.DivisionLocalFactor

/-! # Determination of the division algebra factor at positive radical level -/
namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain Matrix ClassSet FiniteIdeles Hecke
open Hermitian Hermitian.QuaternionModel Weil Picard OddDivision LocalInertia
open Arithmetic Arithmetic.FiniteIsometries Arithmetic.FiniteIsometries.SplitReduction
open scoped NumberField.AdeleRing
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "K₂" => PadicAlgCl 2

variable {v : HeightOneSpectrum (𝓞 F)} {D : Type} [NormedDivisionRing D]


variable [IsUltrametricDist D] [ProperSpace D] [StarRing D] [Algebra (v.adicCompletion F) D]
    (C : QuaternionModel (v.adicCompletion F) D)
    {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] [Nontrivial E]
    {τ : Dˣ →* E ≃ₗ[ℂ] E} {j : ℕ}

omit [ProperSpace D] [StarRing D] [Algebra (v.adicCompletion F) D] [FiniteDimensional ℂ E] in
theorem positive_level_moves (pos : 0 < j) (least : IsLeast (radicalLevels τ) j) :
    ∃ u ∈ principalUnits D, τ u ≠ 1 := by
  by_contra! trivial
  obtain ⟨x,nz⟩ := exists_ne (0:E)
  apply pos.not_ge
  apply least.2
  refine ⟨x,nz,?_⟩
  rintro u ⟨z,hz,eq⟩
  rw [zero_add,Submodule.pow_one] at hz
  have hu : u ∈ principalUnits D := by
    change ‖u.val - 1‖ < 1
    rw [eq,add_sub_cancel_left]
    exact hz
  rw [trivial u hu]
  rfl

set_option maxHeartbeats 1100000 in
theorem radical_factor (norm : ∀ x, ‖x‖ = C.absolute x) (odd : AwayFromTwo v)
    (sm : Smooth τ) (ir : ∀ U, Stable τ U → U ≠ ⊥ → U = ⊤)
    (pos : 0 < j) (least : IsLeast (radicalLevels τ) j)
    {ψ : v.adicCompletion F →+ Additive ℂˣ}
    (hp : PrimitiveLocal (F := F) (v := v) (k := ℂ) ψ) (q : ℂˣ) :
    FactorExponent C ψ τ q (2+j) := by
  obtain ⟨d,last⟩ := last_unit sm (positive_level_moves pos least)
  obtain ⟨n,_,val⟩ := last_exponent C norm last
  have l := last_depth C norm ir last val
  have l' := (normalized_level_iff C norm τ ((j:ℚ)/2)).mpr ⟨j,least,rfl⟩
  have eq : (n:ℚ) = j := by linarith [l.unique l']
  have nj : n = j := by exact_mod_cast eq
  subst n
  exact (exponent_of_level C norm ir last odd val).factor C norm ir odd hp last q

end
end ACSP.LocalGroups
