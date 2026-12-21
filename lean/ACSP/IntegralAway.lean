import ACSP.PairedPlaces
import ACSP.FullLevelUnits
import ACSP.SimilitudeIdeles

/-!
# Ordinary integrality outside t suffices for both characters

Impose the entry conditions for the rational group on one
level away from t. The principal subgroup at t supplies all
the remaining inequalities, in either choice of basis.
-/
namespace ACSP.Picard.Sim
open Matrix Shear NumberField IsDedekindDomain Auxiliary
open scoped Matrix
noncomputable section
variable {t q : ℕ} [Fact t.Prime]
open FiniteIdeles HeightOneSpectrum
variable {E R : Type} [Field E] [NumberField E] [Group R]

theorem integral_det (v : HeightOneSpectrum (𝓞 E)) (A : Mat E)
    (h : ∀ i j, v.valuation E (A i j) ≤ 1) : v.valuation E A.det ≤ 1 := by
  let O := (v.valuation E).integer
  let B : Mat O := fun i j => ⟨A i j,h i j⟩
  have e : O.subtype B.det = A.det := RingHom.map_det _ _
  rw [← e]
  exact B.det.property

theorem CompactValues.of_bounded (χ : R →* Eˣ)
    (h : ∀ x (v : HeightOneSpectrum (𝓞 E)), v.valuation E (χ x).val ≤ 1) :
    CompactValues χ := by
  have bound (x : R) : ((FiniteIdeles.data E).δ (χ x)).val ∈ FiniteIdeles.integral E := by
    apply (integral_iff _).mpr
    intro v
    rw [show FiniteIdeles.val v ((FiniteIdeles.data E).δ (χ x)) = _ from agrees v (χ x),← WithZero.coe_le_coe,
      valuationOfNeZero_eq,WithZero.coe_one]
    exact h x v
  refine ⟨(FiniteIdeles.integral E).units,integral_units E,fun x => ?_⟩
  rw [Submonoid.mem_units_iff]
  refine ⟨bound x,?_⟩
  simpa only [map_inv] using bound x⁻¹

variable [StarRing E] [Algebra ℚ E] {T : Type} [Group T]

structure IntegralAway (t : ℕ) {H : Mat E} (δ : GU H →* T) (K : Subgroup T) : Prop where
  multiplier : ∀ x, δ x ∈ K → ∀ v : HeightOneSpectrum (𝓞 ℚ), (t : 𝓞 ℚ) ∉ v.asIdeal →
    v.valuation ℚ x.val.1.val ≤ 1
  entries : ∀ x, δ x ∈ K → ∀ v : HeightOneSpectrum (𝓞 E), (t : 𝓞 E) ∉ v.asIdeal →
    ∀ i j, v.valuation E (x.val.2.val i j) ≤ 1

section
variable {F : Type} [Field F] [NumberField F] {a : F} [Fact (∀ r : F, r ^ 2 ≠ a + 0*r)]
local notation "L" => QuadraticAlgebra F a 0
local instance : NumberField L := NumberField.of_module_finite F L
variable {I : Type} {H : GL (Fin 3) (QuadraticAlgebra F a 0)}

def Covers (σ : I → L →+* ℚ_[t]) : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 L), (t : 𝓞 L) ∈ v.asIdeal →
    ∃ i, v = EmbeddingPrime.place (σ i) ∨ v = EmbeddingPrime.place ((σ i).comp (starRingEnd L))

theorem IntegralAway.levels {δ : GU H.val →* T} {K : Subgroup T}
    (away : IntegralAway t δ K) {σ : I → L →+* ℚ_[t]} (cov : Covers σ)
    (C : I → GL (Fin 3) ℚ_[t]) (q : ℕ) :
    ComponentGroup H.val (Cosets.lattice δ (atSplit σ C) K q) q σ C := by
  refine ⟨fun _ hx => Cosets.lattice_le δ (atSplit σ C) K q hx,?_,?_,
    fun _ hx => mem_full.mp ((Cosets.mem _ _ _ _ _).mp hx).choose_spec.2⟩
  · apply CompactValues.of_bounded
    intro x v
    obtain ⟨h,k,deep⟩ := (Cosets.mem _ _ _ _ _).mp x.property
    by_cases hv : (t : 𝓞 ℚ) ∈ v.asIdeal
    · rw [EmbeddingPrime.rational v hv]
      exact (EmbeddingPrime.of_norm_one _ _ (split_units (GeneralLinearGroup.det H).ne_zero h deep).1).le
    exact away.multiplier ⟨_,h⟩ k v hv
  apply CompactValues.of_bounded
  intro x v
  obtain ⟨h,k,deep⟩ := (Cosets.mem _ _ _ _ _).mp x.property
  by_cases hv : (t : 𝓞 L) ∈ v.asIdeal
  · obtain ⟨i,eq⟩ := cov v hv
    obtain ⟨u,u'⟩ := (split_units (GeneralLinearGroup.det H).ne_zero h deep).2 i
    rcases eq with rfl|rfl
    · exact (EmbeddingPrime.of_norm_one _ _ u).le
    exact (EmbeddingPrime.of_norm_one ((σ i).comp (starRingEnd L)) x.val.2.val.det u').le
  exact integral_det v _ (away.entries ⟨_,h⟩ k v hv)

end

end
end ACSP.Picard.Sim
