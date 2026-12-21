import ACSP.InertiaAndUnits

/-! # Matching the Frobenius value by choosing a uniformizer -/
namespace ACSP.QuadraticForms
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum FiniteIdeles Hecke LocalGroups TwoLines
open LocalQuaternion LocalInertia IsUltrametricDist
open scoped NumberField.AdeleRing Classical
attribute [local instance] Hermitian.PrimeTopology.field Hermitian.PrimeTopology.charZero
  LocalInertia.closureNorm LocalInertia.ultra FiniteIdeles.proper
variable {F : Type} [Field F] [NumberField F] {q : HeightOneSpectrum (𝓞 F)}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Ad" => 𝔸ᶠ[F]ˣ
local notation "K" => q.adicCompletion F
local notation "Ω" => AlgebraicClosure (q.adicCompletion F)
local notation "ι" => algebraMap K Ω
variable {P : FrobeniusPlaces F} {a : Fˣ} {η : Galois F →* C2} {χ : 𝔸ᶠ[F]ˣ →* C2}
local notation "j" => algebraMap F K

theorem adjust_uniformizer {π u : 𝔸ᶠ[F]ˣ} (hπ : Uniformizer q π)
    (hu : u ∈ SupportedUnits q) : Uniformizer q (π*u) := by
  constructor
  · intro w ne
    change (component w (π*u)).val = 1
    rw [map_mul,Units.val_mul,component_val,component_val,hπ.1 w ne,hu.1 w ne,one_mul]
  rw [← coe_val,map_mul,(units_iff _).mp hu.2 q,mul_one,coe_val,hπ.2]

theorem ramified_value (h : ¬ ∀ z ∈ SupportedUnits q, χ z = 1) (t : C2) :
    ∃ π, Uniformizer q π ∧ t = χ π := by
  obtain ⟨π,hπ⟩ := exists_idele_uniformizer q
  by_cases e : t = χ π
  · exact ⟨π,hπ,e⟩
  push Not at h
  obtain ⟨u,hu,h⟩ := h
  have ne : t / χ π ≠ 1 := mt div_eq_one.mp e
  refine ⟨_,adjust_uniformizer hπ hu,?_⟩
  rw [map_mul,← quadratic_eq ne h,mul_div_cancel]

theorem unramified_value (h : ∀ z ∈ SupportedUnits q, χ z = 1)
    (hit : ∃ x : (K)ˣ, χ (atOnePlace q x) ≠ 1) {π : 𝔸ᶠ[F]ˣ} (hπ : Uniformizer q π) :
    χ π ≠ 1 := by
  intro e
  obtain ⟨x,hx⟩ := hit
  let y := atOnePlace q x
  let n := (val q y).toAdd
  have sup : Supported q (y*π^n) := by
    intro v ne
    change (component v (y*π^n)).val = 1
    have a : component v π = 1 := Units.ext (hπ.1 v ne)
    rw [map_mul,map_zpow,a,one_zpow,mul_one]
    exact supported_single q x v ne
  have unit : y*π^n ∈ (integral F).units := by
    apply (units_iff _).mpr
    intro v
    by_cases d : v = q
    · subst v
      rw [map_mul,map_zpow,hπ.value,← ofAdd_zsmul]
      apply Multiplicative.toAdd.injective
      simp [n]
    exact sup.outside v d
  have t := h _ ⟨sup,unit⟩
  rw [map_mul,map_zpow,e,one_zpow,mul_one] at t
  exact hx t

theorem norm_frobenius (ar : P.arithmetic) (root : RootCharacter η a)
    (ns : ¬ IsSquare a.val) (ne : χ ≠ 1) (ker : globalNormSubgroup a.val ≤ χ.ker) (q : Pl) :
    ∃ π, Uniformizer q π ∧ η (P.frob q) = χ π := by
  by_cases h : ∀ z ∈ SupportedUnits q, χ z = 1
  · obtain ⟨π,hπ⟩ := exists_idele_uniformizer q
    refine ⟨π,hπ,?_⟩
    by_cases split : IsSquare (algebraMap F (q.adicCompletion F) a.val)
    · obtain ⟨g,hg⟩ := P.frob_in_range q
      rw [← hg,(root.split_iff (P.completion q)).mpr split g]
      exact (MonoidHom.mem_ker.mp (ker (split_supported a.ne_zero split hπ.1))).symm
    have unr := (norm_inertia ar root ns ne ker q).mpr h
    exact quadratic_eq (nonsplit_frobenius ar root split unr)
      (unramified_value h (norm_detects ns ker ne split) hπ)
  exact ramified_value h _

end
end ACSP.QuadraticForms
