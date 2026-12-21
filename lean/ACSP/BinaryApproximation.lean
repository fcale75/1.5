import ACSP.LocalNormTests

/-! # Simultaneous approximation modulo norms suffices for the binary equation -/
namespace ACSP.QuadraticForms
noncomputable section

open NumberField IsDedekindDomain HeightOneSpectrum TwoLines.PrimeGenerator
open SquareClasses
variable {F : Type} [Field F] [NumberField F] {d : F} [Fact (∀ r : F, r^2 ≠ d+0*r)]
local notation "E" => QuadraticAlgebra F d 0
local notation "ι" => algebraMap F (E)
local notation "N" => QuadraticAlgebra.norm (R := F) (a := d) (b := 0)
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Pr" => HeightOneSpectrum (𝓞 (E))
local instance : NumberField E := NumberField.of_module_finite F E
variable {S : Set (HeightOneSpectrum (𝓞 F))}

local notation "K" v:max => HeightOneSpectrum.adicCompletion F v
local notation "ιv" v:max => algebraMap F (HeightOneSpectrum.adicCompletion F v)
variable {q : HeightOneSpectrum (𝓞 F)}

/-- At the finite places in S other than q prescribe a norm coset, and
at nonsplit real places prescribe signs. -/
def NormApproximation (d : F) (S : Set (HeightOneSpectrum (𝓞 F))) (q : HeightOneSpectrum (𝓞 F)) :=
  ∀ (t : ∀ v : Pl, (K v)ˣ) (sign : (F →+* ℝ) → ℝˣ), ∃ a : sUnits S,
    (∀ v ∈ S, v ≠ q →
      Units.map (ιv v).toMonoidHom a.val * (t v)⁻¹ ∈ binaryGroup ((ιv v) d)) ∧
    ∀ σ : F →+* ℝ, σ d < 0 → 0 < σ a.val.val * (sign σ).val⁻¹

omit [Fact (∀ r : F, r^2 ≠ d+0*r)] in
theorem NormApproximation.tests_met (approx : NormApproximation d S q)
    (t : ∀ i : tests d S q, (testField i)ˣ) :
    ∃ a : sUnits S, ∀ i : tests d S q,
      Units.map (testMap i).toMonoidHom a.val * (t i)⁻¹ ∈ binaryGroup (testMap i d) := by
  classical
  let tv (v : ↥(nonsplit d S \ {q})) : (K v.val)ˣ := t (.inl v)
  let ts (σ : negative d) : ℝˣ := t (.inr σ)
  let u (v : Pl) : (K v)ˣ := if h : v ∈ nonsplit d S \ {q} then tv ⟨v,h⟩ else 1
  let s (σ : F →+* ℝ) : ℝˣ := if h : σ ∈ negative d then ts ⟨σ,h⟩ else 1
  obtain ⟨a,ha,ps⟩ := approx u s
  refine ⟨a,?_⟩
  rintro (⟨v,h⟩ | ⟨σ,h⟩)
  · have hv := ha v h.1.1 h.2
    unfold u at hv
    simp only [h, dite_true] at hv
    exact hv
  have hp := ps σ h
  unfold s at hp
  simp only [h, dite_true] at hp
  exact positive_binary (u := Units.map σ.toMonoidHom a.val *
    (ts ⟨σ,h⟩)⁻¹) (by rw [Units.val_mul,Units.val_inv_eq_inv_val]; exact hp) (σ d)

theorem norm_of_approximation (fin : S.Finite) (pr : PrincipalAway S)
    (up : PrincipalAway (primesAbove (E) S)) (unr : UnramifiedAway (E) S)
    (hq : q ∈ nonsplit d S) (approx : NormApproximation d S q)
    (x : sUnits S) (pos : ∀ σ : F →+* ℝ, 0 < σ x.val.val)
    (loc : ∀ v : Pl, v ≠ q → ∃ r s : K v, r^2 - (ιv v) d * s^2 = (ιv v) x.val.val) :
    ∃ r s : F, r^2-d*s^2 = x.val.val := by
  have fn : (nonsplit d S).Finite := fin.subset fun _ h => h.1
  have : Finite ↥(nonsplit d S \ {q}) := fn.sdiff.to_subtype
  refine binary_selmer fin pr up unr (test_count fin hq) testField testMap test_miss
    approx.tests_met x ?_
  rintro (v|σ)
  · exact loc v.val v.property.2
  have real (a b : ℝ) (hb : 0 < b) : ∃ r s : ℝ, r^2 - a*s^2 = b :=
    ⟨Real.sqrt b,0,by simp [Real.sq_sqrt hb.le]⟩
  exact real (σ.val d) (σ.val x.val.val) (pos σ.val)

end
end ACSP.QuadraticForms

