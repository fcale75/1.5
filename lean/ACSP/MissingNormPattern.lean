import ACSP.BinaryFromSplit

/-! # Some pattern of local quadratic norm cosets is missed globally

Include *all* nonsplit places in S and all nonsplit real places.
If every pattern occurred, omitting one place would still give all
patterns. The Selmer count would force a global norm for the pattern
failing at the omitted place alone.
-/
namespace ACSP.QuadraticForms
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum SquareClasses FiniteIdeles Filter Hecke
open scoped NumberField.AdeleRing Classical
variable {F : Type} [Field F] [NumberField F] {d : F}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Ad" => 𝔸ᶠ[F]ˣ
local notation "E" => QuadraticAlgebra F d 0
local notation "K" v:max => HeightOneSpectrum.adicCompletion F v
local notation "ιv" v:max => algebraMap F (HeightOneSpectrum.adicCompletion F v)
variable {S : Set (HeightOneSpectrum (𝓞 F))} {q : HeightOneSpectrum (𝓞 F)}

def AllNormPatterns (d : F) (S : Set (HeightOneSpectrum (𝓞 F))) : Prop :=
  ∀ (t : ∀ v : Pl, (K v)ˣ) (sign : (F →+* ℝ) → ℝˣ), ∃ a : sUnits S,
    (∀ v ∈ S, localization v a.val * (t v)⁻¹ ∈ binaryGroup ((ιv v) d)) ∧
    ∀ σ : F →+* ℝ, σ d < 0 → 0 < σ a.val.val * (sign σ).val⁻¹

variable [Fact (∀ r : F, r^2 ≠ d+0*r)]
local instance : NumberField E := NumberField.of_module_finite F E

theorem missing_pattern (fin : S.Finite) (pr : PrincipalAway S)
    (up : PrincipalAway (primesAbove (E) S)) (unr : UnramifiedAway (E) S)
    (hq : q ∈ nonsplit d S) : ¬ AllNormPatterns d S := by
  intro full
  have approx : NormApproximation d S q := by
    intro t sign
    obtain ⟨a,ha,hs⟩ := full t sign
    exact ⟨a,fun v hv _ => ha v hv,hs⟩
  obtain ⟨z,nz,miss⟩ := LocalQuaternion.missing_norm q hq.2
  let y := Units.mk0 z nz
  let t : ∀ v : Pl, (K v)ˣ := Function.update (fun _ => 1) q y
  obtain ⟨x,hx,pos⟩ := full t (fun _ => 1)
  have fn : (nonsplit d S).Finite := fin.subset fun _ h => h.1
  have : Finite ↥(nonsplit d S \ {q}) := fn.sdiff.to_subtype
  have norm : x.val ∈ binaryGroup d := by
    apply (binary_mem _ _).mpr
    refine binary_selmer fin pr up unr (test_count fin hq) testField testMap test_miss
      approx.tests_met x ?_
    rintro (v|σ)
    · have ne : v.val ≠ q := v.property.2
      have hv := hx v.val v.property.1.1
      simp only [t,Function.update_of_ne ne,inv_one,mul_one] at hv
      exact (binary_mem _ _).mp hv
    have h : 0 < σ.val x.val.val := by simpa using pos σ.val σ.property
    exact (binary_mem _ (Units.map σ.val.toMonoidHom x.val)).mp (positive_binary h _)
  have localNorm : localization q x.val ∈ binaryGroup ((ιv q) d) :=
    (binary_class_mem _ _).mp (binary_map (ιv q) d ((binary_class_mem _ _).mpr norm))
  have h := hx q hq.1
  simp only [t,Function.update_self] at h
  have mem : y ∈ binaryGroup ((ιv q) d) :=
    (binaryGroup _).inv_mem ((binaryGroup _).mul_mem_cancel_left localNorm |>.mp h) |>
      fun h => by simpa only [inv_inv] using h
  exact miss ((binary_mem _ _).mp mem)

end
end ACSP.QuadraticForms
