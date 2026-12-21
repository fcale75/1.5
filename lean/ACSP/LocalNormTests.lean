import ACSP.CountRealPlaces

/-! # The local tests remaining after omitting a nonsplit finite place -/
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

abbrev tests (d : F) (S : Set (HeightOneSpectrum (𝓞 F))) (q : HeightOneSpectrum (𝓞 F)) :=
  ↥(nonsplit d S \ {q}) ⊕ ↥(negative d)

theorem test_count (fin : S.Finite) (hq : q ∈ nonsplit d S) :
    2 * (Nat.card (InfinitePlace F) + S.ncard) ≤ Nat.card (tests d S q) + 1 +
      (Nat.card (InfinitePlace (E)) + (primesAbove (E) S).ncard) := by
  have fn : (nonsplit d S).Finite := fin.subset fun _ h => h.1
  have : Finite ↥(nonsplit d S \ {q}) := fn.sdiff.to_subtype
  unfold tests
  rw [Nat.card_sum,Nat.card_coe_set_eq,Nat.card_coe_set_eq]
  have real := arch_place_bound (d := d)
  have finite := finite_place_bound (d := d) fin
  have card := Set.ncard_sdiff_singleton_add_one hq fn
  omega

abbrev testField : tests d S q → Type :=
  Sum.elim (fun v => K v.val) (fun _ => ℝ)

scoped instance testField_field (i : tests d S q) : Field (testField i) :=
  match i with
  | .inl v => inferInstanceAs (Field (K v.val))
  | .inr _ => inferInstanceAs (Field ℝ)

def testMap : ∀ i : tests d S q, F →+* testField i
  | .inl v => ιv v.val
  | .inr σ => σ.val

omit [Fact (∀ r : F, r^2 ≠ d+0*r)] in
theorem test_miss (i : tests d S q) :
    ∃ t : (testField i)ˣ, t ∉ binaryGroup (testMap i d) := by
  cases i with
  | inl v =>
    obtain ⟨t,ne,h⟩ := LocalQuaternion.missing_norm v.val v.property.1.2
    exact ⟨Units.mk0 t ne,mt (binary_mem _ _).mp h⟩
  | inr σ =>
    refine ⟨(-1 : ℝˣ),?_⟩
    intro h
    obtain ⟨r,s,e⟩ := (binary_mem (σ.val d) (-1)).mp h
    have le := mul_nonpos_of_nonpos_of_nonneg (show σ.val d < 0 from σ.property).le (sq_nonneg s)
    change r^2 - σ.val d * s^2 = -1 at e
    linarith [sq_nonneg r]

theorem positive_binary {u : ℝˣ} (pos : 0 < u.val) (a : ℝ) : u ∈ binaryGroup a := by
  exact (binary_mem a u).mpr ⟨Real.sqrt u.val,0,by simp [Real.sq_sqrt pos.le]⟩

end
end ACSP.QuadraticForms

