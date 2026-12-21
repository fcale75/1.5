import ACSP.InertiaOfEven
import ACSP.InertiaFrobenius

/-! # The action of inertia and arithmetic Frobenius on a local square root -/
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

theorem residue_descent (ar : P.arithmetic) (x : Ω) (hx : ‖x‖ ≤ 1)
    (h : ‖P.lift q x - x‖ < 1) : ∃ b : K, ‖x - (ι) b‖ < 1 := by
  apply Arithmetic.FiniteIsometries.AtOdd.fixed_lift hx
  rw [← sub_add_sub_cancel _ (P.lift q x) x]
  apply (norm_add_le_max _ _).trans_lt
  rw [norm_sub_rev _ (P.lift q x)]
  exact max_lt (ar q x hx) h

theorem inertia_even_iff (ar : P.arithmetic) (root : RootCharacter η a)
    (ns : ¬ IsSquare ((j) a.val)) :
    (∀ g ∈ P.inertiaGroup q, η g = 1) ↔
      ∀ x : (K)ˣ, x ∈ binaryGroup ((j) a.val) → SquareSize x.val := by
  obtain ⟨y,sq,act⟩ := root.at_place (P.completion q)
  change y ^ 2 = (ι) ((j) a.val) at sq
  change ∀ g, η (P.decomposition q g) = 1 ↔ g y = y at act
  constructor
  · intro h
    apply even_of_inertia sq ns
    exact fun g hg => (act g).mp (h _ ⟨g,hg,rfl⟩)
  rintro even _ ⟨g,hg,rfl⟩
  exact (act g).mpr (inertia_of_even sq ns (P.lift q) (residue_descent ar) even g hg)

theorem nonsplit_frobenius (ar : P.arithmetic) (root : RootCharacter η a)
    (ns : ¬ IsSquare ((j) a.val)) (unr : ∀ g ∈ P.inertiaGroup q, η g = 1) :
    η (P.frob q) ≠ 1 := by
  intro h
  obtain ⟨y,sq,act⟩ := root.at_place (P.completion q)
  change y ^ 2 = (ι) ((j) a.val) at sq
  change ∀ g, η (P.decomposition q g) = 1 ↔ g y = y at act
  have fixed : ∀ g ∈ inertia K, g y = y := fun g hg => (act g).mp (unr _ ⟨g,hg,rfl⟩)
  have eq : P.decomposition q (P.lift q) = P.frob q := by
    exact AlgEquiv.ext fun x => (P.embed q).injective (by rw [P.decomposition_action,P.action])
  obtain ⟨b,e⟩ := LocalInertia.descend (P.lift q)
    (fun x hx he => residue_descent ar x hx (by rw [he,sub_self,norm_zero]; exact zero_lt_one))
    fixed ((act _).mp (eq.symm ▸ h))
  exact ns ((isSquare_iff_exists_sq _).mpr ⟨b,(ι).injective (by rw [map_pow,e]; exact sq.symm)⟩)

end
end ACSP.QuadraticForms
