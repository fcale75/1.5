import ACSP.QuadraticRestrictedMatrices
import ACSP.QuadraticAdeleTopology

/-! # The restricted families giving the adelic unitary similitudes away from t -/
namespace ACSP.Picard.Sim.Away.Quadratic
open Matrix NumberField IsDedekindDomain Shear
open scoped Matrix NumberField.AdeleRing TensorProduct
noncomputable section

open Local
variable {F : Type} [Field F] [NumberField F] {a : F}
local notation "E" => QuadraticAlgebra F a 0
local notation "A" => 𝔸ᶠ[F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "P" => HeightOneSpectrum (𝓞 ℚ)
local notation "α" => algebraMap F 𝔸ᶠ[F] a
local notation "D" => QuadraticAlgebra 𝔸ᶠ[F] (algebraMap F 𝔸ᶠ[F] a) 0
variable (v : HeightOneSpectrum (𝓞 F))
local notation "L" => v.adicCompletion F
local notation "i" => algebraMap F (v.adicCompletion F)
local notation "Q" => QuadraticAlgebra (v.adicCompletion F) (algebraMap F (v.adicCompletion F) a) 0
variable [Fact (∀ r : F, r ^ 2 ≠ a + 0*r)]
local instance : NumberField E := NumberField.of_module_finite F E
variable (t : ℕ) (H : Mat (QuadraticAlgebra F a 0))

def Family (m : 𝔸ᶠ[ℚ]ˣ) (g : LocalMatrices a) : Prop :=
  Restricted g ∧
  (∀ u : P, (t : 𝓞 ℚ) ∈ u.asIdeal → m.val u = 1) ∧
  (∀ w : Pl, (t : 𝓞 F) ∈ w.asIdeal → g w = 1) ∧
  ∀ w : Pl, (t : 𝓞 F) ∉ w.asIdeal →
    similitude (algebraMap F (w.adicCompletion F) a)
      ((extend a (algebraMap F (w.adicCompletion F))).mapMatrix H)
      (evalMultiplier w m) (g w)

theorem family_iff (m : 𝔸ᶠ[ℚ]ˣ) (g : LocalMatrices a) :
    Family t H m g ↔ ∃! x : awayGroup t H, x.val.1 = m ∧ ∀ w, evalMatrix w a x.val = g w := by
  constructor
  · rintro ⟨r,u,j,h⟩
    obtain ⟨x,rfl,e⟩ := evalMatrix_assemble m g r
    have mem : x ∈ awayGroup t H := by
      apply (mem_awayGroup t H x).mpr
      exact ⟨u,fun w hw => (e w).trans (j w hw),fun w hw => by rw [e]; exact h w hw⟩
    refine ⟨⟨x,mem⟩,⟨rfl,e⟩,?_⟩
    rintro y ⟨n,f⟩
    exact Subtype.ext (raw_ext n fun w => (f w).trans (e w).symm)
  rintro ⟨x,⟨rfl,e⟩,_⟩
  rw [← funext e]
  exact ⟨evalMatrix_restricted _,(mem_awayGroup _ _ _).mp x.property⟩

def IsDiagonal (δ : GU H →* awayGroup t H) : Prop :=
  ∀ g : GU H,
    (∀ u : P, (t : 𝓞 ℚ) ∉ u.asIdeal →
      (δ g).val.1.val u = algebraMap ℚ (u.adicCompletion ℚ) g.val.1.val) ∧
    ∀ w : Pl, (t : 𝓞 F) ∉ w.asIdeal →
      (evalMatrix w a (δ g).val).val =
        (extend a (algebraMap F (w.adicCompletion F))).mapMatrix g.val.2.val

theorem diagonal_iff (δ : GU H →* awayGroup t H) :
    IsDiagonal t H δ ↔ δ = diagonalAway t H := by
  constructor
  · intro h
    apply MonoidHom.ext
    intro g
    have p := (mem_awayGroup t H _).mp (δ g).property
    have q := (mem_awayGroup t H _).mp (diagonalAway t H g).property
    apply Subtype.ext
    apply raw_ext
    · apply Units.ext
      apply FiniteAdeleRing.ext
      intro u
      by_cases e : (t : 𝓞 ℚ) ∈ u.asIdeal
      · exact (p.1 u e).trans (q.1 u e).symm
      exact ((h g).1 u e).trans (diagonal_multiplier t H g u e).symm
    intro w
    by_cases e : (t : 𝓞 F) ∈ w.asIdeal
    · exact (p.2.1 w e).trans (q.2.1 w e).symm
    exact Units.ext (((h g).2 w e).trans (diagonal_matrix w t H g e).symm)
  rintro rfl
  exact fun g => ⟨diagonal_multiplier t H g,fun w => diagonal_matrix w t H g⟩

end
end ACSP.Picard.Sim.Away.Quadratic
