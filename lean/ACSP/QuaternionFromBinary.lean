import ACSP.TernaryFromBinary
import ACSP.ReversalNorms

/-! # The reduced norm theorem from binary reciprocity and the local norm theorem -/
namespace ACSP.QuadraticForms
open Filter NumberField IsDedekindDomain FiniteIdeles
open scoped NumberField.AdeleRing Classical
noncomputable section
attribute [local instance] Hermitian.PrimeTopology.charZero
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "K" v:max => HeightOneSpectrum.adicCompletion F v
local notation "ι" v:max => algebraMap F (HeightOneSpectrum.adicCompletion F v)

open Hermitian

def LocalNorms (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 F), ∀ a b t : v.adicCompletion F, a ≠ 0 → b ≠ 0 → t ≠ 0 →
    Four 1 (-a) (-b) (a*b) t

theorem positive_norms {P : FrobeniusPlaces F} (cft : ClassFieldTheory P)
    (binary : BinaryPrinciple F) (loc : LocalNorms F) : PositiveNorms F := by
  intro a b na nb t nt pt
  have local_solution (v : Pl) : Four ((ι v) 1) ((ι v) (-a)) ((ι v) (-b)) ((ι v) (a*b)) ((ι v) t) := by
    rw [map_one,map_neg,map_neg,map_mul]
    exact loc v _ _ _ ((map_ne_zero _).mpr na) ((map_ne_zero _).mpr nb) ((map_ne_zero _).mpr nt)
  obtain ⟨x,y,z,w,h⟩ := quaternary (prime_approximation cft) binary one_ne_zero
    (neg_ne_zero.mpr na) (neg_ne_zero.mpr nb) (mul_ne_zero na nb) nt
    (fun σ => by simp) pt local_solution
  exact ⟨x,y,z,w,by linear_combination h⟩

end
end ACSP.QuadraticForms

