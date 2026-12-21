import ACSP.BinaryValueApproximation
import ACSP.FiniteQuaternionNorm

/-! # Weak approximation in two variables and the reduced norm theorem -/
namespace ACSP.QuadraticForms
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum SquareClasses FiniteIdeles Filter Hecke
open scoped NumberField.AdeleRing Classical
variable {F : Type} [Field F] [NumberField F] {d : F}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Ad" => 𝔸ᶠ[F]ˣ
local notation "K" v:max => HeightOneSpectrum.adicCompletion F v
local notation "ιv" v:max => algebraMap F (HeightOneSpectrum.adicCompletion F v)
variable {S : Set (HeightOneSpectrum (𝓞 F))} {q : HeightOneSpectrum (𝓞 F)}

attribute [local instance] Hermitian.PrimeTopology.charZero

theorem quaternary_everywhere {b c e t : F}
    (nc : c ≠ 0) (ne : e ≠ 0) (nt : t ≠ 0) (pt : Positive t)
    (loc : ∀ v : Pl, Four ((ιv v) 1) ((ιv v) b) ((ιv v) c) ((ιv v) e) ((ιv v) t)) :
    Four 1 b c e t := by
  let T := fun (v : Pl) z => Three ((ιv v) t) ((ιv v) (-c)) ((ιv v) (-e)) z
  let S := {v : Pl | ¬ ∀ z, T v z}
  have fin : S.Finite := eventually_cofinite.mp
    (usually_three nt (neg_ne_zero.mpr nc) (neg_ne_zero.mpr ne))
  have common (i : S) : ∃ x y : K i.val,
      x^2 + (ιv i.val) b*y^2 ≠ 0 ∧ T i.val (x^2 + (ιv i.val) b*y^2) := by
    obtain ⟨d,nd,⟨x,y,hx⟩,h⟩ := (loc i.val).common
      ((map_ne_zero _).mpr one_ne_zero) ((map_ne_zero _).mpr nt)
    rw [map_one,one_mul] at hx
    refine ⟨x,y,by rwa [hx],?_⟩
    unfold T
    rw [hx,map_neg,map_neg]
    exact h
  choose x y nz hit using common
  obtain ⟨d,nd,pd,two,test⟩ := approximate_values fin b x y nz
  refine two.join_four (ternary_everywhere nt (neg_ne_zero.mpr nc) nd pt pd ?_) nd
  intro v
  by_cases hv : v ∈ S
  · let i : S := ⟨v,hv⟩
    obtain ⟨r,hr⟩ := test i
    exact hr.symm ▸ (hit i).scale r
  exact (not_not.mp (show ¬ ¬ ∀ z, T v z from hv)) _

variable (F) in
theorem reduced_norm : Hermitian.PositiveNorms F := by
  intro a b na nb t nt pt
  have loc (v : HeightOneSpectrum (𝓞 F)) :
      Four ((ιv v) 1) ((ιv v) (-a)) ((ιv v) (-b)) ((ιv v) (a*b)) ((ιv v) t) := by
    rw [map_one,map_neg,map_neg,map_mul]
    exact LocalQuaternion.finite_norm v ((map_ne_zero _).mpr na) ((map_ne_zero _).mpr nb)
      ((map_ne_zero _).mpr nt)
  obtain ⟨x,y,z,w,h⟩ := quaternary_everywhere (b := -a) (neg_ne_zero.mpr nb) (mul_ne_zero na nb) nt pt loc
  exact ⟨x,y,z,w,by linear_combination h⟩

end
end ACSP.QuadraticForms
