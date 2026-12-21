import ACSP.BinaryEverywhere
import ACSP.NormProductDescent

/-! # The ternary local-global theorem by descent from a quadratic extension -/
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

theorem product_everywhere {A B t : F} (na : A ≠ 0) (nt : t ≠ 0) (pt : Positive t)
    (loc : ∀ v : Pl, NormProduct ((ιv v) A) ((ιv v) B) ((ιv v) t)) :
    NormProduct A B t := by
  by_cases sqr : IsSquare (A*B)
  · obtain ⟨r,hr⟩ := (isSquare_iff_exists_sq _).mp sqr
    have local_eq (v : Pl) : ∃ u w : K v, u^2-(ιv v) A*w^2 = (ιv v) t := by
      apply (loc v).combine ((map_ne_zero _).mpr na) (r := (ιv v) r)
      rw [← map_pow,← hr,map_mul]
    obtain ⟨x,y,e⟩ := norm_everywhere na nt pt local_eq
    exact ⟨x,y,1,0,by simp [e]⟩
  have : Fact (∀ r : F, r^2 ≠ A*B+0*r) :=
    ⟨fun r e => sqr ((isSquare_iff_exists_sq _).mpr ⟨r,by simpa using e.symm⟩)⟩
  let L := QuadraticAlgebra F (A*B) 0
  have : NumberField L := NumberField.of_module_finite F L
  let i := algebraMap F L
  have p : Positive (i t) := fun τ => pt (τ.comp i)
  apply NormProduct.descend na
  refine norm_everywhere ((map_ne_zero i).mpr na) ((map_ne_zero i).mpr nt) p ?_
  intro w
  let j := algebraMap L (w.adicCompletion L)
  obtain ⟨f,_,base⟩ := Hermitian.PrimeTopology.extend_under («K» := F) w
  have both := (loc (w.under (𝓞 F))).map f
  rw [base,base,base] at both
  have root : (QuadraticAlgebra.omega : L)^2 = i (A*B) := by
    rw [sq,QuadraticAlgebra.omega_mul_omega_eq_algebraMap,map_zero,zero_mul,add_zero]
  apply both.combine ((map_ne_zero j).mpr ((map_ne_zero i).mpr na))
    (r := j QuadraticAlgebra.omega)
  rw [← map_pow,root,map_mul,map_mul]

theorem ternary_everywhere {a b c t : F} (na : a ≠ 0) (nb : b ≠ 0) (nt : t ≠ 0)
    (pa : Positive a) (pt : Positive t)
    (loc : ∀ v : Pl, Three ((ιv v) a) ((ιv v) b) ((ιv v) c) ((ιv v) t)) :
    Three a b c t := by
  apply NormProduct.three na nt
  refine product_everywhere (div_ne_zero (neg_ne_zero.mpr nb) na) (div_ne_zero nt na)
    (fun σ => by rw [map_div₀]; exact div_pos (pt σ) (pa σ)) ?_
  intro v
  rw [map_div₀,map_neg,map_div₀,map_div₀]
  exact (loc v).product ((map_ne_zero _).mpr na) ((map_ne_zero _).mpr nt)

end
end ACSP.QuadraticForms
