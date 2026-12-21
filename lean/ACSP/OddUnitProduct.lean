import ACSP.DegreeOneSquare
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-! # At an odd place two nonsquare units have square product -/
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

open IsLocalRing
attribute [local instance] Hermitian.PrimeTopology.field

variable (v : HeightOneSpectrum (𝓞 F))
local notation "O" => v.adicCompletionIntegers F

theorem unit_residue_square (two : ‖(2 : K v)‖ = 1) (u : O) (hu : ‖u.val‖ = 1)
    (square : IsSquare (residue (O) u)) : IsSquare u.val := by
  obtain ⟨r,hr⟩ := (isSquare_iff_exists_sq _).mp square
  obtain ⟨x,rfl⟩ := residue_surjective r
  have unit : IsUnit u := adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr
    (Valued.toNormedField.norm_eq_one_iff.mp hu)
  have ux : IsUnit x := (residue_ne_zero_iff_isUnit x).mp (by
    intro h
    exact ((residue_ne_zero_iff_isUnit _).mpr unit) (by rw [hr,h]; simp))
  have ex : ‖x.val‖ = 1 := Valued.toNormedField.norm_eq_one_iff.mpr
    (adicCompletionIntegers.isUnit_iff_valued_eq_one.mp ux)
  have lt : ‖x.val^2 - u.val‖ < ‖2*x.val‖^2 := by
    rw [norm_mul,two,ex,mul_one,one_pow]
    have e := (LocalHamilton.small v (x*x-u)).mp (by rw [map_sub,map_mul,hr,sq,sub_self])
    rw [sq]
    exact Valued.toNormedField.norm_lt_one_iff.mpr e
  obtain ⟨y,hy⟩ := OddDivision.large_trace lt
  exact (isSquare_iff_exists_sq _).mpr ⟨x.val-y,by linear_combination hy⟩

theorem nonsquare_units_mul (two : ‖(2 : K v)‖ = 1)
    {x y : K v} (ux : ‖x‖ = 1) (uy : ‖y‖ = 1) (nx : ¬ IsSquare x) (ny : ¬ IsSquare y) :
    IsSquare (x*y) := by
  let a : O := ⟨x,Valued.toNormedField.norm_le_one_iff.mp ux.le⟩
  let b : O := ⟨y,Valued.toNormedField.norm_le_one_iff.mp uy.le⟩
  have := Finite.of_equiv _ (LocalHamilton.residueEquiv v).toEquiv
  let _ := Fintype.ofFinite (ResidueField (O))
  have na := mt (unit_residue_square v two a ux) nx
  have nb := mt (unit_residue_square v two b uy) ny
  apply unit_residue_square v two (a*b) (by change ‖x*y‖ = _; rw [norm_mul,ux,uy,mul_one])
  rw [map_mul]
  by_contra h
  have z := quadraticChar_neg_one_iff_not_isSquare.mpr h
  rw [map_mul,quadraticChar_neg_one_iff_not_isSquare.mpr na,
    quadraticChar_neg_one_iff_not_isSquare.mpr nb] at z
  norm_num at z

end
end ACSP.QuadraticForms
