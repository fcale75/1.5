import ACSP.SymmetryCoset
import ACSP.SphericalExistence

/-! # A primitive diagonal ratio of determinant a uniformizer -/
namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain Matrix ClassSet FiniteIdeles Hecke DoubleCoset
open Hermitian Hermitian.QuaternionModel
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
    {Γ : Subgroup L.H} {U V : OpenSubgroup L.H}
    {p : HeightOneSpectrum (𝓞 F)}
    {D : Type} [NormedDivisionRing D] {r : L.Place Dˣ}
    {A : Type} [DivisionRing A] [StarRing A] [Algebra F A] {B : QuaternionModel F A}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
open QuadraticForms Weil HeightOneSpectrum
local notation "K₂" => PadicAlgCl 2
local notation "R" => quadraticReciprocity F
variable (P : Points B N)
local notation "G" => P.diagonal.range


open OddDivision Picard
attribute [local instance] PrimeTopology.field PrimeTopology.charZero


open ClassSet.Neighbor
variable {X : Type} [AddCommGroup X] [Module K₂ X]
    {σ : L.H →* X ≃ₗ[K₂] X} {ρ : Galois F →* GL (Fin 2) K₂}
    {v : HeightOneSpectrum (𝓞 F)}

open WithZero
local notation "K" => v.adicCompletion F
local notation "O" => v.adicCompletionIntegers F

theorem unit_valuation (u : (K)ˣ) :
    u.val ∈ O ∧ u.inv ∈ O ↔ Valued.v u.val = 1 := by
  change Valued.v u.val ≤ 1 ∧ Valued.v (u⁻¹).val ≤ 1 ↔ _
  rw [Units.val_inv_eq_inv_val,map_inv₀]
  have nz := Valued.v.ne_zero_iff.mpr u.ne_zero
  constructor
  · rintro ⟨le,ge⟩
    exact le.antisymm (by simpa [nz] using mul_le_mul_right ge (Valued.v u.val))
  rintro eq
  simp [eq]

theorem primitive_valuations {π a b : (K)ˣ}
    (hv : Valued.v π.val = exp (-1 : ℤ)) (det : b*(b*a) = π)
    (prim : ∃ m : ℤ, (π / a^m).val ∈ O ∧ (π / a^m).inv ∈ O) :
    (b.val ∈ O ∧ b.inv ∈ O) ∨ ((b*a).val ∈ O ∧ (b*a).inv ∈ O) := by
  let i := log (Valued.v a.val)
  let j := log (Valued.v b.val)
  have ha : Valued.v a.val = exp i := (exp_log (Valued.v.ne_zero_iff.mpr a.ne_zero)).symm
  have hb : Valued.v b.val = exp j := (exp_log (Valued.v.ne_zero_iff.mpr b.ne_zero)).symm
  obtain ⟨m,h⟩ := prim
  have u := (unit_valuation _).mp h
  rw [div_eq_mul_inv,Units.val_mul,Units.val_inv_eq_inv_val,Units.val_zpow_eq_zpow_val,
    map_mul,map_inv₀,map_zpow₀,ha,hv,← exp_zsmul,zsmul_eq_mul,Int.cast_id,
    ← exp_neg,← exp_add,← exp_zero (M := ℤ),exp_inj] at u
  have unit : IsUnit i := by
    apply isUnit_of_dvd_one
    exact ⟨-m,by linear_combination -u⟩
  have d := hv
  rw [← det,Units.val_mul,Units.val_mul,map_mul,map_mul,ha,hb,← exp_add,← exp_add,exp_inj] at d
  rw [unit_valuation,unit_valuation,Units.val_mul,map_mul,ha,hb,← exp_add,← exp_zero (M := ℤ),
    exp_inj,exp_inj]
  rcases Int.isUnit_iff.mp unit with hi|hi <;> omega

end
end ACSP.LocalGroups
