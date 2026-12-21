import ACSP.RemoveSplitPrime

/-! # The norm criterion for classes of even valuation outside S -/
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

theorem binary_selmer {I : Type} [Finite I] (fin : S.Finite) (pr : PrincipalAway S)
    (up : PrincipalAway (primesAbove (E) S)) (unr : UnramifiedAway (E) S)
    (places : 2 * (Nat.card (InfinitePlace F) + S.ncard) ≤ Nat.card I + 1 +
      (Nat.card (InfinitePlace (E)) + (primesAbove (E) S).ncard))
    (L : I → Type) [∀ i, Field (L i)] (f : ∀ i, F →+* L i)
    (miss : ∀ i, ∃ t : (L i)ˣ, t ∉ binaryGroup (f i d))
    (approx : ∀ t : ∀ i, (L i)ˣ, ∃ a : sUnits S,
      ∀ i, Units.map (f i).toMonoidHom a.val * (t i)⁻¹ ∈ binaryGroup (f i d))
    (x : sUnits S) (pass : ∀ i, ∃ r s : L i, r^2 - f i d*s^2 = f i x.val.val) :
    ∃ r s : F, r^2-d*s^2 = x.val.val := by
  have top := finite_above (L := E) fin
  have := finite_selmer fin
  have := finite_selmer top
  have size : Nat.card (selmer S) ^ 2 ≤ 2 ^ Nat.card I *
      (2 * Nat.card (selmer (primesAbove (E) S))) := by
    unfold selmer
    rw [selmer_order pr fin,selmer_order up top,← pow_mul,mul_comm _ 2,← mul_assoc,
      ← pow_succ,← pow_add]
    exact Nat.pow_le_pow_right (by decide) places
  refine binary_of_count (selmer S) (selmer (primesAbove (E) S))
    (selmer_extension unr) (selmer_norm unr) size L f miss ?_ x.val (sUnit_mem x) pass
  intro t
  obtain ⟨a,ha⟩ := approx t
  exact ⟨a.val,sUnit_mem a,ha⟩

end
end ACSP.QuadraticForms

