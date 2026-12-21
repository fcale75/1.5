import ACSP.NormTwistLimits
import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
import Mathlib.NumberTheory.RamificationInertia.Galois

/-! # Lifting the Frobenius of a finite residue field -/
namespace ACSP.PrimeSeries
open NumberField IsDedekindDomain Filter Topology Ideal Asymptotics
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [NumberField K]
local notation "Pl" => HeightOneSpectrum (𝓞 K)
local notation "Idl" => Ideal (𝓞 K)

variable {L : Type} [Field L] [NumberField L] [Algebra K L]
local notation "Pr" => HeightOneSpectrum (𝓞 L)
open scoped Pointwise
attribute [local instance] Ideal.Quotient.field

theorem lift_residue [IsGalois K L] (v : Pl) (w : Pr) [w.asIdeal.LiesOver v.asIdeal] :
    ∃ σ : Gal(L/K), ∀ x : 𝓞 L, Ideal.Quotient.mk w.asIdeal (σ • x) =
      Ideal.Quotient.mk w.asIdeal x ^ v.asIdeal.absNorm := by
  let P := v.asIdeal
  let Q := w.asIdeal
  have : P.IsMaximal := v.isMaximal
  have : Q.IsMaximal := w.isMaximal
  let := Fintype.ofFinite (𝓞 K ⧸ P)
  have : Algebra.IsAlgebraic (𝓞 K ⧸ P) (𝓞 L ⧸ Q) := Algebra.IsAlgebraic.of_finite _ _
  obtain ⟨σ,hσ⟩ := Ideal.Quotient.stabilizerHom_surjective Gal(L/K) P Q
    (FiniteField.frobeniusAlgEquivOfAlgebraic (𝓞 K ⧸ P) (𝓞 L ⧸ Q))
  refine ⟨σ.val, fun x => ?_⟩
  have e := DFunLike.congr_fun hσ (Ideal.Quotient.mk Q x)
  change Ideal.Quotient.mk Q (σ.val • x) =
    Ideal.Quotient.mk Q x ^ Fintype.card (𝓞 K ⧸ P) at e
  rw [← Nat.card_eq_fintype_card] at e
  exact e

theorem degree_one_of_fixed (v : Pl) (w : Pr) [w.asIdeal.LiesOver v.asIdeal]
    (h : ∀ x : 𝓞 L, Ideal.Quotient.mk w.asIdeal x ^ v.asIdeal.absNorm =
      Ideal.Quotient.mk w.asIdeal x) : w.asIdeal.inertiaDeg (𝓞 K) = 1 := by
  let P := v.asIdeal
  let Q := w.asIdeal
  have : P.IsMaximal := v.isMaximal
  have : Q.IsMaximal := w.isMaximal
  let := Fintype.ofFinite (𝓞 K ⧸ P)
  have : Algebra.IsAlgebraic (𝓞 K ⧸ P) (𝓞 L ⧸ Q) := Algebra.IsAlgebraic.of_finite _ _
  have id : FiniteField.frobeniusAlgEquivOfAlgebraic (𝓞 K ⧸ P) (𝓞 L ⧸ Q) = 1 := by
    apply AlgEquiv.ext
    intro y
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
    change Ideal.Quotient.mk Q x ^ Fintype.card (𝓞 K ⧸ P) = Ideal.Quotient.mk Q x
    rw [← Nat.card_eq_fintype_card]
    exact h x
  rw [Ideal.inertiaDeg_eq_of_isMaximal P,← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic,
    id,orderOf_one]


variable {p : ℕ} [Fact p.Prime] [IsCyclotomicExtension {p} K L]
open IsCyclotomicExtension

set_option backward.isDefEq.respectTransparency false in
theorem residue_power (irr : Irreducible (Polynomial.cyclotomic p K))
    (v : Pl) (w : Pr) (cp : w.asIdeal.absNorm.Coprime p) (σ : Gal(L/K))
    (hσ : ∀ x : 𝓞 L, Ideal.Quotient.mk w.asIdeal (σ • x) =
      Ideal.Quotient.mk w.asIdeal x ^ v.asIdeal.absNorm) :
    (autEquivPow L irr σ).val = (v.asIdeal.absNorm : ZMod p) := by
  have : w.asIdeal.IsMaximal := w.isMaximal
  have hζ := zeta_spec p K L
  have root := hζ.toInteger_isPrimitiveRoot.idealQuotient_mk
    (I := w.asIdeal) (by simpa using w.isMaximal.ne_top) cp
  have e : σ • hζ.toInteger = hζ.toInteger ^ (autEquivPow L irr σ).val.val := by
    apply FaithfulSMul.algebraMap_injective (𝓞 L) L
    rw [map_pow]
    exact (hζ.autToPow_spec K σ).symm
  have eq := hσ hζ.toInteger
  rw [e,map_pow,(root.isOfFinOrder (NeZero.ne _)).pow_inj_mod,
    ← root.eq_orderOf,← ZMod.natCast_eq_natCast_iff',ZMod.natCast_zmod_val] at eq
  exact eq
end
end ACSP.PrimeSeries
