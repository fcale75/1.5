import ACSP.DihedralDegreeTrace
import ACSP.SplitPair
import ACSP.CompletedQuaternion

/-! # Local trace in the coordinates of a p-adic embedding -/
namespace ACSP.Arithmetic.Dihedral
open NumberField IsDedekindDomain Hermitian Auxiliary
open Picard.Sim.Away.Local
open scoped NumberField.AdeleRing
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
variable {F : Type} [Field F] [NumberField F] {t : ℕ} [Fact t.Prime]
    (σ : F →+* ℚ_[t])
local notation "v" => EmbeddingPrime.place σ

theorem under_padic :
    ((EmbeddingPrime.place σ).under (𝓞 ℚ)) = EmbeddingPrime.place (algebraMap ℚ ℚ_[t]) := by
  obtain ⟨e,ct,_,base⟩ := PrimeTopology.padic (algebraMap ℚ ℚ_[t])
  apply TwoLines.SplitPlaces.under_embedding σ e ct
  intro x
  rw [base]
  simp

theorem liftScalar_surjective : Function.Surjective (liftScalar (v)) := by
  obtain ⟨e,ct⟩ : ∃ e : ((EmbeddingPrime.place σ).under (𝓞 ℚ)).adicCompletion ℚ ≃+* ℚ_[t], Continuous e := by
    rw [under_padic σ]
    obtain ⟨e,ct,_⟩ := PrimeTopology.padic (algebraMap ℚ ℚ_[t])
    exact ⟨e,ct⟩
  obtain ⟨f,cf,_⟩ := PrimeTopology.padic σ
  have cl : Continuous (liftScalar (v)) :=
    (PrimeTopology.extend_under (K := ℚ) (v)).choose_spec.1
  have eq : f ∘ liftScalar (v) = e := by
    apply (((EmbeddingPrime.place σ).under (𝓞 ℚ)).denseRange_algebraMap ℚ).equalizer (cf.comp cl) ct
    funext q
    simp
  intro x
  obtain ⟨y,hy⟩ := e.surjective (f x)
  exact ⟨y,f.injective ((congrFun eq y).trans hy)⟩

theorem trace_at_split (x : 𝔸ᶠ[F]) (supp : ∀ q, q ≠ (v) → x q = 0) :
    liftScalar (v) (extendScalar (Algebra.trace ℚ F) x ((EmbeddingPrime.place σ).under (𝓞 ℚ))) = x (v) :=
  trace_single (v) (liftScalar_surjective σ) x supp

end
end ACSP.Arithmetic.Dihedral
