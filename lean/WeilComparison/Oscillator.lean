import Realization
import Comparison

/-! # Realization at an odd place from the two local oscillator group theorems -/
namespace ACSP.Sp.Parameter.ClassicalModel
open Matrix Sp Sp.Parameter Sp.Parameter.ClassicalModel
open OAI.RepresentationTheory.Weil.Local.FunctionsMetaplectic.Construction
noncomputable section
set_option maxHeartbeats 1800000

variable {P E : Type} [NontriviallyNormedField P] [LocallyCompactSpace P]
    [TotallyDisconnectedSpace P] [NormedField E] [CharZero E] [IsUltrametricDist E]

theorem nondiscrete (L : Type) [NontriviallyNormedField L] : ¬ DiscreteTopology L := by
  intro h
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp (isOpen_discrete ({0} : Set L)) 0 rfl
  obtain ⟨x,hx,lt⟩ := NormedField.exists_norm_lt L hr
  exact (norm_pos_iff.mp hx) (sub (by simpa using lt))

theorem from_oscillator (ι : E ≃+* ℂ) {p : ℕ} (pos : 0 < p) (decay : ‖(p:P)‖ < 1)
    (I : Type) [Fintype I] [DecidableEq I]
    [MeasurableSpace P] [BorelSpace P]
    (cover : ∀ (n : ℕ) (ψ : AddChar P ℂ), (∀ t : P, ‖ψ t‖ = 1) →
      Continuous (fun t => ψ t) → (∃ t : P, ψ t ≠ 1) →
      Function.Surjective (metaplecticProjection P n ψ))
    (sign : ∀ (n : ℕ) (ψ : AddChar P ℂ), (∀ t : P, ‖ψ t‖ = 1) →
      Continuous (fun t => ψ t) → (∃ t : P, ψ t ≠ 1) →
      ∀ g : Metaplectic P n ψ, metaplecticProjection P n ψ g = 1 →
      ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ f : schwartzBruhat P n, g.val.val.2 f = ε • f)
    (χ : Multiplicative P →* (Hecke.integers E)ˣ)
    (lc : IsLocallyConstant (fun t : P => χ (.ofAdd t))) (nt : ∃ t, χ (.ofAdd t) ≠ 1) :
    Realized I lc := by
  let φ := algebraMap (Hecke.integers E) E
  let ψ := character ι (reduce φ χ)
  have hu : ∀ t : P, ‖ψ t‖ = 1 := character_norm ι pos decay (reduce_lc φ lc)
  have hc : Continuous (fun t => ψ t) := character_continuous ι (reduce_lc φ lc)
  have hn : ∃ t, ψ t ≠ 1 :=
    character_ne ι (reduce_ne φ decay (Nat.cast_ne_zero.mpr pos.ne') lc nt)
  let n := Fintype.card I
  exact of_complex (Fintype.equivFin I) lc ι (metaplecticProjection P n ψ)
    (complexAction P n ψ) (metaplecticMinus P n ψ) (cover n ψ hu hc hn)
    (minus_ne P n ψ) (kernel_eq P n ψ (sign n ψ hu hc hn)) (complex_neg P n ψ)
    (complex_cov P n ψ)

end
end ACSP.Sp.Parameter.ClassicalModel

#print axioms ACSP.Sp.Parameter.ClassicalModel.from_oscillator
