import ACSP.CentralGaloisTwist
import ACSP.WildTraces
import ACSP.DensitySign

/-! # Tameness at an odd place depends only on almost all traces -/
namespace ACSP.FiniteIdeles
open NumberField IsDedekindDomain Hecke Matrix Filter QuadraticForms
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {v : HeightOneSpectrum (𝓞 F)} {p : ℕ}
local notation "K" => PadicAlgCl 2
local notation "R" => quadraticReciprocity F
variable {ρ σ : Galois F →* GL (Fin 2) (PadicAlgCl 2)}

theorem same_frobenius_trace
    (ct : ∀ i j, Continuous (fun g => (ρ g).val i j))
    (cs : ∀ i j, Continuous (fun g => (σ g).val i j))
    (agree : ∀ᶠ q in cofinite, (σ ((R).frob q)).val.trace = (ρ ((R).frob q)).val.trace)
    (g : Galois F) : (σ g).val.trace = (ρ g).val.trace := by
  have cont {τ : Galois F →* GL (Fin 2) K}
      (c : ∀ i j, Continuous (fun g => (τ g).val i j)) :
      Continuous (fun x => (τ x).val.trace) := by
    simp only [Matrix.trace_fin_two]
    exact (c 0 0).add (c 1 1)
  have dense := (R).toFrobeniusPlaces.dense agree
  refine closure_minimal ?_ (isClosed_eq (cont cs) (cont ct)) (dense g)
  rintro x ⟨w,hw,h⟩
  exact (TwoLines.trace_eq (σ.map_isConj h)).symm.trans
    (Eq.trans hw (TwoLines.trace_eq (ρ.map_isConj h)))

theorem tame_of_traces (prime : p.Prime) (odd : Odd p) (over : (p : 𝓞 F) ∈ v.asIdeal)
    (ct : ∀ i j, Continuous (fun g => (ρ g).val i j))
    (cs : ∀ i j, Continuous (fun g => (σ g).val i j))
    (agree : ∀ᶠ q in cofinite, (σ ((R).frob q)).val.trace = (ρ ((R).frob q)).val.trace)
    (tame : (R).wild v ≤ ρ.ker) : (R).wild v ≤ σ.ker := by
  have : CompactSpace ((R).wild v) :=
    isCompact_iff_compactSpace.mp ((R).closed v).isCompact
  have : Finite (σ.comp ((R).wild v).subtype).range :=
    ((R).smooth_at_odd prime odd over σ cs).range_finite.to_subtype
  have kill (g : (R).wild v) : GeneralLinearGroup.scalar _
      (GeneralLinearGroup.det ((ρ.comp ((R).wild v).subtype) g) ^ 0) *
      (ρ.comp ((R).wild v).subtype) g = 1 := by
    rw [show (ρ.comp ((R).wild v).subtype) g = 1 from MonoidHom.mem_ker.mp (tame g.property)]
    simp
  intro g hg
  apply MonoidHom.mem_ker.mpr
  apply Units.ext
  have eq := Wild.twist_trivial (RingHom.id K) (σ.comp ((R).wild v).subtype)
    (ρ.comp ((R).wild v).subtype) inferInstance (fun x => same_frobenius_trace ct cs agree x.val)
    0 kill ⟨g,hg⟩
  rw [pow_zero,one_smul] at eq
  exact eq

end
end ACSP.FiniteIdeles
