import ACSP.TateTwoCoordinates
import ACSP.OneResidualModel
import ACSP.TorsionLattice

/-!
# A single global lattice with a local Tate module realization

A finite coefficient field for the global matrices can be chosen before
using the local comparison theorem. We also allow a second lift with
congruent traces at degree-one primes.
-/
namespace ACSP.FiniteIdeles
open NumberField Hecke OddDivision Matrix TwoLines
noncomputable section
variable {F k W R Ω : Type} [Field F] [NumberField F] [Field k] [CharP k 2]
    [Group W] [CommRing R] [Field Ω] [Algebra R Ω]
    {τ : W →* (Ω ≃ₐ[R] Ω)} {j : W →* Galois F}
    {π : order (PadicAlgCl 2) →+* k}
    {ρ : Galois F →* GL (Fin 2) (PadicAlgCl 2)}

open TwoLines.LatticeAtTwo
local notation "K" => PadicAlgCl 2

def OneTateLattice (τ : W →* (Ω ≃ₐ[R] Ω)) (j : W →* Galois F)
    (ρ : Galois F →* GL (Fin 2) K) : Prop :=
  ∃ (M : Hecke.IntegralModel ρ) (E : IntermediateField ℚ_[2] K), FiniteDimensional ℚ_[2] E ∧
    ∃ T : Galois F →* GL (Fin 2) (order E), (∀ g, (T g).val.map (orderMap E) = (M.τ g).val) ∧
      Nonempty (TateRealization τ (T.comp j))

theorem OneTateLattice.of_local [TopologicalSpace W] (cj : Continuous j)
    (ct : ∀ i l, Continuous (fun g => (ρ g).val i l))
    (realize : ∀ (E : IntermediateField ℚ_[2] K) [FiniteDimensional ℚ_[2] E],
      ∀ T : W →* GL (Fin 2) (order E), (∀ i l, Continuous (fun g => (T g).val i l)) →
        (∃ b : GL (Fin 2) K, ∀ g, (order K).subtype.mapMatrix ((T g).val.map (orderMap E)) =
          (b⁻¹ * ρ (j g) * b).val) → Nonempty (TateRealization τ T)) :
    OneTateLattice τ j ρ := by
  let M := Hecke.integralModel ρ ct
  obtain ⟨E,fin,T,cont,eq⟩ := finite_lattice M.τ M.cont
  refine ⟨M,E,fin,T,eq,realize E (T.comp j) (fun i l => (cont i l).comp cj) ⟨M.b,?_⟩⟩
  intro g
  rw [MonoidHom.comp_apply,eq]
  exact M.conj (j g)

omit [NumberField F] in
theorem OneTateLattice.model (π : order K →+* k) (h : OneTateLattice τ j ρ) :
    ∃ M : Hecke.IntegralModel ρ, HasModel τ j (M.modRep π) := by
  obtain ⟨M,E,fin,T,eq,⟨C⟩⟩ := h
  have : IsDiscreteValuationRing (order E) := order_dvr E
  obtain ⟨D⟩ := C.torsion
  refine ⟨M,D.residual (π.comp (orderMap E)) ?_⟩
  intro g
  exact congrArg (fun A => Matrix.map A π) (eq (j g)).symm

theorem OneTateLattice.residual (π : order K →+* k) (h : OneTateLattice τ j ρ) :
    OneResidualModel τ j π ρ := by
  obtain ⟨M,model⟩ := h.model π
  exact OneResidualModel.of_lattice M model

theorem OneTateLattice.congruent {σ : Galois F →* GL (Fin 2) K}
    (h : OneTateLattice τ j σ)
    (N : Hecke.IntegralModel σ) (eq : TraceAtPrimes π ρ (N.modRep π)) :
    OneResidualModel τ j π ρ := by
  obtain ⟨M,model⟩ := h.model π
  refine ⟨M.modRep π,M.modRep_lc π,?_,model⟩
  have same (g : Galois F) : (M.modRep π g).val.trace = (N.modRep π g).val.trace :=
    (M.reduces π g).1.unique (N.reduces π g).1
  filter_upwards [eq] with v hv
  rw [same]
  exact hv

end
end ACSP.FiniteIdeles
