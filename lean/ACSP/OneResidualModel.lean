import ACSP.ModelFromTraces
import ACSP.TraceAtPrimes
import ACSP.TwoTorsionCoordinates

/-!
# One model matching degree-one Frobenius traces

The comparison representation need not come from the same lift. Only it
needs a finite model. Absolute simplicity is imposed on the target alone.
-/
namespace ACSP.FiniteIdeles
open NumberField Hecke OddDivision Matrix TwoLines
noncomputable section
variable {F k W R Ω : Type} [Field F] [NumberField F] [Field k] [CharP k 2]
    [Group W] [CommRing R] [Field Ω] [Algebra R Ω]
    {τ : W →* (Ω ≃ₐ[R] Ω)} {j : W →* Galois F}
    {π : order (PadicAlgCl 2) →+* k}
    {ρ : Galois F →* GL (Fin 2) (PadicAlgCl 2)}

def OneResidualModel (τ : W →* (Ω ≃ₐ[R] Ω)) (j : W →* Galois F)
    (π : order (PadicAlgCl 2) →+* k) (ρ : Galois F →* GL (Fin 2) (PadicAlgCl 2)) : Prop :=
  ∃ σ : Galois F →* GL (Fin 2) k, IsLocallyConstant σ ∧
    TraceAtPrimes π ρ σ ∧ HasModel τ j σ

theorem OneResidualModel.transfer [IsAlgClosed k] (h : OneResidualModel τ j π ρ)
    (ct : ∀ i j, Continuous (fun g => (ρ g).val i j))
    (M : Hecke.IntegralModel ρ) (irr : Absolute (M.modRep π)) :
    HasModel τ j (M.modRep π) := by
  obtain ⟨σ,lc,matchTr,model⟩ := h
  exact model.of_trace irr fun g => (M.reduces π g).1.unique (matchTr.all ct lc g)

theorem OneResidualModel.of_lattice (M : Hecke.IntegralModel ρ)
    (model : HasModel τ j (M.modRep π)) : OneResidualModel τ j π ρ :=
  ⟨M.modRep π,M.modRep_lc π,Filter.Eventually.of_forall (fun _ _ => (M.reduces π _).1),model⟩

theorem OneResidualModel.of_torsion {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [CharZero O] (s : O →+* k)
    (M : Hecke.IntegralModel ρ) {T : W →* GL (Fin 2) O}
    (C : LatticeAtTwo.TorsionPoints τ T)
    (eq : ∀ g, (M.modRep π (j g)).val = (T g).val.map s) : OneResidualModel τ j π ρ :=
  .of_lattice M (C.residual s eq)

end
end ACSP.FiniteIdeles
