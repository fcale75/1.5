import ACSP.TateKernelScheme
import ACSP.TateTraceCongruence

/-! # A single integral lift with a finite kernel scheme above two

We only compare traces modulo the maximal ideal, at almost all degree-one
primes. In particular the Tate module need not realize a prescribed
characteristic-zero lift. -/
namespace ACSP.FiniteIdeles
open NumberField Hecke OddDivision Matrix TwoLines Filter QuadraticForms Arithmetic.FiniteIsometries
open TwoLines.LatticeAtTwo
noncomputable section
variable {F k W R Ω : Type} [Field F] [NumberField F] [Field k] [CharP k 2]
    [Group W] [CommRing R] [Field Ω] [Algebra R Ω]
    {τ : W →* (Ω ≃ₐ[R] Ω)} {j : W →* Galois F}
    {ρ : Galois F →* GL (Fin 2) (PadicAlgCl 2)}
local notation "K" => PadicAlgCl 2
local notation "Rec" => quadraticReciprocity F

def TateSchemeLift (τ : W →* (Ω ≃ₐ[R] Ω)) (j : W →* Galois F)
    (ρ : Galois F →* GL (Fin 2) K) : Prop :=
  ∃ E : IntermediateField ℚ_[2] K, FiniteDimensional ℚ_[2] E ∧
    ∃ T : Galois F →* GL (Fin 2) (order E), (∀ i l, Continuous (fun g => (T g).val i l)) ∧
      Nonempty (SchemeLattice τ (T.comp j)) ∧
      ∀ᶠ v in cofinite, AtOdd.degreeOne v →
        ‖(ρ ((Rec).frob v)).val.trace - (orderMap E (T ((Rec).frob v)).val.trace).val‖ < 1

theorem TateSchemeLift.residual (π : order K →+* k) (h : TateSchemeLift τ j ρ) :
    OneResidualModel τ j π ρ := by
  obtain ⟨E,fin,T,ct,⟨D⟩,near⟩ := h
  let σ := (GeneralLinearGroup.map (orderMap E)).comp T
  let ξ := (GeneralLinearGroup.map (order K).subtype).comp σ
  let M : Hecke.IntegralModel ξ := {
    τ := σ
    cont := fun i l => ((continuous_subtype_val.comp continuous_subtype_val).comp
      (ct i l)).subtype_mk (fun g => ((T g).val i l).property)
    b := 1
    conj := fun g => by rw [inv_one,one_mul,mul_one]; rfl }
  have model : OneTateLattice τ j ξ := ⟨M,E,fin,T,fun _ => rfl,D.realize⟩
  apply model.near π
  filter_upwards [near] with v hv
  have tr := M.trace ((Rec).frob v)
  rw [← tr]
  change AtOdd.degreeOne v →
    ‖_ - (((T ((Rec).frob v)).val.map (orderMap E)).trace).val‖ < 1
  rw [← AddMonoidHom.map_trace]
  exact hv

theorem TateSchemeLift.of_local [TopologicalSpace W] (cj : Continuous j)
    (ct : ∀ i l, Continuous (fun g => (ρ g).val i l))
    (realize : ∀ (E : IntermediateField ℚ_[2] K) [FiniteDimensional ℚ_[2] E],
      ∀ T : W →* GL (Fin 2) (order E), (∀ i l, Continuous (fun g => (T g).val i l)) →
        (∃ b : GL (Fin 2) K, ∀ g, (order K).subtype.mapMatrix ((T g).val.map (orderMap E)) =
          (b⁻¹ * ρ (j g) * b).val) → Nonempty (SchemeLattice τ T)) :
    TateSchemeLift τ j ρ := by
  let M := Hecke.integralModel ρ ct
  obtain ⟨E,fin,T,cont,eq⟩ := finite_lattice M.τ M.cont
  refine ⟨E,fin,T,cont,realize E (T.comp j) (fun i l => (cont i l).comp cj) ⟨M.b,?_⟩,?_⟩
  · intro g
    rw [MonoidHom.comp_apply,eq]
    exact M.conj (j g)
  filter_upwards with v _
  rw [AddMonoidHom.map_trace,eq,M.trace,sub_self,norm_zero]
  exact zero_lt_one

end
end ACSP.FiniteIdeles
