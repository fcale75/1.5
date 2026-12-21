import ACSP.TraceOtherPlace
import ACSP.CurvePlaneTate

/-! # Weak approximation and local trace coordinates -/
namespace ACSP.Arithmetic.HamiltonSplit
open Hermitian Module Topology NumberField IsDedekindDomain Filter Inversion Sp Sp.Parameter
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
  OddPlace.prime_fact OddPlace.padicAlgebra OddPlace.scalar_continuous OddPlace.finite
open scoped Classical
variable {F J : Type} [Field F] [NumberField F] [Fintype J] [DecidableEq J]
    (v w : OddPlace F)
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" => FieldAt v
local notation "Kᵥ'" => FieldAt w
local notation "σᵥ" => algebraMap F (FieldAt v)
local notation "σᵥ'" => algebraMap F (FieldAt w)
namespace OddPlace


theorem dense_pair (h : v ≠ w) : DenseRange (fun a => (σᵥ a,σᵥ' a)) := by
  let S : Set Pl := {v.val,w.val}
  let a : S := ⟨v.val,Or.inl rfl⟩
  let b : S := ⟨w.val,Or.inr rfl⟩
  have ab : a ≠ b := fun e => h (Subtype.ext (congrArg (fun t : S => t.val) e))
  have : Finite S := (Set.finite_singleton w.val).insert v.val
  let P := fun i : S => i.val.adicCompletion F
  let f := fun z : (∀ i : S, P i) => (z a,z b)
  have onto : Function.Surjective f := by
    rintro ⟨x,y⟩
    refine ⟨Function.update (Pi.single a x) b y,?_⟩
    unfold f
    rw [Function.update_of_ne ab,Pi.single_eq_same,Function.update_self]
  have ct : Continuous f := (continuous_apply a).prodMk (continuous_apply b)
  have all : DenseRange (fun x : F => fun i : S => algebraMap F (P i) x) :=
    dense_completions (v := fun i : S => (FinitePlace.mk i.val).val)
      (fun i => PrimeTopology.nontrivial i.val)
      (fun _ _ ne e => ne (Subtype.ext (PrimeTopology.distinct _ e)))
      (fun i => PrimeTopology.norm i.val) (fun i => i.val.denseRange_algebraMap F)
  exact onto.denseRange.comp all ct

theorem base_algebra {p : ℕ} [Fact p.Prime] (h : p = w.p) :
    ∃ _ : Algebra ℚ_[p] Kᵥ', ContinuousSMul ℚ_[p] Kᵥ' ∧ FiniteDimensional ℚ_[p] Kᵥ' := by
  subst p
  exact ⟨w.padicAlgebra,w.scalar_continuous,w.finite⟩

def traceCoordinates (b : Basis J ℚ F) (x : Kᵥ) : J → ℚ_[v.p] :=
  fun j => v.localTrace (x * σᵥ (b.traceDual j))

theorem local_sum (b : Basis J ℚ F) (x : Kᵥ) :
    ∑ i, σᵥ (b i) * algebraMap ℚ_[v.p] Kᵥ (v.traceCoordinates b x i) = x := by
  have e := TraceProjection.reconstruct (K := ℚ_[v.p]) b.traceDual (σᵥ)
    (v.val.denseRange_algebraMap F) x
  rw [Basis.traceDual_traceDual] at e
  exact e

end OddPlace

end
end ACSP.Arithmetic.HamiltonSplit

