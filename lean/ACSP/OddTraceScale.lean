import ACSP.OddLocalField

/-!
# Self-dual lattices for the actual local traces at the odd places
-/
namespace ACSP.Arithmetic.HamiltonSplit.OddPlace
open Hermitian NumberField IsDedekindDomain Module Sp Sp.Parameter
open scoped TensorProduct
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
noncomputable section
variable {F : Type} [Field F] [NumberField F] (v : OddPlace F)
local notation "K" => FieldAt v
local notation "κ" => (𝓞 F) ⧸ v.val.asIdeal

attribute [local instance] prime_fact padicAlgebra scalar_continuous finite

def localTrace : K →+ ℚ_[v.p] := (Algebra.trace ℚ_[v.p] K).toAddMonoidHom

theorem continuous_trace : Continuous v.localTrace :=
  (Algebra.trace ℚ_[v.p] K).continuous_of_finiteDimensional

theorem trace_surjective : Function.Surjective v.localTrace :=
  Algebra.trace_surjective ℚ_[v.p] K

theorem generator_with_character (k : Type) [Field k] [CharP k 2] [IsAlgClosed k] :
    ∃ (β : (K)ˣ) (χ : Multiplicative K →* kˣ),
      TraceDual (ringAt v) v.localTrace β ∧ SelfDual (ringAt v) χ ∧
      (∀ x : K, χ (.ofAdd x) = 1 ↔ v.localTrace (β.val*x) ∈ PadicInt.subring v.p) := by
  obtain ⟨ψ,ψ₀,h⟩ := Picard.padic_conductor (t := v.p) (v.nonzero k)
  have ball : ∀ x, x ∈ ringAt v ↔ ‖x‖ ≤ 1 :=
    fun _ => by rw [Valued.toNormedField.norm_le_one_iff]; rfl
  obtain ⟨β,g,c⟩ := trace_generator ball v.localTrace v.continuous_trace v.trace_surjective h
  exact ⟨β,scaled (traceCharacter v.localTrace h) β.val,g,c,fun _ => rational_kernel h _⟩

theorem generator : ∃ β : (K)ˣ, TraceDual (ringAt v) v.localTrace β := by
  obtain ⟨β,_,d,_⟩ := v.generator_with_character (AlgebraicClosure (ZMod 2))
  exact ⟨β,d⟩

theorem paired_lattice (I : Type) [Fintype I] [DecidableEq I] :
    ∃ β : (K)ˣ, (∀ x : Vec I K,
      (∀ y ∈ scaledLattice (ringAt v) β, v.localTrace (form x y) ∈ PadicInt.subring v.p) ↔
        x ∈ scaledLattice (ringAt v) β) ∧
      (∀ g : GroupSp I K, Set.MapsTo (act (change β g)) (scaledLattice (ringAt v) β)
        (scaledLattice (ringAt v) β) ↔ ∀ i j, g.val i j ∈ ringAt v) := by
  obtain ⟨β,h⟩ := v.generator
  exact ⟨β,self_dual h,scaled_stabilizer _ β⟩

end
end ACSP.Arithmetic.HamiltonSplit.OddPlace
