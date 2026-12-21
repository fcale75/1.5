import ACSP.CompactTrace
import ACSP.TraceProjection

/-!
# A finite idele generating the inverse different away from two

At every place where a rational basis and its trace dual are both
integral, the local trace-dual lattice is the ring of integers.
Only finitely many places can fail this test.
-/
namespace ACSP.Arithmetic.HamiltonSplit.OddPlace
open Hermitian NumberField IsDedekindDomain Module Sp Sp.Parameter
open scoped TensorProduct
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
noncomputable section
variable {F : Type} [Field F] [NumberField F] (v : OddPlace F)
local notation "K" => FieldAt v
local notation "κ" => (𝓞 F) ⧸ v.val.asIdeal

open Filter
open scoped Classical
attribute [local instance] prime_fact padicAlgebra scalar_continuous finite

theorem unscaled {I : Type} [Fintype I] [DecidableEq I] (b : Basis I ℚ F)
    (integral : ∀ i, algebraMap F K (b i) ∈ ringAt v)
    (dual : ∀ i, algebraMap F K (b.traceDual i) ∈ ringAt v) :
    TraceDual (ringAt v) v.localTrace 1 := by
  have cp : IsCompact (ringAt v : Set K) :=
    isCompact_iff_compactSpace.mpr (FiniteIdeles.local_compact v.val)
  intro x
  simp only [Units.val_one, one_mul]
  constructor
  · intro h
    rw [← TraceProjection.reconstruct («K» := ℚ_[v.p]) b (algebraMap F K)
      (v.val.denseRange_algebraMap F) x]
    apply (ringAt v).sum_mem
    intro i _
    exact (ringAt v).mul_mem (dual i) (integral_base (ringAt v) cp
      (⟨_,h _ (integral i)⟩ : ℤ_[v.p]))
  · intro hx y hy
    exact trace_mem (p := v.p) _ cp _ ((ringAt v).mul_mem hx hy)

def Unscaled (v : OddPlace F) : Prop := TraceDual (ringAt v) v.localTrace 1

theorem almost_all (F : Type) [Field F] [NumberField F] :
    ∀ᶠ w : HeightOneSpectrum (𝓞 F) in cofinite, ∀ h : (2 : 𝓞 F) ∉ w.asIdeal,
      Unscaled (F := F) ⟨w,h⟩ := by
  let b := Module.finBasis ℚ F
  have a (x : Fin (finrank ℚ F) → F) :
      ∀ᶠ w : HeightOneSpectrum (𝓞 F) in cofinite,
        ∀ i, algebraMap F (w.adicCompletion F) (x i) ∈ w.adicCompletionIntegers F := by
    apply eventually_all.mpr
    intro i
    exact (FiniteQuaternions.integral_both (x i)).mono fun _ hw => hw.1
  filter_upwards [a b, a b.traceDual] with w hw hw' h
  exact unscaled (F := F) ⟨w,h⟩ b (fun i => hw i) (fun i => hw' i)

def generatorAt (v : OddPlace F) : (FieldAt v)ˣ :=
  if Unscaled v then 1 else v.generator.choose

theorem generatorAt_dual : TraceDual (ringAt v) v.localTrace v.generatorAt := by
  unfold generatorAt
  split
  · exact ‹Unscaled v›
  · exact v.generator.choose_spec

def idele (F : Type) [Field F] [NumberField F] : FiniteIdeles.Product F := by
  refine ⟨fun w => if h : (2 : 𝓞 F) ∉ w.asIdeal then generatorAt ⟨w,h⟩ else 1, ?_⟩
  filter_upwards [almost_all F] with w hw
  split
  · next h =>
    rw [generatorAt, ite_eq_left (hw h)]
    exact (FiniteIdeles.localUnits w).one_mem
  · exact (FiniteIdeles.localUnits w).one_mem

theorem idele_dual : TraceDual (ringAt v) v.localTrace (idele F v.val) := by
  change TraceDual (ringAt v) v.localTrace
    (if h : (2 : 𝓞 F) ∉ v.val.asIdeal then generatorAt ⟨v.val,h⟩ else 1)
  rw [dite_eq_left v.property]
  exact v.generatorAt_dual

end
end ACSP.Arithmetic.HamiltonSplit.OddPlace
