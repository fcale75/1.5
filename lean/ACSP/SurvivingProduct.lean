import ACSP.FiberTranslation
import ACSP.InitialInversion
import ACSP.CurveQuotientRing

/-! # Finiteness from one nonvanishing restriction

A class on the complement with a nonzero obstruction to an invariant
lift survives pullback, by the same obstruction. Take its product with
a section of the first bundle. Evaluating this product over a preimage
of every point detects the section. No dimension formula for the space
of products, or generation by products, enters this argument. -/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter
open Matrix SplitUnitary Sp Sp.Parameter
open scoped Quaternion Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper

namespace HamiltonSplit

variable {F D I : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Fintype I] {B : QuaternionModel F D} {d : I → Fˣ}

open Inversion Kernel
attribute [local instance] OddProduct.symplectic_topology Kernel.conjugation Kernel.conjugation_continuous


variable {k N Z : Type} [Field k] [AddCommGroup N] [Module k N] [AddCommGroup Z] [Module k Z]
    {E : Evaluation k N Z} {A : Inversion.Action E (B.hermitian d).group} {S : Choices B d} {i : I}


variable {Y : Type} [AddCommGroup Y] [Module k Y]
    {V : Inversion.Cover k} {v : OddPlace F}



variable {U W : Type} [AddCommGroup U] [Module k U] [AddCommGroup W] [Module k W]
    {E' : Evaluation k U W} {s : U →ₗ[k] U} {Q : V.Square}
    {B₁ X₀ : Type} [AddCommGroup B₁] [AddCommGroup X₀]
    {T : TateLevels F I k Z X₀} {inc : B₁ →+ X₀} {value : B₁ → Y →ₗ[k] k}
    {r : A.Δ}


open LocalFunctions
variable {B₂ P : Type} [AddCommGroup B₂] [AddCommGroup P]
    {φ : B₁ →+ B₂}




namespace FactorRestriction
variable {D₁ : FirstBundle k B₁}
    (G : FactorRestriction (A := A) r Q E' s T D₁.Y)

theorem surviving_class [CharP k 2] : ∃ z, G.incl.classes z ≠ 0 := by
  obtain ⟨z,hz,_⟩ := Q.witness
  have v := hz.pullback G.incl.middle G.incl.classes G.incl.base G.incl.comm G.incl.over
  have rigid (b) : s (E'.ι b) = E'.ι b := by
    rw [← G.incl.base,← G.incl.comm]
    exact congrArg G.incl.middle (V.rigid Q.localSection Q.unit b)
  refine ⟨z,fun h => one_ne_zero (v.unique rigid ⟨0,?_,?_⟩)⟩
  · rw [h,map_zero]
  · rw [map_zero,sub_zero,map_zero]


theorem section_injection [CharP k 2] {j : OddIndex}
    (layer : FiberTranslation G inc (D₁.functions.value D₁.M) j)
    (onto : ∀ x : B₁, ∃ u, j.n • u = x) :
    ∃ z, Function.Injective (G.prod z) := by
  obtain ⟨z,hz⟩ := G.surviving_class
  refine ⟨z,fun y t h => Subtype.ext (funext (fun x => ?_))⟩
  obtain ⟨u,rfl⟩ := onto x
  apply smul_left_injective k hz
  exact (layer.pull z y u).symm.trans ((congrArg
    (fun v => layer.res (includeOne T j v) u) h).trans (layer.pull z t u))

theorem finite_sections [CharP k 2] [FiniteDimensional k (T.level 1).space] {j : OddIndex}
    (layer : FiberTranslation G inc (D₁.functions.value D₁.M) j)
    (onto : ∀ x : B₁, ∃ u, j.n • u = x) : FiniteDimensional k D₁.Y := by
  obtain ⟨z,hz⟩ := G.section_injection layer onto
  exact FiniteDimensional.of_injective _ hz

end FactorRestriction

theorem TateQuotient.divisible_range {J : Type} [Fintype J] [CharP k 2]
    [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]
    {P : TatePower F I k J} (q : TateQuotient P X₀)
    (f : AddMonoid.End X₀) (j : OddIndex) (x : f.range) :
    ∃ u : f.range, j.n • u = x := by
  obtain ⟨y,hy⟩ := x.property
  obtain ⟨t,ht⟩ := q.onto_odd j.n j.odd y
  change j.n • q.φ t = y at ht
  refine ⟨⟨_,q.φ t,rfl⟩,Subtype.ext ?_⟩
  change j.n • f (q.φ t) = x.val
  rw [← map_nsmul,ht]
  exact hy

end HamiltonSplit
end
end ACSP.Arithmetic
