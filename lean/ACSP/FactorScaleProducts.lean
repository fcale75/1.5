import ACSP.FirstFactorInversion

/-! # Rescaling all initial products by the same scalar -/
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
variable {D₁ : FirstBundle k B₁} (G : FactorRestriction (A := A) r Q E' s T D₁.Y)
    (g : A.Δ)


def scaleProducts (a : k) : FactorRestriction (A := A) r Q E' s T D₁.Y where
  res := G.res
  incl := G.incl
  prod := a • G.prod
  reflect m y := by
    simp only [LinearMap.smul_apply,Submodule.coe_smul_of_tower,map_smul,G.reflect]

theorem FirstInversion.scaleProducts (h : G.FirstInversion g) (a : k) :
    (G.scaleProducts a).FirstInversion g := by
  obtain ⟨fixed,c,hc,act⟩ := h
  refine ⟨fixed,c,hc,fun z y => ?_⟩
  simp only [FactorRestriction.scaleProducts,LinearMap.smul_apply,
    Submodule.coe_smul_of_tower,map_smul,act]

end FactorRestriction
end HamiltonSplit
end
end ACSP.Arithmetic
