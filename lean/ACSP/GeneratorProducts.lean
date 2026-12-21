import ACSP.BundleProducts
import ACSP.PullbackStabilizer
import ACSP.ProductLifts

/-! # Testing compatibility with products on generators of the torsion -/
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

structure GeneratorProducts (D : FirstBundle k B₁)
    (G : FactorRestriction (A := A) r Q E' s T D.Y)
    (inc : B₁ →+ X₀) (j : OddIndex) where
  prod : V.H →ₗ[k] D.functions.sections (multiple D.M j.n) →ₗ[k] (T.level j).space
  ordinary : ∀ z y, (prod z (multiplyPull D.functions D.M j.n (D.regular_nsmul j.n) y)).val = (G.prod z y).val
  fiber : ∀ z u, G.res.classes (prod z u).val = u.val 0 • G.incl.classes z
  points : Set B₁
  span : ∀ x, j.n^2 • x = 0 → x ∈ AddSubgroup.closure points
  action : ∀ x ∈ points, ActsOnProduct (T.torsion j) inc prod x

namespace GeneratorProducts
variable {D : FirstBundle k B₁} {G : FactorRestriction (A := A) r Q E' s T D.Y}
    {j : OddIndex} (L : GeneratorProducts D G inc j)

theorem acts (x : B₁) (hx : j.n^2 • x = 0) :
    ActsOnProduct (T.torsion j) inc L.prod x := by
  have h : AddSubgroup.closure L.points ≤ productSubgroup (T.torsion j) inc L.prod :=
    (AddSubgroup.closure_le _).mpr (fun y hy => L.action y hy)
  exact h (L.span x hx)

def bundle [IsAlgClosed k] [FiniteDimensional k (D.functions.sections D.N)]
    (stab : ∀ x, D.functions.Same (move D.M x) D.M → x = 0) :
    BundleProducts D G inc j where
  prod := L.prod
  ordinary := L.ordinary
  fiber := L.fiber
  action x c h := by
    have hx := stab _ ((D.stabilizer_multiple j.n x).mp ⟨c,h⟩)
    exact (L.acts x hx).all_lifts D.s D.nz h

end GeneratorProducts
end HamiltonSplit
end
end ACSP.Arithmetic
