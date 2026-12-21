import ACSP.FrameMultiplication
import ACSP.PrimeRestriction

/-! # Ordinary products with the first factor described by local frames -/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter
open Matrix SplitUnitary Sp Sp.Parameter
open scoped Quaternion Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper

namespace HamiltonSplit

variable {F D I : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Fintype I] [DecidableEq I] {B : QuaternionModel F D} {d : I → Fˣ}

open Inversion Kernel
attribute [local instance] OddProduct.symplectic_topology Kernel.conjugation Kernel.conjugation_continuous
variable [CharZero D]

variable {k N Z : Type} [Field k] [AddCommGroup N] [Module k N] [AddCommGroup Z] [Module k Z]
    {E : Evaluation k N Z} {A : Inversion.Action E (B.hermitian d).group} {S : Choices B d} {i : I}


variable {Y : Type} [AddCommGroup Y] [Module k Y]
    {V : Inversion.Cover k} {v : OddPlace F}



variable {U W : Type} [AddCommGroup U] [Module k U] [AddCommGroup W] [Module k W]
    {E' : Evaluation k U W} {s : U →ₗ[k] U} {Q : V.Square}
    {H : Operators A S i} {B₁ X₀ : Type} [AddCommGroup B₁] [AddCommGroup X₀]
    {T : TateLevels F I k Z X₀} {inc : B₁ →+ X₀} {value : B₁ → Y →ₗ[k] k}
    {r : A.Δ}


open LocalFunctions
variable {B₂ P : Type} [AddCommGroup B₂] [AddCommGroup P]
    {φ : B₁ →+ B₂}

/-- The pullback formula for a symmetric bundle and functoriality
of ordinary products under bundle isomorphisms on the first factor. -/
structure FrameProducts (D : Root k P φ)
    (G : FactorRestriction (A := A) r Q E' s T D.Y)
    (inc : B₁ →+ X₀) (j : OddIndex) where
  reg : ∀ x f, f ∈ D.functions.ring (j.n • x) →
    (fun y => f (j.n • y)) ∈ D.functions.ring x
  symm : D.functions.Same (multiple D.M j.n) (D.M^(j.n^2))
  prod : V.H →ₗ[k] D.functions.sections (multiple D.M j.n) →ₗ[k] (T.level j).space
  ordinary : ∀ z y, (prod z (multiplyPull D.functions D.M j.n reg y)).val = (G.prod z y).val
  fiber : ∀ z u, G.res.classes (prod z u).val = u.val 0 • G.incl.classes z
  action : ∀ (x : B₁), addOrderOf x = j.n^2 → ∀ (c : B₁ → kˣ)
    (h : D.functions.RegularChange (move (multiple D.M j.n) x) (multiple D.M j.n) c),
    ∃ g : (T.level j).T, (T.torsion j).label (.ofMul ((T.level j).E.q g)) = inc x ∧
      ∀ z u, (T.level j).ρ g (prod z u) = prod z (translateBy h u)

variable {D : Root k P φ} {G : FactorRestriction (A := A) r Q E' s T D.Y}
    {j : OddIndex}

def FrameProducts.restriction (L : FrameProducts D G inc j) :
    PrimeRestriction G inc (D.functions.value D.M) j where
  Y' := D.functions.sections (multiple D.M j.n)
  pull := multiplyPull D.functions D.M j.n L.reg
  evaluate := D.functions.value (multiple D.M j.n)
  pullback _ _ := Iff.rfl
  prod := L.prod
  ordinary := L.ordinary
  fiber := L.fiber
  lift x hx := by
    have h : j.n^2 • x = 0 := hx ▸ addOrderOf_nsmul_eq_zero x
    obtain ⟨c,hc⟩ := D.torsion_lift L.symm h
    obtain ⟨g,label,act⟩ := L.action x hx c hc
    exact ⟨g,translateBy hc,label,translate_value hc,act⟩

end HamiltonSplit
end
end ACSP.Arithmetic
