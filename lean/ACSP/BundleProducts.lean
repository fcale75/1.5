import ACSP.FrameProducts
import ACSP.FirstBundle

/-! # The stabilizer of the first bundle from two prime levels -/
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

/-- On ordinary cohomology use functoriality for every isomorphism
from a translated bundle. No existence of such an isomorphism is assumed. -/
structure BundleProducts (D : FirstBundle k B₁)
    (G : FactorRestriction (A := A) r Q E' s T D.Y)
    (inc : B₁ →+ X₀) (j : OddIndex) where
  prod : V.H →ₗ[k] D.functions.sections (multiple D.M j.n) →ₗ[k] (T.level j).space
  ordinary : ∀ z y, (prod z (multiplyPull D.functions D.M j.n (D.regular_nsmul j.n) y)).val = (G.prod z y).val
  fiber : ∀ z u, G.res.classes (prod z u).val = u.val 0 • G.incl.classes z
  action : ∀ (x : B₁) (c : B₁ → kˣ)
    (h : D.functions.RegularChange (move (multiple D.M j.n) x) (multiple D.M j.n) c),
    ∃ g : (T.level j).T, (T.torsion j).label (.ofMul ((T.level j).E.q g)) = inc x ∧
      ∀ z u, (T.level j).ρ g (prod z u) = prod z (translateBy h u)


namespace BundleProducts
variable {D : FirstBundle k B₁} {G : FactorRestriction (A := A) r Q E' s T D.Y}
    {j : OddIndex} (L : BundleProducts D G inc j)

include L in
theorem killed (x : B₁) (h : D.functions.Same (move D.M x) D.M) :
    j.n^2 • inc x = 0 := by
  obtain ⟨c,hc⟩ := D.move_multiple x h j.n
  obtain ⟨g,hg,_⟩ := L.action x c hc
  rw [← hg]
  exact (T.torsion j).killed _

theorem trivial (layers : ∀ j : OddIndex, j.n.Prime → Nonempty (BundleProducts D G inc j))
    (hi : Function.Injective inc) (x : B₁) (h : D.functions.Same (move D.M x) D.M) :
    x = 0 := by
  obtain ⟨a⟩ := layers ⟨3,⟨1,rfl⟩⟩ (by change Nat.Prime 3; decide)
  obtain ⟨b⟩ := layers ⟨5,⟨2,rfl⟩⟩ (by change Nat.Prime 5; decide)
  have h₃ : (9 : ℕ) • inc x = 0 := a.killed x h
  have h₅ : (25 : ℕ) • inc x = 0 := b.killed x h
  apply hi
  have e : (14*9 : ℕ) • inc x = (5*25 : ℕ) • inc x := by
    rw [mul_smul,mul_smul,h₃,h₅,smul_zero,smul_zero]
  rw [show 14*9 = (5*25+1 : ℕ) by decide,add_smul,one_smul] at e
  rw [map_zero]
  exact add_left_cancel (e.trans (add_zero _).symm)

def frames (h : ∀ x, D.functions.Same (move D.M x) D.M → x = 0)
    (faithful : ∀ x, φ x = 0 → x = 0)
    (embed : B₂ →+ P) (inj : Function.Injective embed)
    (δ : B₁ →+ P) (four : ∀ x, embed (φ x) = (4 : ℕ) • δ x) :
    FrameProducts (D.toRoot h faithful embed inj δ four) G inc j where
  reg := D.regular_nsmul j.n
  symm := D.power j.n
  prod := L.prod
  ordinary := L.ordinary
  fiber := L.fiber
  action x _ := L.action x

end BundleProducts
end HamiltonSplit
end
end ACSP.Arithmetic
