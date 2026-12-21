import ACSP.GeneratorProducts
import ACSP.MultipleSections
import ACSP.SliceProducts

/-! # Recovering first-factor products from the Künneth description -/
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

structure FactorSlices (D : FirstBundle k B₁)
    (G : FactorRestriction (A := A) r Q E' s T D.Y)
    (inc : B₁ →+ X₀) (j : OddIndex) where
  family : D.functions.Slices (multiple D.M j.n) (T.level j).space W
  included : ∀ z, G.incl.classes z ∈ family.second
  origin : ∀ v, family.res v 0 = G.res.classes v.val
  ordinary : ∀ z y, ∃ v : (T.level j).space, v.val = (G.prod z y).val ∧
    ∀ x, family.res v x = y.val (j.n • x) • G.incl.classes z
  points : Set B₁
  span : ∀ x, j.n^2 • x = 0 → x ∈ AddSubgroup.closure points
  shift : ∀ a ∈ points, ∃ g : (T.level j).T,
    (T.torsion j).label (.ofMul ((T.level j).E.q g)) = inc a ∧
    ∀ x, ∃ b : kˣ, ∀ v, family.res ((T.level j).ρ g v) x = b.val • family.res v (x+a)

namespace FactorSlices
variable {D : FirstBundle k B₁} {G : FactorRestriction (A := A) r Q E' s T D.Y}
    {j : OddIndex} (S : FactorSlices D G inc j)

def generators : GeneratorProducts D G inc j where
  prod := S.family.products G.incl.classes S.included
  ordinary z y := by
    obtain ⟨v,hv,e⟩ := S.ordinary z y
    rw [← hv]
    apply congrArg Subtype.val
    apply S.family.inj
    funext x
    rw [S.family.eval_products,e]
    rfl
  fiber z u := by rw [← S.origin,S.family.eval_products]
  points := S.points
  span := S.span
  action a ha := by
    obtain ⟨g,hg,act⟩ := S.shift a ha
    exact S.family.acts G.incl.classes S.included (D.free_multiple j.n) hg act

def bundle [IsAlgClosed k] [FiniteDimensional k (T.level j).space]
    (stab : ∀ x, D.functions.Same (move D.M x) D.M → x = 0) :
    BundleProducts D G inc j where
  prod := S.generators.prod
  ordinary := S.generators.ordinary
  fiber := S.generators.fiber
  action x c h := by
    have := S.family.finite
    obtain ⟨u,hu⟩ := D.free_multiple j.n 0
    have hx := stab _ ((D.stabilizer_multiple j.n x).mp ⟨c,h⟩)
    exact (S.generators.acts x hx).all_lifts u ⟨0,hu⟩ h

end FactorSlices
end HamiltonSplit
end
end ACSP.Arithmetic
