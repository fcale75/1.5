import ACSP.FactorSlices
import ACSP.FactorTensor
import ACSP.SliceDimension
import ACSP.PrimeFactorSections

/-! # Restriction after pullback by an odd prime

Only the inclusion on cohomology of the second factor, restriction to
the origin, pullback of restrictions, and the action on individual
fibers are used. The rank test gives an alternative to surjectivity
of the external product at a higher level. -/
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
open TensorProduct

namespace FactorTensor
variable {D₁ : FirstBundle k B₁} {g : A.Δ}
    (B₀ : FactorTensor D₁ (A := A) r g Q E' s T)

theorem inclusion_nonzero [CharP k 2] : ∃ z, B₀.incl.classes z ≠ 0 := by
  obtain ⟨z,hz,_⟩ := Q.witness
  have v := hz.pullback B₀.incl.middle B₀.incl.classes B₀.incl.base B₀.incl.comm B₀.incl.over
  have rigid (b) : s (E'.ι b) = E'.ι b := by
    rw [← B₀.incl.base,← B₀.incl.comm]
    exact congrArg B₀.incl.middle (V.rigid Q.localSection Q.unit b)
  refine ⟨z,fun h => one_ne_zero (v.unique rigid ⟨0,?_,?_⟩)⟩
  · rw [h,map_zero]
  · rw [map_zero,sub_zero,map_zero]

structure Higher (inc : B₁ →+ X₀) (j : OddIndex) where
  second : Submodule k W
  contains : ∀ z, B₀.incl.classes z ∈ second
  res : (T.level j).space →ₗ[k] (B₁ → W)
  origin : ∀ v, res v 0 = B₀.res.classes v.val
  pull : ∀ v x, res (includeOne T j v) x = B₀.incl.classes (D₁.fibers B₀.e v (j.n • x))
  products :
    (∃ e : D₁.functions.sections (multiple D₁.M j.n) ⊗[k] second →ₗ[k] (T.level j).space,
      Function.Surjective e ∧ ∀ y w x, res (e (y ⊗ₜ[k] w)) x = y.val x • w.val) ∨
    ((∀ (y : D₁.functions.sections (multiple D₁.M j.n)) (w : W), w ∈ second →
      ∃ v, res v = fun x => y.val x • w) ∧
      finrank k (T.level j).space ≤
        finrank k (D₁.functions.sections (multiple D₁.M j.n)) * finrank k second)
  points : Set B₁
  span : ∀ x, j.n^2 • x = 0 → x ∈ AddSubgroup.closure points
  shift : ∀ a ∈ points, ∃ h : (T.level j).T,
    (T.torsion j).label (.ofMul ((T.level j).E.q h)) = inc a ∧
    ∀ x, ∃ b : kˣ, ∀ v, res ((T.level j).ρ h v) x = b.val • res v (x+a)

variable {B₀} {j : OddIndex} [CharP k 2] [FiniteDimensional k (T.level j).space]
    (L : B₀.Higher inc j)

include L in
theorem Higher.slices (twice : r * r = 1) :
    Nonempty (FactorSlices D₁ (B₀.restriction twice) inc j) := by
  obtain ⟨z,hz⟩ := B₀.inclusion_nonzero
  have nz : ∃ w ∈ L.second, w ≠ 0 := ⟨_,L.contains z,hz⟩
  have family : ∃ S : D₁.functions.Slices (multiple D₁.M j.n) (T.level j).space W,
      S.second = L.second ∧ S.res = L.res := by
    rcases L.products with ⟨e,onto,ev⟩ | ⟨pure,dim⟩
    · exact ⟨Slices.ofProducts nz e onto ev,rfl,rfl⟩
    · exact ⟨Slices.ofBound nz pure dim,rfl,rfl⟩
  obtain ⟨C,hs,hr⟩ := family
  refine ⟨⟨C,?_,?_,?_,L.points,L.span,?_⟩⟩
  · rw [hs]
    exact L.contains
  · rw [hr]
    exact L.origin
  · intro u y
    refine ⟨includeOne T j (B₀.e (y ⊗ₜ[k] u)),rfl,fun x => ?_⟩
    rw [hr,L.pull,D₁.fibers_product,map_smul]
    rfl
  · rw [hr]
    exact L.shift

end FactorTensor
end HamiltonSplit
end
end ACSP.Arithmetic
