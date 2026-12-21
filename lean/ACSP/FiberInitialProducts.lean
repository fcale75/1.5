import ACSP.FiberTranslation

/-! # Restriction to fibers using only the external products at level one -/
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


variable {k N Z : Type} [Field k] [AddCommGroup N] [Module k N] [AddCommGroup Z] [Module k Z]
    {E : Evaluation k N Z} {A : Inversion.Action E (B.hermitian d).group} {S : Choices B d} {i : I}


variable {Y : Type} [AddCommGroup Y] [Module k Y]
    {V : Inversion.Cover k} {v : OddPlace F}



variable {U W : Type} [AddCommGroup U] [Module k U] [AddCommGroup W] [Module k W]
    {E' : Evaluation k U W} {s : U →ₗ[k] U} {Q : V.Square}
    {B₁ X₀ : Type} [AddCommGroup B₁] [AddCommGroup X₀]
    {T : TateLevels F I k Z X₀} {inc : B₁ →+ X₀} {value : B₁ → Y →ₗ[k] k}
    {r : A.Δ}



variable {W₀ : Type} [AddCommGroup W₀] [Module k W₀]

structure FiberSystem (T : TateLevels F I k Z X₀) (inc : B₁ →+ X₀)
    (W₀ : Type) [AddCommGroup W₀] [Module k W₀] where
  base : B₁ → (T.level 1).space →ₗ[k] W₀
  res : ∀ j, B₁ → (T.level j).space →ₗ[k] W₀
  pull : ∀ j x z, res j x (includeOne T j z) = base (j.n • x) z
  shift : ∀ j a, j.n^2 • a = 0 → ∃ g : (T.level j).T,
    (T.torsion j).label (.ofMul ((T.level j).E.q g)) = inc a ∧
    ∀ x, ∃ c : kˣ, ∀ u, res j x ((T.level j).ρ g u) = c.val • res j (x+a) u

namespace FiberSystem
variable (G : FactorRestriction (A := A) r Q E' s T Y)

def translation (P : FiberSystem T inc W₀) (post : W₀ →ₗ[k] W)
    (at_zero : ∀ j u, post (P.res j 0 u) = G.res.classes u.val)
    (initial : ∀ x z y, post (P.base x (G.prod z y)) = value x y • G.incl.classes z)
    (j : OddIndex) : FiberTranslation G inc value j where
  res := LinearMap.pi (fun x => post.comp (P.res j x))
  domain := Set.univ
  initial _ _ := Set.mem_univ _
  origin u _ := at_zero j u
  pull z y x := by
    rw [LinearMap.pi_apply,LinearMap.comp_apply,P.pull,initial]
  points := {a | j.n^2 • a = 0}
  span _ h := AddSubgroup.subset_closure h
  shift a ha := by
    obtain ⟨g,hg,act⟩ := P.shift j a ha
    refine ⟨g,hg,fun _ => Iff.rfl,fun x => ?_⟩
    obtain ⟨c,hc⟩ := act x
    refine ⟨c,fun u _ => ?_⟩
    rw [LinearMap.pi_apply,LinearMap.comp_apply,hc,map_smul]
    rfl

end FiberSystem
end HamiltonSplit
end
end ACSP.Arithmetic
