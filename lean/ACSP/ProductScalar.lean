import ACSP.FactorInversion

/-! # An automorphism over the identity acts by a single scalar on all external products -/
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


variable {G}
theorem product_scalar {j : OddIndex} (layer : BundleProducts D₁ G inc j)
    {c : B₁ → kˣ} (h : D₁.functions.RegularChange D₁.M D₁.M c) :
    ∃ a : kˣ, ∀ z y, (G.prod z (h.linear y)).val = a.val • (G.prod z y).val := by
  let pull := multiplyPull D₁.functions D₁.M j.n (D₁.regular_nsmul j.n)
  have hc : D₁.functions.RegularChange (move (multiple D₁.M j.n) 0)
      (multiple D₁.M j.n) (fun x => c (j.n • x)) := by
    rw [move_zero]
    exact fun x => D₁.regular_nsmul j.n x _ (h (j.n • x))
  obtain ⟨u,hu,act⟩ := layer.action 0 _ hc
  have e : (T.level j).E.q u = 1 := by
    apply Additive.ofMul.injective
    apply (T.torsion j).inj
    rw [hu,map_zero]
    exact (map_zero (T.torsion j).label).symm
  obtain ⟨a,rfl⟩ := ((T.level j).E.exactness u).mp e
  refine ⟨a,fun z y => ?_⟩
  have eq : translateBy hc (pull y) = pull (h.linear y) := by
    apply Subtype.ext
    funext x
    change (c (j.n • x)).val * y.val (j.n • (x+0)) = (c (j.n • x)).val * y.val (j.n • x)
    rw [add_zero]
  have ac := act z (pull y)
  rw [(T.level j).scalar,eq] at ac
  rw [← layer.ordinary,← layer.ordinary]
  exact congrArg Subtype.val ac.symm

end FactorRestriction
end HamiltonSplit
end
end ACSP.Arithmetic
