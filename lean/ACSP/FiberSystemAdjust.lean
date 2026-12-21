import ACSP.FiberInitialProducts

/-! # Rescaling the fiber identifications independently at the initial level -/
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

namespace FiberSystem
variable (P : FiberSystem T inc W₀) (c : B₁ → kˣ)

def adjust : FiberSystem T inc W₀ where
  base x := (c x).val • P.base x
  res j x := (c (j.n • x)).val • P.res j x
  pull j x z := by rw [LinearMap.smul_apply,LinearMap.smul_apply,P.pull]
  shift j a ha := by
    obtain ⟨g,hg,act⟩ := P.shift j a ha
    refine ⟨g,hg,fun x => ?_⟩
    obtain ⟨b,hb⟩ := act x
    refine ⟨c (j.n • x) * b * (c (j.n • (x+a)))⁻¹,fun u => ?_⟩
    simp only [LinearMap.smul_apply,hb,← mul_smul,← Units.val_mul,inv_mul_cancel_right]

variable (G : FactorRestriction (A := A) r Q E' s T Y)

def normalized (post : W₀ →ₗ[k] W)
    (at_zero : ∀ j u, post (P.res j 0 u) = G.res.classes u.val)
    (initial : ∀ x, ∃ b : kˣ, (x = 0 → b = 1) ∧
      ∀ z y, b.val • post (P.base x (G.prod z y)) = value x y • G.incl.classes z)
    (j : OddIndex) : FiberTranslation G inc value j := by
  let d := fun x => (initial x).choose
  refine (P.adjust d).translation G post ?_ ?_ j
  · intro l u
    change post ((d (l.n • (0 : B₁))).val • P.res l 0 u) = _
    rw [smul_zero,show d 0 = 1 from (initial 0).choose_spec.1 rfl,
      Units.val_one,one_smul,at_zero]
  intro x z y
  change post ((d x).val • P.base x (G.prod z y)) = _
  rw [map_smul]
  exact (initial x).choose_spec.2 z y

end FiberSystem
end HamiltonSplit
end
end ACSP.Arithmetic
