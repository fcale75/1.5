import ACSP.InversionInterchange
import ACSP.ProductScalar
import ACSP.InitialTheta

/-! # First-factor inversion determines the action of simultaneous inversion

The input is functoriality for inversion on the first factor with an arbitrary
bundle isomorphism. Its normalization is immaterial in characteristic two.
-/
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


/-- The first-factor inversion fixes the slice at zero and pulls back
ordinary products by some isomorphism from the inverted bundle. -/
def FirstInversion : Prop :=
  (∀ w, G.res.middle (A.middle g w) = G.res.middle w) ∧
  ∃ (c : B₁ → kˣ) (h : D₁.functions.RegularChange (pullFrame D₁.M Neg.neg) D₁.M c),
    ∀ z y, A.classes g (G.prod z y).val = (G.prod z (D₁.liftNegative h y)).val

variable {G g} [CharP k 2]

theorem FirstInversion.interchange (act : G.FirstInversion g)
    (twice : g * g = 1) {j : OddIndex} (layer : BundleProducts D₁ G inc j)
    (z : V.H) (u v : D₁.Half) :
    A.classes g (G.prod z (D₁.pair u v)).val = (G.prod z (D₁.pair v u)).val := by
  obtain ⟨_,c,h,action⟩ := act
  obtain ⟨a,ha⟩ := product_scalar layer (D₁.interchange_regular.inverse.compose h)
  have flip (x y : D₁.Half) :
      A.classes g (G.prod z (D₁.pair x y)).val = a.val • (G.prod z (D₁.pair y x)).val := by
    rw [action,D₁.liftNegative_pair,ha]
  rw [flip]
  by_cases zero : (G.prod z (D₁.pair v u)).val = 0
  · rw [zero,smul_zero]
  have e : a.val ^ 2 = 1 := by
    apply smul_left_injective k zero
    dsimp only
    rw [pow_two,mul_smul,← flip u v,← map_smul,← flip v u,one_smul]
    change (A.classes g * A.classes g) _ = _
    rw [← map_mul,twice,map_one]
    rfl
  have one : a.val = 1 := (sq_eq_one_iff.mp e).elim id (fun h => h.trans (CharTwo.neg_eq _))
  rw [one,one_smul]

theorem FirstInversion.simultaneous (act : G.FirstInversion (r⁻¹ * g))
    (square : (r⁻¹ * g) * (r⁻¹ * g) = 1)
    {j : OddIndex} (layer : BundleProducts D₁ G inc j) : G.InversionLaws g := by
  have prod : A.middle g = A.middle r * A.middle (r⁻¹ * g) := by
    rw [← map_mul,mul_inv_cancel_left]
  have prod' : A.classes g = A.classes r * A.classes (r⁻¹ * g) := by
    rw [← map_mul,mul_inv_cancel_left]
  constructor
  · intro w
    rw [prod]
    change G.res.middle ((A.middle r).toLinearMap (A.middle (r⁻¹ * g) w)) = _
    rw [G.res.comm,act.1]
  intro m u v
  rw [prod']
  change A.classes r (A.classes (r⁻¹ * g) _) = _
  rw [act.interchange square layer,G.reflect]

theorem FirstInversion.laws [CharZero D] [DecidableEq I]
    (act : G.FirstInversion (r⁻¹ * g)) (hr : r.val = B.pointAt d i) (hg : g.val = inversion B d)
    (layers : ∀ j : OddIndex, j.n.Prime → Nonempty (BundleProducts D₁ G inc j)) :
    G.InversionLaws g := by
  obtain ⟨layer⟩ := layers ⟨3,⟨1,rfl⟩⟩ (by change Nat.Prime 3; decide)
  apply act.simultaneous _ layer
  have ri : r⁻¹ = r := Subtype.ext (by rw [Subgroup.coe_inv,hr,point_inv])
  have gi : g⁻¹ = g := by
    apply Subtype.ext
    rw [Subgroup.coe_inv,hg]
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    rfl
  have cr : Commute r g := Subtype.ext (by
    rw [Subgroup.coe_mul,Subgroup.coe_mul,hg]
    exact inversion_central _)
  rw [ri,mul_assoc,← mul_assoc g,← cr.eq,mul_assoc,show g*g = 1 by simpa only [gi] using inv_mul_cancel g,
    mul_one]
  simpa only [ri] using inv_mul_cancel r

end FactorRestriction
end HamiltonSplit
end
end ACSP.Arithmetic
