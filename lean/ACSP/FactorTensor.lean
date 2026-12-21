import ACSP.TensorInversion
import ACSP.ComplementInversion
import ACSP.FirstFactorInversion

/-! # Both partial inversions from their action on the fibers of the product

For reflection in the complement the fiber is preserved. Even allowing
an arbitrary scalar on each fiber gives the same action in characteristic
two, since the reflection is an involution. -/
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

structure FactorTensor (D : FirstBundle k B₁)
    (r g : A.Δ) (Q : V.Square) (E' : Evaluation k U W) (s : U →ₗ[k] U)
    (T : TateLevels F I k Z X₀) where
  res : Pull E E' (A.middle r).toLinearMap s
  incl : Pull Q.seq E' V.onIdeal s
  e : D.Y ⊗[k] V.H ≃ₗ[k] (T.level 1).space
  complement : ∃ c : B₁ → kˣ, ∀ v : (T.level 1).space, ∃ u : (T.level 1).space, u.val = A.classes r v.val ∧
    ∀ x, D.fibers e u x = (c x).val • V.ordinaryInversion (D.fibers e v x)
  first : ∃ c : B₁ → kˣ, ∀ v : (T.level 1).space, ∃ u : (T.level 1).space, u.val = A.classes g v.val ∧
    ∀ x, D.fibers e u x = (c x).val • D.fibers e v (-x)
  origin : ∀ w, res.middle (A.middle g w) = res.middle w

namespace FactorTensor
variable {D₁ : FirstBundle k B₁} {g : A.Δ}
    (B₀ : FactorTensor D₁ (A := A) r g Q E' s T)
    [CharP k 2] (twice : r * r = 1)

include twice in
theorem reflection (v : (T.level 1).space) :
    ∃ u : (T.level 1).space, u.val = A.classes r v.val ∧
      ∀ x, D₁.fibers B₀.e u x = V.ordinaryInversion (D₁.fibers B₀.e v x) := by
  obtain ⟨c,h⟩ := B₀.complement
  obtain ⟨u,hu,eu⟩ := h v
  obtain ⟨w,hw,ew⟩ := h u
  have eq : w = v := by
    apply Subtype.ext
    rw [hw,hu,← LinearEquiv.mul_apply,← map_mul,twice,map_one]
    rfl
  subst w
  refine ⟨u,hu,fun x => ?_⟩
  have hx := ew x
  rw [eu,map_smul,V.ordinary_twice,← mul_smul,← pow_two] at hx
  rw [eu]
  by_cases z : D₁.fibers B₀.e v x = 0
  · rw [z,map_zero,smul_zero]
  have one : (c x).val^2 = 1 := smul_left_injective k z (hx.symm.trans (one_smul _ _).symm)
  have val : (c x).val = 1 :=
    (sq_eq_one_iff.mp one).elim id (fun h => h.trans (CharTwo.neg_eq _))
  rw [val,one_smul]

def restriction (twice : r * r = 1) : FactorRestriction (A := A) r Q E' s T D₁.Y where
  res := B₀.res
  incl := B₀.incl
  prod := { toFun := fun z => B₀.e.toLinearMap.comp ((TensorProduct.mk k D₁.Y V.H).flip z)
            map_add' := fun z w => LinearMap.ext fun y => by
              change B₀.e (y ⊗ₜ[k] (z+w)) = B₀.e (y ⊗ₜ[k] z) + B₀.e (y ⊗ₜ[k] w)
              rw [tmul_add,map_add]
            map_smul' := fun a z => LinearMap.ext fun y => by
              change B₀.e (y ⊗ₜ[k] (a • z)) = a • B₀.e (y ⊗ₜ[k] z)
              rw [tmul_smul,map_smul] }
  reflect m y := by
    obtain ⟨u,hu,f⟩ := B₀.reflection twice (B₀.e (y ⊗ₜ[k] Q.seq.π m))
    change A.classes r (B₀.e (y ⊗ₜ[k] Q.seq.π m)).val =
      (B₀.e (y ⊗ₜ[k] Q.seq.π (V.onIdeal m))).val
    rw [← hu]
    apply congrArg Subtype.val
    apply D₁.fibers_injective B₀.e
    funext x
    rw [f,D₁.fibers_product,D₁.fibers_product,map_smul]
    exact congrArg (fun w => y.val x • w) (V.ordinary_forget m)

theorem inversion (twice : r * r = 1) : (B₀.restriction twice).FirstInversion g := by
  have := Q.ordinary_nontrivial
  obtain ⟨c,h⟩ := B₀.first
  have reg := D₁.fibers_regular B₀.e (c := c) (fun v => by
    obtain ⟨u,_,e⟩ := h v
    exact ⟨u,e⟩)
  refine ⟨B₀.origin,c,reg,fun z y => ?_⟩
  obtain ⟨u,hu,act⟩ := h (B₀.e (y ⊗ₜ[k] z))
  change A.classes g (B₀.e (y ⊗ₜ[k] z)).val =
    (B₀.e (D₁.liftNegative reg y ⊗ₜ[k] z)).val
  exact hu.symm.trans (congrArg Subtype.val (D₁.negative_product B₀.e reg u y z act))

end FactorTensor
end HamiltonSplit
end
end ACSP.Arithmetic
