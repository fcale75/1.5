import ACSP.FiberDirectImage

/-! # Normalizing the restriction maps away from zero -/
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


open AlgebraicGeometry CategoryTheory Inversion.ProjectivePair Inversion.ProjectivePair.Cech
variable [CharP k 2] {G : FactorRestriction (A := A) r Q E' s T Y} {j : OddIndex}


namespace FiberDirectImage
variable (C : FiberDirectImage G inc value j)

theorem normalize (x : B₁) :
    ∃ b : kˣ, (x = 0 → b = 1) ∧
      ∀ y, b.val * rowAtOrigin C.frame (C.eval x) (C.product y) = value (j.n • x) y := by
  by_cases hx : x = 0
  · subst x
    exact ⟨1,fun _ => rfl,fun y => by rw [eval,C.rigid,smul_zero,Units.val_one,one_mul]⟩
  obtain ⟨b,hb⟩ := equal_vanishing (value (j.n • x))
    ((rowAtOrigin C.frame (C.eval x)).comp C.product) (fun y => (C.vanish x y).symm)
  exact ⟨b,fun h => (hx h).elim,fun y => (hb y).symm⟩

def translation : FiberTranslation G inc value j where
  res := LinearMap.pi fun x => (C.normalize x).choose.val • C.restrictAt x
  domain := productClasses C.M C.edge
  initial z y := ⟨C.multiply y,C.base z,(C.natural z y).symm⟩
  origin u _ := by
    rw [LinearMap.pi_apply,LinearMap.smul_apply,(C.normalize 0).choose_spec.1 rfl,
      Units.val_one,one_smul]
    exact C.origin _
  pull z y x := by
    rw [LinearMap.pi_apply,LinearMap.smul_apply,C.restrict_product,← mul_smul,
      (C.normalize x).choose_spec.2]
  points := C.points
  span := C.span
  shift a ha := by
    obtain ⟨g,hg,stable,eq⟩ := C.restrict_shift a ha
    refine ⟨g,hg,stable,fun x => ?_⟩
    obtain ⟨b,hb⟩ := eq x
    refine ⟨(C.normalize x).choose * b * (C.normalize (x+a)).choose⁻¹,fun u hu => ?_⟩
    simp only [LinearMap.pi_apply,LinearMap.smul_apply,hb u hu,← mul_smul,← Units.val_mul,
      inv_mul_cancel_right]

end FiberDirectImage
end HamiltonSplit
end
end ACSP.Arithmetic

