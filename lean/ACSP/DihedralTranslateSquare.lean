import ACSP.DihedralBundleInversion
import ACSP.DihedralThetaSection
import ACSP.DihedralTorsionKernel

/-! # Pulling back an isomorphism over a translation

For a map f with target bundle N and a source translation x, pull
back an isomorphism over f(x) to one over x. At f(x) = 0 use the
identity. For an automorphism take x to be the inverse image of
the specified translation. Both applications use the same square.
-/
namespace ACSP.Hermitian.Orders.AuxiliaryOrder
open Matrix Inversion Arithmetic.Dihedral Form.UnitPair.Frame Module
noncomputable section
variable {D V C k : Type} [DivisionRing D] [StarRing D] [CharZero D]
    [AddCommGroup V] [Module Dᵐᵒᵖ V] {H : Form Dᵐᵒᵖ V} {P : H.UnitPair} {m : ℕ}
    {r : ℕ} (A : AuxiliaryOrder D r) (F : P.Frame m)
    [Field k] [AddCommGroup C]
    {B : PicardAction (inclusion A.S) (Fin 3 ⊕ Fin m) C} (R : EllipticRows B)
    (U W : PullbackSpaces B k)
local notation "J" => Fin 3 ⊕ Fin m
local notation "ι" => inclusion A.S
local notation "Δ" => F.levelTwo (ι)
local notation "mat" => F.integralRep (ι)
local notation "β" => Matrix.scalar (Fin 3 ⊕ Fin m) A.b
local notation "L" => R.bundle
local notation "Lₚ" => A.p • R.bundle

open scoped Matrix.Module
variable {T Y : Type} [Group T] [AddCommGroup Y] [Module A.S Y]
    (O : ThetaOperators k (U.space (A.p • R.bundle)) T ((Fin 3 ⊕ Fin m) → Y))

def translationSquares : Prop :=
  ∀ (N : C) (f : Matrix (J) (J) A.S) (hf : B.pull f N = Lₚ)
    (x : (J) → Y) (t : U.space N ≃ₗ[k] U.space N),
    ((f • x = 0 ∧ t = 1) ∨ (∃ (e : N = Lₚ) (a : T),
      O.E.q a = .ofAdd (f • x) ∧ (e ▸ t) = O.op a)) →
    ∃ b : T, O.E.q b = .ofAdd x ∧ ∀ v, U.pull f hf (t v) = O.op b (U.pull f hf v)

variable (sq : A.translationSquares R U O)

include sq in
theorem beta_fixed :
    O.fixesImage (A.betaPull R U) (IntegralSplit.betaKernel A (J) Y) := by
  intro x
  have h : (β) • x.toAdd.val = 0 := by
    rw [Matrix.Module.scalar_smul]
    exact x.toAdd.property
  obtain ⟨b,hb,act⟩ := sq _ (β) (A.pull_power R) x.toAdd.val 1 (.inl ⟨h,rfl⟩)
  exact ⟨b,hb,fun z => (act z).symm⟩

include sq in
omit [CharZero D] in
theorem minus_transports :
    O.transports (U.inversion (A.minus_power R)) (-AddMonoidHom.id _) := by
  intro t
  apply sq _ (-1) (A.minus_power R) _ (O.op t)
  refine .inr ⟨rfl,t,?_,rfl⟩
  simp

include sq in
theorem level_transports (g : Δ) :
    O.transports (A.onPower F R U g) (F.productAction (ι) Y g).toAddEquiv.toAddMonoidHom := by
  intro t
  apply sq _ ((mat) g⁻¹) (A.power_invariant F R A.p g⁻¹) _ (O.op t)
  refine .inr ⟨rfl,t,?_,rfl⟩
  change O.E.q t = .ofAdd (((mat) g⁻¹) • (((mat) g) • (O.E.q t).toAdd))
  rw [← mul_smul,← map_mul,inv_mul_cancel,map_one,one_smul]
  rfl


end
end ACSP.Hermitian.Orders.AuxiliaryOrder
