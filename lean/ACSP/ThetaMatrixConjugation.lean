import ACSP.ThetaProjectiveSections

/-! # Conjugation on the matrix extension

It suffices that Q commute projectively with the universal matrix over R.
Conjugation preserves every fibre, including over nonreduced algebras.
-/
namespace ACSP.Inversion
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open ACSP.TwoLines.FiniteKernel TensorProduct Matrix
open Algebra.TensorProduct (productMap includeLeft includeRight)
noncomputable section
variable {k : Type} [Field k]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    {φ : X ⟶ Y} [IsMonHom φ]
open KernelCoordinates
variable (D : KernelCoordinates φ) {J : Type} [Fintype J] [DecidableEq J]
local notation "R₂" => D.R ⊗[k] D.R
local notation "R₃" => D.R ⊗[k] (D.R ⊗[k] D.R)
local notation "sc" => GeneralLinearGroup.scalar J
variable {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

namespace ProjectiveTheta
variable {D} (P : ProjectiveTheta D J)

def preserves (Q : GL J k) : Prop :=
  ∃ a : D.Rˣ, GeneralLinearGroup.map (algebraMap k D.R) Q * P.M =
    sc a * P.M * GeneralLinearGroup.map (algebraMap k D.R) Q

variable {P} {Q : GL J k} (h : P.preserves Q)
local notation "Q₀" => GeneralLinearGroup.map (algebraMap k A) Q

theorem scalar_change (Q : GL J k) (i : A →ₐ[k] B) :
    GeneralLinearGroup.map i.toRingHom (GeneralLinearGroup.map (algebraMap k A) Q) = GeneralLinearGroup.map (algebraMap k B) Q := by
  apply Units.ext
  ext a b
  exact i.commutes (Q.val a b)

include h in
theorem preserves.fibre (x : kernelPoints φ A) :
    ∃ b : Aˣ, Q₀ * P.value x * (Q₀)⁻¹ = sc b * P.value x := by
  obtain ⟨a,cov⟩ := h
  obtain ⟨f,rfl⟩ := (D.pointEquivalence A).surjective x
  refine ⟨Units.map f.toMonoidHom a,?_⟩
  have eq := congrArg (GeneralLinearGroup.map f.toRingHom) cov
  rw [map_mul,map_mul,map_mul,scalar_change Q f,scalar_map f.toRingHom a] at eq
  rw [P.value_at,eq,mul_inv_cancel_right]

def preserves.act (h : P.preserves Q) (A : Type) [CommRing A] [Algebra k A] :
    P.group A →* P.group A where
  toFun x := ⟨(x.val.1, GeneralLinearGroup.map (algebraMap k A) Q * x.val.2 *
    (GeneralLinearGroup.map (algebraMap k A) Q)⁻¹),by
    obtain ⟨a,ha⟩ := x.property
    obtain ⟨b,hb⟩ := h.fibre x.val.1
    let q := GeneralLinearGroup.map (algebraMap k A) Q
    refine ⟨a*b,?_⟩
    change q * x.val.2 * q⁻¹ = sc (a*b) * P.value x.val.1
    rw [ha,← _root_.mul_assoc q,(central a q).symm.eq,_root_.mul_assoc (sc a),
      _root_.mul_assoc (sc a),hb,map_mul,_root_.mul_assoc]⟩
  map_one' := by
    apply Subtype.ext
    let q := GeneralLinearGroup.map (algebraMap k A) Q
    exact Prod.ext rfl (show q * 1 * q⁻¹ = 1 by rw [_root_.mul_one,mul_inv_cancel])
  map_mul' x y := by
    apply Subtype.ext
    let q := GeneralLinearGroup.map (algebraMap k A) Q
    refine Prod.ext rfl ?_
    change q * (x.val.2 * y.val.2) * q⁻¹ = q * x.val.2 * q⁻¹ * (q * y.val.2 * q⁻¹)
    simp only [_root_.mul_assoc,inv_mul_cancel_left]

theorem preserves.fix (h : P.preserves Q) (a : Aˣ) :
    h.act A (P.scalar A a) = P.scalar A a := by
  apply Subtype.ext
  refine Prod.ext rfl ?_
  change Q₀ * sc a * (Q₀)⁻¹ = sc a
  rw [(central a _).symm.eq,mul_inv_cancel_right]

theorem preserves.natural (h : P.preserves Q) (i : A →ₐ[k] B) (x : P.group A) :
    P.pull i (h.act A x) = h.act B (P.pull i x) := by
  apply Subtype.ext
  refine Prod.ext rfl ?_
  change GeneralLinearGroup.map i.toRingHom (Q₀ * x.val.2 * (Q₀)⁻¹) =
    GeneralLinearGroup.map (algebraMap k B) Q * GeneralLinearGroup.map i.toRingHom x.val.2 *
    (GeneralLinearGroup.map (algebraMap k B) Q)⁻¹
  rw [map_mul,map_mul,map_inv,scalar_change]

theorem preserves.covariance (h : P.preserves Q) (x : P.group A) :
    (Q₀).val * P.representation A x = P.representation A (h.act A x) * (Q₀).val := by
  exact congrArg Units.val (show Q₀ * x.val.2 = Q₀ * x.val.2 * (Q₀)⁻¹ * Q₀ from
    (inv_mul_cancel_right _ _).symm)

end ProjectiveTheta
end
end ACSP.Inversion
