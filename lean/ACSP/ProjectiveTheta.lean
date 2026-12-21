import ACSP.ThetaMatrixPairing

/-! # A projective matrix over the coordinate ring of the polarization kernel

The only relation is on the universal pair of points. It implies the
projective multiplication law on points over every test algebra.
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

structure ProjectiveTheta (J : Type) [Fintype J] [DecidableEq J] where
  M : GL J D.R
  law : ∃ a : (R₂)ˣ, GeneralLinearGroup.map (includeLeft : D.R →ₐ[k] R₂).toRingHom M *
    GeneralLinearGroup.map (includeRight : D.R →ₐ[k] R₂).toRingHom M =
      GeneralLinearGroup.scalar J a * GeneralLinearGroup.map D.delta.toRingHom M

namespace ProjectiveTheta
variable {D} (P : ProjectiveTheta D J)

omit [Algebra k A] [Algebra k B] in
theorem scalar_map (f : A →+* B) (u : Aˣ) :
    GeneralLinearGroup.map f (GeneralLinearGroup.scalar J u) = GeneralLinearGroup.scalar J (Units.map f.toMonoidHom u) := by
  apply Units.ext
  change (Matrix.scalar J u.val).map f = Matrix.scalar J (f u.val)
  ext a b
  by_cases e : a = b <;> simp [Matrix.scalar_apply,e]

omit [Algebra k A] in
theorem central (u : Aˣ) (m : GL J A) : Commute (GeneralLinearGroup.scalar J u) m := by
  apply Units.ext
  exact (Matrix.scalar_commute _ (fun _ => Commute.all _ _) _).eq

def value (x : kernelPoints φ A) : GL J A :=
  GeneralLinearGroup.map ((D.pointEquivalence A).symm x).toRingHom P.M

theorem value_at (f : D.R →ₐ[k] A) :
    P.value (D.pointEquivalence A f) = GeneralLinearGroup.map f.toRingHom P.M := by
  rw [value,Equiv.symm_apply_apply]

theorem value_pull (i : A →ₐ[k] B) (x : kernelPoints φ A) :
    P.value (pullPoint φ i x) = GeneralLinearGroup.map i.toRingHom (P.value x) := by
  obtain ⟨f,rfl⟩ := (D.pointEquivalence A).surjective x
  rw [← D.natural,P.value_at,P.value_at]
  rfl

theorem product (x y : kernelPoints φ A) :
    ∃ a : Aˣ, P.value x * P.value y = GeneralLinearGroup.scalar J a * P.value (x*y) := by
  obtain ⟨f,rfl⟩ := (D.pointEquivalence A).surjective x
  obtain ⟨g,rfl⟩ := (D.pointEquivalence A).surjective y
  obtain ⟨a,law⟩ := P.law
  let i := productMap f g
  refine ⟨Units.map i.toMonoidHom a,?_⟩
  have h := congrArg (GeneralLinearGroup.map i.toRingHom) law
  rw [map_mul,map_mul,scalar_map] at h
  rw [← D.add_points,P.value_at,P.value_at,P.value_at]
  have left : GeneralLinearGroup.map i.toRingHom
      (GeneralLinearGroup.map (includeLeft : D.R →ₐ[k] R₂).toRingHom P.M) = GeneralLinearGroup.map f.toRingHom P.M := by
    change GeneralLinearGroup.map (i.comp includeLeft).toRingHom P.M = _
    unfold i
    rw [Algebra.TensorProduct.productMap_left]
  have right : GeneralLinearGroup.map i.toRingHom
      (GeneralLinearGroup.map (includeRight : D.R →ₐ[k] R₂).toRingHom P.M) = GeneralLinearGroup.map g.toRingHom P.M := by
    change GeneralLinearGroup.map (i.comp includeRight).toRingHom P.M = _
    unfold i
    rw [Algebra.TensorProduct.productMap_right]
  rw [left,right] at h
  exact h

end ProjectiveTheta
end
end ACSP.Inversion
