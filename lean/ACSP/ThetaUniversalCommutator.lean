import ACSP.ThetaLiftCoordinates

/-! # Evaluating the universal commutator on the theta group -/
namespace ACSP.Inversion.ThetaScheme
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open ACSP.TwoLines.FiniteKernel TensorProduct KernelCoordinates
open Algebra.TensorProduct (productMap includeLeft includeRight)
noncomputable section
variable {k : Type} [Field k]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    {φ : X ⟶ Y} [IsMonHom φ]
    (H : ThetaScheme φ) (D : KernelCoordinates φ)
local notation "R₂" => D.R ⊗[k] D.R
variable {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

theorem origin_point : D.pointEquivalence k D.origin = 1 := by
  apply Subtype.ext
  change points D.original k ((points D.original k).symm _) ≫ equalizer.ι φ 1 = (1 : base k k ⟶ X)
  rw [Equiv.apply_symm_apply,equalizer.lift_ι]

theorem origin_pull (A : Type) [CommRing A] [Algebra k A] :
    D.pointEquivalence A ((Algebra.ofId k A).comp D.origin) = 1 := by
  rw [D.natural,origin_point,map_one]

omit [IsMonHom φ] in
theorem pull_twice {C : Type} [CommRing C] [Algebra k C] (i : A →ₐ[k] B) (j : C →ₐ[k] A)
    (x : base k C ⟶ H.T) : H.pull i (H.pull j x) = H.pull (i.comp j) x := by
  change change i ≫ change j ≫ x = change (i.comp j) ≫ x
  rw [change_comp,Category.assoc]

variable [IsLocalRing D.R]

theorem origin_scalar (A : Type) [CommRing A] [Algebra k A] :
    ∃ a : Aˣ, H.scalar A a = H.pull ((Algebra.ofId k A).comp D.origin) (H.sectionPoint D) := by
  apply ((H.extension A).exactness _).mp
  rw [section_over,origin_pull]

variable [IsCommMonObj X]

def sectionPair : ThetaPoint D.delta (H.extension D.R) (H.extension (R₂)) :=
  (H.threeRings D).point (H.sectionPoint D) (H.lift_point (universal D)).choose_spec

theorem commutator_eval (f g : D.R →ₐ[k] A) :
    H.pull f (H.sectionPoint D) * H.pull g (H.sectionPoint D) =
      H.scalar A (Units.map (productMap f g).toMonoidHom (H.sectionPair D).pairing) *
        (H.pull g (H.sectionPoint D) * H.pull f (H.sectionPoint D)) := by
  have h : H.pull (includeLeft : D.R →ₐ[k] R₂) (H.sectionPoint D) *
      H.pull includeRight (H.sectionPoint D) =
      H.scalar (R₂) (H.sectionPair D).pairing *
        (H.pull includeRight (H.sectionPoint D) * H.pull includeLeft (H.sectionPoint D)) :=
    (H.sectionPair D).law
  have s := congrArg (H.pull (productMap f g)) h
  have sc (a : (R₂)ˣ) : H.pull (productMap f g) (H.scalar (R₂) a) =
      H.scalar A (Units.map (productMap f g).toMonoidHom a) := H.natural _ _
  simp only [map_mul,sc,pull_twice,Algebra.TensorProduct.productMap_left,
    Algebra.TensorProduct.productMap_right] at s
  exact s

theorem commutator_origin (g : D.R →ₐ[k] A) :
    productMap ((Algebra.ofId k A).comp D.origin) g (H.sectionPair D).pairing.val = 1 := by
  have h := H.commutator_eval D ((Algebra.ofId k A).comp D.origin) g
  obtain ⟨a,e⟩ := H.origin_scalar D A
  rw [← e,(H.central A a _).eq] at h
  have u := H.injective A (show H.scalar A
      (Units.map (productMap ((Algebra.ofId k A).comp D.origin) g).toMonoidHom
        (H.sectionPair D).pairing) = H.scalar A 1 by
    rw [map_one]
    exact mul_right_cancel (h.symm.trans (_root_.one_mul _).symm))
  exact congrArg Units.val u

end
end ACSP.Inversion.ThetaScheme
