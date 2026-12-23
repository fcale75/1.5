import ACSP.ThetaOddSeparation

namespace ACSP.Inversion.KernelCoordinates
open AlgebraicGeometry CategoryTheory MonObj ACSP.TwoLines.FiniteKernel
noncomputable section
set_option maxHeartbeats 2200000
variable {k : Type} [Field k]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    {φ : X ⟶ Y} [IsMonHom φ] (D : KernelCoordinates φ)

theorem augmentation_unique {A : Type} [CommRing A] [Algebra k A] [IsLocalRing A]
    (a b : A →ₐ[k] k) : a = b := by
  have ker (p : A →ₐ[k] k) : RingHom.ker p.toRingHom = IsLocalRing.maximalIdeal A :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective p.toRingHom
      (show Function.Surjective p from fun u => ⟨algebraMap k A u,p.commutes u⟩))
  ext y
  have h : y - algebraMap k A (b y) ∈ RingHom.ker a.toRingHom := by
    rw [ker,← ker b]
    change b _ = 0
    rw [map_sub,b.commutes,Algebra.algebraMap_self_apply,sub_self]
  change a _ = 0 at h
  rwa [map_sub,a.commutes,Algebra.algebraMap_self_apply,sub_eq_zero] at h

theorem kernel_point (x : D.R →ₐ[k] DualNumber k) :
    change x ≫ D.inclusionMap = (D.pointEquivalence (DualNumber k) x).val := by
  change _ = points D.original _ x ≫ _
  rw [points_apply,Category.assoc]
  rfl

theorem kernel_point_zero (x : D.R →ₐ[k] DualNumber k) :
    change x ≫ D.inclusionMap = 1 ↔ x = (Algebra.ofId k (DualNumber k)).comp D.origin := by
  rw [kernel_point]
  constructor
  · intro h
    apply (D.pointEquivalence _).injective
    rw [ThetaScheme.origin_pull]
    exact Subtype.ext h
  · rintro rfl
    rw [ThetaScheme.origin_pull]
    rfl

variable [IsCommMonObj X] [CharP k 2] [IsLocalRing D.R]

theorem odd_tangent (x : D.R →ₐ[k] DualNumber k) {n : ℕ} (hn : Odd n) :
    (change x ≫ D.inclusionMap)^n = change x ≫ D.inclusionMap := by
  let a := TrivSqZeroExt.fstHom k k k
  let I := RingHom.ker a.toRingHom
  have sq : I^2 = ⊥ := by
    rw [pow_two,eq_bot_iff,Ideal.mul_le]
    intro u hu v hv
    change u.fst = 0 at hu
    change v.fst = 0 at hv
    change u * v = 0
    apply TrivSqZeroExt.ext <;> simp [hu,hv]
  apply SquareZero.odd_on_kernel I sq hn
  let m := Ideal.Quotient.mkₐ k I
  let y := (Algebra.ofId k (DualNumber k)).comp D.origin
  have e : m.comp x = m.comp y := by
    ext u
    change Ideal.Quotient.mk I (x u) = Ideal.Quotient.mk I (y u)
    apply Ideal.Quotient.eq.mpr
    change a (x u - y u) = 0
    rw [map_sub,sub_eq_zero]
    exact DFunLike.congr_fun (augmentation_unique (a.comp x) (a.comp y)) u
  rw [← Category.assoc,← change_comp,e,change_comp,Category.assoc,
    (D.kernel_point_zero y).mpr rfl,comp_one]

end
end ACSP.Inversion.KernelCoordinates
