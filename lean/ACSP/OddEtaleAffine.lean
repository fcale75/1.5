import ACSP.SquareZeroAffineLift

/-! # Odd multiplication is étale on affine charts of a smooth group -/
namespace ACSP.Inversion.SquareZero
open AlgebraicGeometry CategoryTheory MonObj ACSP.TwoLines.FiniteKernel
noncomputable section
variable {k R B : Type} [Field k] [CommRing R] [Algebra k R]
    [CommRing B] [Algebra k B] (f : R →ₐ[k] B)
set_option maxHeartbeats 2000000
variable {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    (i : base k R ⟶ G) (j : base k B ⟶ G) {n : ℕ}
    (eq : j ≫ (𝟙 G)^n = change f ≫ i)

variable [IsOpenImmersion i.left] [IsOpenImmersion j.left] [Smooth G.hom]

include i in
omit [GrpObj G] in
theorem smooth_chart : Algebra.Smooth k R := by
  have sm : Smooth (base k R).hom := by rw [← Over.w i]; infer_instance
  apply RingHom.smooth_algebraMap.mp
  exact (HasRingHomProperty.Spec_iff (P := @Smooth)
    (φ := CommRingCat.ofHom (algebraMap k R))).mp sm

variable [CharP k 2] [IsCommMonObj G]

include eq in
theorem odd_affine (odd : Odd n) : Etale (change f).left := by
  have sm := smooth_chart j
  have sm' := smooth_chart i
  apply (HasRingHomProperty.Spec_iff (P := @Etale)
    (φ := CommRingCat.ofHom f.toRingHom)).mpr
  exact etale_ring f (lifts_of_odd f i j eq odd) (RingHom.finiteType_algebraMap.mpr inferInstance)
    (RingHom.finitePresentation_algebraMap.mpr inferInstance)

end
end ACSP.Inversion.SquareZero
