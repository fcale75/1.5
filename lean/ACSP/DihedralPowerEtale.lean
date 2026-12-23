import ACSP.DihedralPowerLift
import ACSP.OddEtaleReduced

/-! # Étaleness of multiplication by an integer invertible in positive characteristic -/
namespace ACSP.Inversion.SquareZero
open AlgebraicGeometry CategoryTheory MonObj ACSP.TwoLines.FiniteKernel
noncomputable section
variable {k R B : Type} [Field k] [CommRing R] [Algebra k R]
    [CommRing B] [Algebra k B] (f : R →ₐ[k] B)
set_option maxHeartbeats 2000000
variable {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    (i : base k R ⟶ G) (j : base k B ⟶ G) {n : ℕ}
    (eq : j ≫ (𝟙 G)^n = change f ≫ i)


variable [IsOpenImmersion i.left] [IsOpenImmersion j.left] [IsCommMonObj G] {m : ℕ}

include eq in
theorem lifts_of_power [Algebra.FormallySmooth k B] (unit : ((m*n : ℕ) : k) = 1) : lifts f := by
  intro A _ _ I sq x y hy
  let q := Ideal.Quotient.mkₐ k I
  have compat : change q ≫ change y ≫ i = (change x ≫ j)^n := by
    rw [← Category.assoc,← change_comp,show q.comp y = _ from hy,chart_power f i j eq]
  obtain ⟨v,hv⟩ := Algebra.FormallySmooth.exists_lift I ⟨2,sq⟩ x
  have pre : change q ≫ change v ≫ j = change x ≫ j := by
    rw [← Category.assoc,← change_comp,show q.comp v = _ from hv]
  obtain ⟨z,⟨red,pow⟩,unique⟩ := power_lift I sq unit _ _ compat ⟨_,pre⟩
  obtain ⟨u,hu⟩ := return_chart j I sq z x red
  refine ⟨u,⟨cancel_chart j ?_,cancel_chart i ?_⟩,?_⟩
  · rw [change_comp,Category.assoc,hu,red]
  · rw [chart_power f i j eq,hu,pow]
  · rintro w ⟨hw,hf⟩
    apply cancel_chart j
    rw [hu]
    apply unique
    constructor
    · rw [← Category.assoc,← change_comp,hw]
    · rw [← chart_power f i j eq,hf]


variable [Smooth G.hom]

include eq in
theorem power_affine (unit : ((m*n : ℕ) : k) = 1) : Etale (change f).left := by
  have sm := smooth_chart j
  have sm' := smooth_chart i
  apply (HasRingHomProperty.Spec_iff (P := @Etale)
    (φ := CommRingCat.ofHom f.toRingHom)).mpr
  exact etale_ring f (lifts_of_power f i j eq unit) (RingHom.finiteType_algebraMap.mpr inferInstance)
    (RingHom.finitePresentation_algebraMap.mpr inferInstance)

end
end ACSP.Inversion.SquareZero

namespace ACSP.Inversion.SquareZero
open AlgebraicGeometry CategoryTheory MonObj ACSP.TwoLines.FiniteKernel
noncomputable section
variable {k : Type} [Field k]
    (G : Over (Spec (CommRingCat.of k))) [GrpObj G] [IsCommMonObj G] [Smooth G.hom]
    {n m : ℕ} (unit : ((m*n : ℕ) : k) = 1)
set_option maxHeartbeats 2800000

include unit in
theorem power_chart_etale {U V : Scheme.{0}} [IsAffine U] [IsAffine V]
    (i : U ⟶ G.left) (j : V ⟶ G.left) [IsOpenImmersion i] [IsOpenImmersion j]
    (f : V ⟶ U) (h : j ≫ ((𝟙 G)^n).left = f ≫ i) : Etale f := by
  let Y := Over.mk (i ≫ G.hom)
  let Z := Over.mk (j ≫ G.hom)
  let a : Y ⟶ G := Over.homMk i rfl
  let b : Z ⟶ G := Over.homMk j rfl
  let g : Z ⟶ Y := Over.homMk f (by
    change f ≫ i ≫ G.hom = j ≫ G.hom
    rw [← Category.assoc,← h,Category.assoc,Over.w])
  have comm : b ≫ (𝟙 G)^n = g ≫ a := by ext1; exact h
  obtain ⟨R,⟨u⟩⟩ := (essImage_algSpec (G := Y)).mpr (show IsAffine U from inferInstance)
  obtain ⟨B,⟨v⟩⟩ := (essImage_algSpec (G := Z)).mpr (show IsAffine V from inferInstance)
  have uh : IsIso u.hom.left := inferInstanceAs (IsIso ((Over.forget _).map u.hom))
  have vh : IsIso v.hom.left := inferInstanceAs (IsIso ((Over.forget _).map v.hom))
  have vi : IsIso v.inv.left := inferInstanceAs (IsIso ((Over.forget _).map v.inv))
  have op₁ : IsOpenImmersion (u.hom ≫ a).left := inferInstanceAs (IsOpenImmersion (u.hom.left ≫ i))
  have op₂ : IsOpenImmersion (v.hom ≫ b).left := inferInstanceAs (IsOpenImmersion (v.hom.left ≫ j))
  obtain ⟨φ,hφ⟩ := (pointEquiv (R := k) (A := R.unop) (B := B.unop)).surjective
    (v.hom ≫ g ≫ u.inv)
  change change φ = _ at hφ
  have et : Etale (change φ).left := by
    apply power_affine φ (u.hom ≫ a) (v.hom ≫ b) _ unit
    rw [hφ,Category.assoc,comm,Category.assoc,Category.assoc,Iso.inv_hom_id_assoc]
  have e : v.inv ≫ change φ ≫ u.hom = g := by
    rw [hφ,Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id,Iso.inv_hom_id_assoc]
  have ef : v.inv.left ≫ (change φ).left ≫ u.hom.left = f :=
    congrArg Over.Hom.left e
  rw [← ef]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
theorem power_etale (unit : ((m*n : ℕ) : k) = 1) : Etale ((𝟙 G)^n).left := by
  let f := ((𝟙 G)^n).left
  let C := G.left.affineCover
  apply (IsZariskiLocalAtTarget.iff_of_openCover (P := @Etale) (f := f) C).mpr
  intro i
  let D := ((C.pullback₁ f).X i).affineCover
  apply (IsZariskiLocalAtSource.iff_of_openCover (P := @Etale) D).mpr
  intro j
  apply power_chart_etale G unit (C.f i) (D.f j ≫ (C.pullback₁ f).f i)
  rw [Category.assoc,Category.assoc,Scheme.Cover.pullbackHom_map]

end
end ACSP.Inversion.SquareZero
