import ACSP.OddEtaleAffine

/-! # Arbitrary affine opens in the source and target of odd multiplication -/
namespace ACSP.Inversion.SquareZero
open AlgebraicGeometry CategoryTheory MonObj ACSP.TwoLines.FiniteKernel
noncomputable section
variable {k : Type} [Field k] [CharP k 2]
    (G : Over (Spec (CommRingCat.of k))) [GrpObj G] [IsCommMonObj G] [Smooth G.hom]
    {n : ℕ} (odd : Odd n)
set_option maxHeartbeats 2800000

include odd in
theorem chart_etale {U V : Scheme.{0}} [IsAffine U] [IsAffine V]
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
    apply odd_affine φ (u.hom ≫ a) (v.hom ≫ b) _ odd
    rw [hφ,Category.assoc,comm,Category.assoc,Category.assoc,Iso.inv_hom_id_assoc]
  have e : v.inv ≫ change φ ≫ u.hom = g := by
    rw [hφ,Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id,Iso.inv_hom_id_assoc]
  have ef : v.inv.left ≫ (change φ).left ≫ u.hom.left = f :=
    congrArg Over.Hom.left e
  rw [← ef]
  infer_instance

end
end ACSP.Inversion.SquareZero
