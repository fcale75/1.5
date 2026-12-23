import ACSP.DihedralLocalEquation

/-! # The local equation of a proper zero locus on an integral scheme is regular -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules LocalFrameMap FirstPull
noncomputable section
set_option maxHeartbeats 1800000
variable {X Y Z W : Scheme.{0}} {L : X.Modules} {M : Y.Modules} {N : Z.Modules}
    {U : X.Opens} {j : Y ⟶ X} {f : Z ⟶ X} {g : W ⟶ Z}
namespace SectionDivisor
open CategoryTheory.Limits hiding pullback
variable {s : Γ(L,⊤)} {e : Γ(L,U)} {a : Γ(X,U)}
    (cut : CutsOut s j) (i : (pullback j).obj L ≅ M)

theorem bySection_local (s : Γ(L,⊤)) (b : Γ(X,U)) :
    (bySection s).app U b = b • LocalFrameMap.res L le_top s := by
  have h : LocalFrameMap.res (functions X) (le_top : U ≤ ⊤) (constantOne ⊤) = constantOne U :=
    map_one (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom
  have v := LocalFrameMap.naturality (bySection s) (le_top : U ≤ ⊤) (constantOne ⊤)
  rw [h,bySection_one] at v
  rw [← v,← (bySection s).app_smul]
  exact congrArg ((bySection s).app U) (show b = b * 1 from (mul_one b).symm)

include cut in
theorem regular [AlgebraicGeometry.IsIntegral X] [Nonempty U] (h : IsAffineOpen U)
    (nd : ¬ IsDominant j) (eq : LocalFrameMap.res L (le_top : U ≤ ⊤) s = a • e) :
    a ≠ 0 := by
  intro ha
  have z := pull_zero h.fromSpec_preimage_self eq (by rw [ha,map_zero])
  obtain ⟨l,hl⟩ := (cut _ h.fromSpec).mp z
  apply nd
  have dom : IsDominant (l ≫ j) := by
    rw [hl,isDominant_iff,DenseRange,h.range_fromSpec]
    obtain ⟨x⟩ := ‹Nonempty U›
    exact U.2.dense ⟨x.val,x.property⟩
  exact IsDominant.of_comp l j

def toKernel : functions X ⟶ kernel (alongSection i) := by
  refine kernel.lift _ (bySection s) ?_
  apply unit_ext
  change (alongSection i).app ⊤ ((bySection s).app ⊤ (constantOne ⊤)) = 0
  rw [bySection_one,along_zero,cut]
  exact ⟨𝟙 Y,Category.id_comp _⟩

theorem kernel_value (b : Γ(X,U)) :
    (kernel.ι (alongSection i)).app U ((toKernel cut i).app U b) =
      b • LocalFrameMap.res L le_top s := by
  change (toKernel cut i ≫ kernel.ι (alongSection i)).app U b = _
  rw [toKernel,kernel.lift_ι]
  exact bySection_local s b

end SectionDivisor
end
end ACSP.Inversion.ProjectivePair.Cech
