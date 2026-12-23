import ACSP.DihedralSectionZeroLocus

/-! # In a frame the kernel of restriction is the ideal of the local equation -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules LocalFrameMap FirstPull
noncomputable section
set_option maxHeartbeats 1800000
variable {X Y Z W : Scheme.{0}} {L : X.Modules} {M : Y.Modules} {N : Z.Modules}
    {U : X.Opens} {j : Y ⟶ X} {f : Z ⟶ X} {g : W ⟶ Z}
namespace SectionDivisor
variable {s : Γ(L,⊤)} {e : Γ(L,U)} {a : Γ(X,U)}

theorem pull_zero (u : f ⁻¹ᵁ U = ⊤)
    (eq : LocalFrameMap.res L (le_top : U ≤ ⊤) s = a • e) (kill : f.app U a = 0) :
    (pull f L).app ⊤ s = 0 := by
  have t := LocalFrameMap.naturality (pull f L) (le_top : U ≤ ⊤) s
  rw [eq] at t
  have v := LocalFrameMap.pull_smul (M := L) f a e
  rw [kill,zero_smul] at v
  apply (bijective_res ((pullback f).obj L) (f.preimage_mono (le_top : U ≤ ⊤)) u).1
  exact (t.symm.trans v).trans (map_zero _).symm

theorem equation_dvd (h : IsAffineOpen U) (cut : CutsOut s j)
    (eq : LocalFrameMap.res L (le_top : U ≤ ⊤) s = a • e)
    {b : Γ(X,U)} (van : j.app U b = 0) : a ∣ b := by
  obtain ⟨Z,t,u,ker⟩ := test_divisor h a
  have hz := pull_zero u eq ((ker a).mpr (dvd_refl _))
  obtain ⟨l,rfl⟩ := (cut Z t).mp hz
  apply (ker b).mp
  rw [Scheme.Hom.comp_app]
  change l.app (j ⁻¹ᵁ U) (j.app U b) = 0
  rw [van,map_zero]

theorem kernel_dvd (h : IsAffineOpen U) (cut : CutsOut s j)
    (frame : LocalFrameMap.FrameOn L U e)
    (eq : LocalFrameMap.res L (le_top : U ≤ ⊤) s = a • e)
    (i : (pullback j).obj L ≅ M) {b : Γ(X,U)}
    (van : (alongSection i).app U (b • e) = 0) : a ∣ b := by
  apply equation_dvd h cut eq
  apply (DeckValue.gen (alongSection_frame i frame)).1
  change j.app U b • (show Γ(M,j ⁻¹ᵁ U) from (alongSection i).app U e) =
    (0 : Γ(Y,j ⁻¹ᵁ U)) • (show Γ(M,j ⁻¹ᵁ U) from (alongSection i).app U e)
  rw [zero_smul]
  exact ((alongSection i).app_smul b e).symm.trans van

end SectionDivisor
end
end ACSP.Inversion.ProjectivePair.Cech
