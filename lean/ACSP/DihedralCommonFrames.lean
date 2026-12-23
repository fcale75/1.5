import ACSP.DihedralDivisorIsomorphism

/-! # Testing a map on affine opens trivializing two line bundles at once -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules LocalFrameMap
open CategoryTheory.Limits hiding pullback
noncomputable section
set_option maxHeartbeats 2000000
variable {X Y : Scheme.{0}} {j : Y ⟶ X} {K N L : X.Modules} {M : Y.Modules}
    {U : X.Opens}
namespace SectionDivisor

theorem common_frames {A B : X.Modules} (k : locallyFreeOne K) (n : locallyFreeOne N)
    {a b : A ⟶ B} (eq : ∀ U : X.Opens, IsAffineOpen U →
      ∀ e : Γ(K,U), LocalFrameMap.FrameOn K U e → ∀ u : Γ(N,U), LocalFrameMap.FrameOn N U u →
        ∀ x : Γ(A,U), a.app U x = b.app U x) : a = b := by
  apply affine_frame_ext k
  intro V _ e he x
  let I := {W : X.Opens // W ≤ V ∧ IsAffineOpen W ∧ ∃ u : Γ(N,W), LocalFrameMap.FrameOn N W u}
  have cover : V ≤ ⨆ i : I, i.val := by
    intro y hy
    obtain ⟨W,le,fr,mem⟩ := affine_frame n V y hy
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨W,le,fr⟩,mem⟩
  let F : TopCat.Sheaf Ab X := ⟨B.presheaf,B.isSheaf⟩
  apply F.eq_of_locally_eq' (fun i : I => i.val) V
    (fun i => homOfLE i.property.1) cover _ _
  intro i
  change LocalFrameMap.res B i.property.1 (a.app V x) =
    LocalFrameMap.res B i.property.1 (b.app V x)
  rw [← LocalFrameMap.naturality,← LocalFrameMap.naturality]
  obtain ⟨aff,u,hu⟩ := i.property.2
  exact eq _ aff _ (PointFrames.frame_restrict he i.property.1) u hu _

theorem iso_common_frames {A B : X.Modules} (k : locallyFreeOne K) (n : locallyFreeOne N)
    (a : A ⟶ B) (bij : ∀ U : X.Opens, IsAffineOpen U →
      ∀ e : Γ(K,U), LocalFrameMap.FrameOn K U e → ∀ u : Γ(N,U), LocalFrameMap.FrameOn N U u →
        Function.Bijective (a.app U)) : IsIso a := by
  have : Mono a := by
    constructor
    intro T f g h
    apply common_frames k n
    intro V v e he u hu x
    exact (bij V v e he u hu).1 (congrArg (fun l : T ⟶ B => l.app V x) h)
  have : Epi a := by
    constructor
    intro T f g h
    apply common_frames k n
    intro V v e he u hu x
    obtain ⟨y,rfl⟩ := (bij V v e he u hu).2 x
    exact congrArg (fun l : A ⟶ T => l.app V y) h
  exact isIso_of_mono_of_epi _

end SectionDivisor
end
end ACSP.Inversion.ProjectivePair.Cech
