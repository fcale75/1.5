import ACSP.LineDenseRestriction
import ACSP.SectionGeneration
import ACSP.DeckClosedPoints

/-! # Detecting a section of a line bundle at closed points -/
namespace ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
open AlgebraicGeometry CategoryTheory TopologicalSpace
noncomputable section
variable {X Y : Scheme.{0}} {L : X.Modules} {M : Y.Modules} {U : X.Opens}
set_option maxHeartbeats 1000000

theorem zero_not_generator (free : locallyFreeOne L) (x : X) (hx : x ∈ U) :
    ¬ GeneratesNear L x (U := U) 0 := by
  obtain ⟨W,hw,t,f⟩ := free x
  let A := U ⊓ W
  let j : A ≤ W := inf_le_right
  have frame : FrameOn L A (res L j t) := by
    intro V h
    unfold res
    rw [SectionProduct.restrict_twice]
    exact f V _
  have r := generates_restrict (L := L) (inf_le_left : A ≤ U) x ⟨hx,hw⟩ 0
  have e := generates_basic frame 0 x
  rw [map_zero] at r
  rw [zero_smul,Scheme.basicOpen_zero] at e
  exact fun h => e.mp (r.mpr h)

theorem closed_detection [AlgebraicGeometry.IsReduced X] [JacobsonSpace X]
    (free : locallyFreeOne L) (s : Γ(L,U))
    (h : ∀ x : X, x ∈ U → IsClosed ({x} : Set X) → ¬ GeneratesNear L x s) :
    s = 0 := by
  choose W mem t gen using fun x : U => free x.val
  let F : TopCat.Sheaf Ab X := ⟨L.presheaf,L.isSheaf⟩
  have cov : U ≤ ⨆ x : U, U ⊓ W x := fun x hx =>
    Opens.mem_iSup.mpr ⟨⟨x,hx⟩,hx,mem _⟩
  apply F.eq_of_locally_eq' (fun x : U => U ⊓ W x) U (fun _ => homOfLE inf_le_left) cov
  intro x
  let A := U ⊓ W x
  let i : A ≤ U := inf_le_left
  let j : A ≤ W x := inf_le_right
  have frame : FrameOn L A (res L j (t x)) := by
    intro V l
    unfold res
    rw [SectionProduct.restrict_twice]
    exact gen x V _
  obtain ⟨c,hc⟩ := (gen x A j).2 (res L i s)
  change c • res L j (t x) = res L i s at hc
  have z : c = 0 := by
    apply eq_zero_of_basicOpen_eq_bot
    rw [← Opens.not_nonempty_iff_eq_bot]
    intro ne
    obtain ⟨y,hy,cl⟩ := nonempty_inter_closedPoints ne (X.basicOpen c).isOpen.isLocallyClosed
    have hy' := (X.basicOpen_le c) hy
    apply h y (i hy') cl
    apply (generates_restrict i y hy' s).mp
    rw [← show c • res L j (t x) = L.presheaf.map (homOfLE i).op s from hc]
    exact (generates_basic frame c y).mpr hy
  change res L i s = res L i 0
  rw [← hc,z,zero_smul]
  exact (map_zero _).symm

end
end ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
