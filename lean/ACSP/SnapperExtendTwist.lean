import ACSP.SnapperLocalTwist
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Inversion.ProjectivePair.Cech
noncomputable section
set_option maxHeartbeats 1600000
variable {X : Scheme.{0}} {M N L : X.Modules}

open LocalFrameMap PicardSystem PointFrames
variable {B : Type} [AddCommGroup B] {U V : X.Opens}

open TopologicalSpace
theorem common_affine (l : locallyFreeOne M) (m : locallyFreeOne N) (x : X) :
    ∃ V : X.Opens, x ∈ V ∧ IsAffineOpen V ∧
      ∃ (e : Γ(M,V)) (w : Γ(N,V)), FrameOn M V e ∧ FrameOn N V w := by
  obtain ⟨W,hx,w,hw⟩ := m x
  obtain ⟨V,le,⟨aff,e,he⟩,mem⟩ := affine_frame l W x hx
  exact ⟨V,mem,aff,e,_,he,frame_restrict hw le⟩

variable [CompactSpace X] [AlgebraicGeometry.IsIntegral X]

theorem extend_twist (Q : PicardSystem X B) (a b : B) (cut : cuts Q a U)
    (ne : (U : Set X).Nonempty) (x : Γ(Q.rep b,U)) :
    ∃ (m : ℕ) (_ : 0 < m) (t : Γ(Q.rep (m • a),U)), FrameOn (Q.rep (m • a)) U t ∧
      ∃ z : Γ(Q.rep (m • a + b),⊤), LocalFrameMap.res _ le_top z =
        (Q.product _ _).mul U t x := by
  classical
  obtain ⟨s,hs⟩ := cut
  choose v mem aff e w he hw using common_affine (Q.line a) (Q.line b)
  obtain ⟨J,cov⟩ := isCompact_univ.elim_finite_subcover (fun i => (v i : Set X))
    (fun i => (v i).isOpen) (fun i _ => Set.mem_iUnion.mpr ⟨i,mem i⟩)
  have sub : ⊤ ≤ ⨆ i : J, v i.val := by
    intro y _
    obtain ⟨i,hi,h⟩ := Set.mem_iUnion₂.mp (cov (Set.mem_univ y))
    exact Opens.mem_iSup.mpr ⟨⟨i,hi⟩,h⟩
  have coord (i : X) : ∃ c : Γ(X,v i), LocalFrameMap.res _ le_top s = c • e i := by
    have gen := he i _ le_rfl
    rw [Euler.same_open] at gen
    obtain ⟨c,hc⟩ := gen.2 (LocalFrameMap.res _ le_top s)
    exact ⟨c,hc.symm⟩
  choose c hc using coord
  choose n hn using fun i => local_twist (aff i) (c i) (Euler.basic_of_cut hs (he i) (hc i)) (hw i) x
  let m := J.sup n + 1
  obtain ⟨t,ht⟩ := Euler.section_power Q a s m (Nat.succ_pos _)
  choose u hu eq using fun i : J => ht _ (e i.val) (he i.val) (c i.val) (hc i.val)
  let T := Q.product (m • a) b
  choose z hz using fun i : J => hn i.val m
    ((Finset.le_sup (f := n) i.property).trans (Nat.le_succ _)) _ _ T (u i) t (eq i)
  refine ⟨m,Nat.succ_pos _,LocalFrameMap.res _ le_top t,?_,
    LineExtension.glue (fun i : J => v i.val) (fun _ => le_top) sub
      (fun i => ⟨_,product_frame T (hu i) (hw i.val)⟩) le_top ne _ z hz⟩
  have fr : FrameOn (Q.rep a) U (LocalFrameMap.res _ le_top s) := frame_of_near fun y h =>
    (generates_restrict le_top y h s).mpr (show y ∈ locus _ s by rw [hs]; exact h)
  obtain ⟨r,hr,eqr⟩ := ht U _ fr 1 (one_smul _ _).symm
  rw [eqr,one_pow,one_smul]
  exact hr

end
end ACSP.Polarization.Snapper
