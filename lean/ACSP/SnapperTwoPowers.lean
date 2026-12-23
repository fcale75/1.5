import ACSP.SnapperExtendTwist
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Inversion.ProjectivePair.Cech
noncomputable section
set_option maxHeartbeats 1600000
variable {X : Scheme.{0}} {M N L : X.Modules}

open LocalFrameMap PicardSystem PointFrames
variable {B : Type} [AddCommGroup B] {U V : X.Opens}

def atPoint (Q : PicardSystem X B) (a : B) (x : X) : Prop :=
  ∃ V : Set X, x ∈ V ∧ cuts Q a V

theorem atPoint.add {Q : PicardSystem X B} {a b : B} {x : X}
    (ha : atPoint Q a x) (hb : atPoint Q b x) : atPoint Q (a+b) x := by
  obtain ⟨V,hV,v⟩ := ha
  obtain ⟨W,hW,w⟩ := hb
  exact ⟨V ∩ W,⟨hV,hW⟩,v.add w⟩

theorem atPoint.raise {Q : PicardSystem X B} {a : B} {x : X}
    (ha : atPoint Q a x) {m : ℕ} (hm : 0 < m) : atPoint Q (m • a) x := by
  obtain ⟨V,hV,v⟩ := ha
  exact ⟨V,hV,v.power hm⟩

theorem atPoint.nearby {Q : PicardSystem X B} {a : B} {x : X}
    (ha : atPoint Q a x) : ∃ U : X.Opens, x ∈ U ∧ ∀ y ∈ U, atPoint Q a y := by
  obtain ⟨_,h,⟨s,rfl⟩⟩ := ha
  obtain ⟨W,w,m,fr⟩ := h
  exact ⟨W,m,fun _ hy => ⟨locus _ s,⟨W,w,hy,fr⟩,s,rfl⟩⟩

variable [CompactSpace X] [AlgebraicGeometry.IsIntegral X]

theorem local_pair (Q : PicardSystem X B) (a b : B) (amp : ample (Q.rep a)) (x : X) :
    ∃ (n : ℕ) (_ : 0 < n) (V : X.Opens), x ∈ V ∧
      ∀ y ∈ V, atPoint Q (n • a) y ∧ atPoint Q (n • a + b) y := by
  obtain ⟨j,hj,U,hx,aff,cut⟩ := (ample_iff Q a).mp amp x
  obtain ⟨s,hs⟩ := LineExtension.generate (Q.line b) aff x hx
  obtain ⟨m,hm,t,ht,z,hz⟩ := extend_twist Q _ b cut ⟨x,hx⟩ s
  have l := (show atPoint Q (j • a) x from ⟨_,hx,cut⟩).raise hm
  have r : atPoint Q (m • j • a + b) x := by
    refine ⟨_,?_,z,rfl⟩
    apply (generates_restrict le_top x hx z).mp
    change GeneratesNear _ x (LocalFrameMap.res _ _ z)
    rw [hz]
    obtain ⟨V,hv,mem,fr⟩ := hs
    have h : FrameOn _ V (LocalFrameMap.res (Q.rep b) hv s) := by
      intro W w
      rw [LineAtlas.restrict_twice]
      exact fr W w
    refine ⟨V,hv,mem,fun W w => ?_⟩
    have f := product_frame (Q.product _ _) (frame_restrict ht hv) h W w
    rw [(Q.product _ _).natural,LineAtlas.restrict_twice] at f
    exact f
  rw [smul_smul] at l r
  obtain ⟨V,hv,g⟩ := l.nearby
  obtain ⟨W,hw,h⟩ := r.nearby
  exact ⟨m*j,Nat.mul_pos hm hj,V ⊓ W,⟨hv,hw⟩,fun y hy => ⟨g y hy.1,h y hy.2⟩⟩

end
end ACSP.Polarization.Snapper
