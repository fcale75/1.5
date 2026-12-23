import ACSP.SnapperTwoPowers
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Inversion.ProjectivePair.Cech
noncomputable section
set_option maxHeartbeats 1600000
variable {X : Scheme.{0}} {M N L : X.Modules}

open LocalFrameMap PicardSystem PointFrames
variable {B : Type} [AddCommGroup B] {U V : X.Opens}


theorem atPoint.local_section {Q : PicardSystem X B} {a : B} {x : X}
    (h : atPoint Q a x) : ∃ s : Γ(Q.rep a,⊤), GeneratesNear (Q.rep a) x s := by
  obtain ⟨_,m,s,rfl⟩ := h
  exact ⟨s,m⟩

theorem pad {Q : PicardSystem X B} {a b : B} {x : X}
    (ha : atPoint Q a x) (hb : atPoint Q (a + b) x) (m : ℕ) (hm : 0 < m) :
    atPoint Q (m • a + b) x := by
  induction m,hm using Nat.le_induction with
  | base => simpa only [show Nat.succ 0 = 1 from rfl,one_smul] using hb
  | succ m _ ih => rw [succ_nsmul,add_right_comm]; exact ih.add ha

theorem generate_twist [CompactSpace X] [AlgebraicGeometry.IsIntegral X]
    (Q : PicardSystem X B) (a b : B) (amp : ample (Q.rep a)) :
    ∃ m : ℕ, 0 < m ∧ generated Q (m • a) ∧ generated Q (m • a + b) := by
  classical
  choose n pos v mem good using local_pair Q a b amp
  obtain ⟨J,cov⟩ := isCompact_univ.elim_finite_subcover (fun i => (v i : Set X))
    (fun i => (v i).isOpen) (fun i _ => Set.mem_iUnion.mpr ⟨i,mem i⟩)
  let m := ∏ j ∈ J, n j
  have pts (x : X) : atPoint Q (m • a) x ∧ atPoint Q (m • a + b) x := by
    obtain ⟨i,hi,h⟩ := Set.mem_iUnion₂.mp (cov (Set.mem_univ x))
    have e : m = (∏ j ∈ J.erase i, n j) * n i := (Finset.prod_erase_mul J n hi).symm
    have p : 0 < ∏ j ∈ J.erase i, n j := Finset.prod_pos fun j _ => pos j
    obtain ⟨l,r⟩ := good i x h
    rw [e,mul_smul]
    exact ⟨l.raise p,pad l r _ p⟩
  exact ⟨m,Finset.prod_pos fun i _ => pos i,fun x => (pts x).1.local_section,
    fun x => (pts x).2.local_section⟩

end
end ACSP.Polarization.Snapper
