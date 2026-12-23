import ACSP.LineCohomologyFinite

/-! # Choose one common degree for the cover and trivialize all residue classes -/
namespace ACSP.Polarization.Finiteness
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem PointFrames
noncomputable section
set_option maxHeartbeats 1800000
variable {X : Scheme.{0}} {L H : X.Modules} {U V : X.Opens}
    {B : Type} [AddCommGroup B] {Q : PicardSystem X B} {a : B}

variable [CompactSpace X] [AlgebraicGeometry.IsIntegral X]

theorem uniform_line_cover (amp : ample (Q.rep a)) (l : locallyFreeOne L) :
    ∃ (N : ℕ) (_ : 0 < N) (ι : Type) (_ : Fintype ι) (_ : Nonempty ι),
      Nonempty (LineCover (Q.rep (N • a)) L ι) := by
  classical
  choose n hn U m aff cut e he using refined_at amp l
  obtain ⟨J,cov⟩ := isCompact_univ.elim_finite_subcover (fun i => (U i : Set X))
    (fun i => (U i).isOpen) (fun i _ => Set.mem_iUnion.mpr ⟨i,m i⟩)
  have full (x : X) : ∃ i : J, x ∈ U i.val := by
    obtain ⟨i,hi,mem⟩ := Set.mem_iUnion₂.mp (cov (Set.mem_univ x))
    exact ⟨⟨i,hi⟩,mem⟩
  let N := ∏ j ∈ J, n j
  have uniform (i : J) : cuts Q (N • a) (U i.val) := by
    unfold N
    rw [← Finset.prod_erase_mul _ n i.property,mul_smul]
    exact (cut i.val).power (Finset.prod_pos fun j _ => hn j)
  unfold cuts at uniform
  choose s hs using uniform
  obtain ⟨i,_⟩ := full (genericPoint X)
  exact ⟨N,Finset.prod_pos (fun j _ => hn j),J,inferInstance,⟨i⟩,⟨{
    U := fun j => U j.val
    cover := full
    ne := fun j => ⟨⟨j.val,m _⟩⟩
    affine := fun j => aff j.val
    s := s
    cut := hs
    e := fun j => e j.val
    frame := fun j => he j.val }⟩⟩

omit [CompactSpace X] [AlgebraicGeometry.IsIntegral X] in
theorem cover_power {ι : Type} (D : LineCover H (Q.rep a) ι) (r : ℕ) (pos : 0 < r) :
    Nonempty (LineCover H (Q.rep (r • a)) ι) := by
  have step (m : ℕ) (i : ι) :
      ∃ s : Γ(Q.rep ((m+1) • a), D.U i), FrameOn (Q.rep ((m+1) • a)) (D.U i) s := by
    induction m with
    | zero =>
      rw [Nat.zero_add,one_smul]
      exact ⟨_,D.frame i⟩
    | succ m ih =>
      obtain ⟨s,hs⟩ := ih
      rw [succ_nsmul]
      exact ⟨_,product_frame (Q.product ((m+1) • a) a) hs (D.frame i)⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  choose e he using step m
  exact ⟨⟨D.U,D.cover,D.ne,D.affine,D.s,D.cut,e,he⟩⟩

end
end ACSP.Polarization.Finiteness
