import ACSP.ChartRefinement

namespace ACSP.Polarization.Finiteness
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem PointFrames
noncomputable section
set_option maxHeartbeats 1800000
variable {X : Scheme.{0}} {L H : X.Modules} {U V : X.Opens}
    {B : Type} [AddCommGroup B] {Q : PicardSystem X B} {a : B}

structure LineCover (H L : X.Modules) (ι : Type) where
  U : ι → X.Opens
  cover : ∀ x : X, ∃ i, x ∈ U i
  ne : ∀ i, Nonempty (U i)
  affine : ∀ i, IsAffineOpen (U i)
  s : ι → Γ(H,⊤)
  cut : ∀ i, locus H (s i) = U i
  e : ∀ i, Γ(L,U i)
  frame : ∀ i, FrameOn L (U i) (e i)

variable [CompactSpace X] [AlgebraicGeometry.IsIntegral X]

theorem refined_at (amp : ample (Q.rep a)) (l : locallyFreeOne L) (x : X) :
    ∃ (n : ℕ) (_ : 0 < n) (V : X.Opens), x ∈ V ∧ IsAffineOpen V ∧
      cuts Q (n • a) V ∧ ∃ e : Γ(L,V), FrameOn L V e := by
  obtain ⟨j,hj,U,hx,aff,cut⟩ := (ample_iff Q a).mp amp x
  obtain ⟨W,m,e,he⟩ := l x
  obtain ⟨f,le,mem⟩ := aff.exists_basicOpen_le (V := W) ⟨x,m⟩ hx
  obtain ⟨r,hr,c⟩ := basic_cut cut ⟨x,hx⟩ f
  rw [smul_smul] at c
  exact ⟨r*j,Nat.mul_pos hr hj,_,mem,aff.basicOpen f,c,_,frame_restrict he le⟩

theorem line_cover (amp : ample (Q.rep a)) (l : locallyFreeOne L) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (H : X.Modules),
      locallyFreeOne H ∧ Nonempty (LineCover H L ι) := by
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
  exact ⟨J,inferInstance,⟨i⟩,_,Q.line (N • a),⟨{
    U := fun j => U j.val
    cover := full
    ne := fun j => ⟨⟨j.val,m _⟩⟩
    affine := fun j => aff j.val
    s := s
    cut := hs
    e := fun j => e j.val
    frame := fun j => he j.val }⟩⟩

end
end ACSP.Polarization.Finiteness
