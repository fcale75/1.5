import ACSP.ChartFiniteComplex

/-! # A twist on an affine cover, in generic coordinates -/
namespace ACSP.Polarization.Finiteness
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem PointFrames
noncomputable section
set_option maxHeartbeats 2000000
variable {X : Scheme.{0}} {L H N : X.Modules} {U : X.Opens}
    [AlgebraicGeometry.IsIntegral X] {ι : Type} {W : ι → X.Opens}

namespace Generic
variable (A : LineAtlas H W) (B : LineAtlas L W) (T : TensorPairing H L N)
    (o : ι) [Nonempty (W o)]

def paired : LineAtlas N W :=
  ⟨fun i => T.mul _ (A.e i) (B.e i),fun i => product_frame T (A.basis i) (B.basis i)⟩

omit [Nonempty (W o)] [AlgebraicGeometry.IsIntegral X] in
theorem pair_coord {V : X.Opens} (h : V ≤ W o) (x : Γ(H,V)) (y : Γ(L,V)) :
    (paired A B T).coord h (T.mul _ x y) = A.coord h x * B.coord h y := by
  obtain ⟨a,rfl⟩ := (A.basis o V h).2 x
  obtain ⟨b,rfl⟩ := (B.basis o V h).2 y
  change (paired A B T).coord h (T.mul V (a • LocalFrameMap.res H h (A.e o)) (b • LocalFrameMap.res L h (B.e o))) = A.coord h (a • A.vector h) * B.coord h (b • B.vector h)
  rw [A.read_smul,B.read_smul,map_smul (T.mul V),LinearMap.smul_apply,map_smul (T.mul V _),smul_smul,T.natural]
  exact (paired A B T).read_smul h _

theorem read_pair [Nonempty U] (x : Γ(H,U)) (y : Γ(L,U)) :
    read (paired A B T) o U (T.mul _ x y) = read A o U x * read B o U y := by
  unfold read
  rw [← T.natural,pair_coord,map_mul]

theorem read_reference : read A o (W o) (A.e o) = 1 := by
  unfold read
  have h : A.coord (i := o) (inf_le_right : W o ⊓ W o ≤ W o)
      (LocalFrameMap.res H inf_le_left (A.e o)) = 1 := by
    simpa only [one_smul,LineAtlas.vector] using A.read_smul (i := o) (inf_le_right : W o ⊓ W o ≤ W o) 1
  rw [h,map_one]

end Generic

namespace LineCover
variable (D : LineCover H L ι) (o : ι) (T : TensorPairing H L N)
attribute [local instance] LineCover.ne patch_ne

def raise : LineCover H N ι where
  U := D.U
  cover := D.cover
  ne := D.ne
  affine := D.affine
  s := D.s
  cut := D.cut
  e := (Generic.paired D.sections D.frames T).e
  frame := (Generic.paired D.sections D.frames T).basis

variable {k : Type} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
    [Algebra k X.functionField]
    (hk : ∀ c : k, algebraMap k X.functionField c = (fieldMap p) c)

theorem raised_chart {J : Finset ι} {i : ι} (hi : i ∈ J) (x : X.functionField) :
    x ∈ (D.raise T).diagram o hk J ↔ ∃ y ∈ D.diagram o hk J, D.u o i * y = x := by
  let U := patch D.U J
  have h := patch_le D.U hi
  let s := LocalFrameMap.res H h (D.sections.e i)
  have fr : FrameOn H U s := frame_restrict (D.sections.basis i) h
  have e (y : Γ(L,U)) : Generic.read (D.raise T).frames o U (T.mul U s y) =
      D.u o i * Generic.read D.frames o U y := by
    exact (Generic.read_pair D.sections D.frames T o s y).trans
      (congrArg (· * Generic.read D.frames o U y) (Generic.restrict D.sections o h _))
  constructor
  · rintro ⟨z,rfl⟩
    have sur : Function.Surjective (T.mul U s) := by
      have gen := (D.raise T).frame i U h
      intro w
      obtain ⟨b,hb⟩ := gen.2 w
      refine ⟨b • LocalFrameMap.res L h (D.e i),?_⟩
      unfold s
      rw [map_smul,T.natural]
      exact hb
    obtain ⟨w,rfl⟩ := sur z
    exact ⟨_,⟨w,rfl⟩,(e w).symm⟩
  · rintro ⟨_,⟨y,rfl⟩,rfl⟩
    exact ⟨T.mul U s y,e y⟩

end LineCover
end
end ACSP.Polarization.Finiteness
