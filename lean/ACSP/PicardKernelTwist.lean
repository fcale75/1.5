import ACSP.PicardKernelFrame
import ACSP.PolarPicardKernel
import ACSP.LineTensorTransport

/-! # Translation by a scheme kernel point changes a line by a base twist -/
namespace ACSP.Inversion.ProjectivePair.Cech.PicardSystem
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap
noncomputable section
variable {k A B : Type} [Field k] [AddCommGroup A] [AddCommGroup B]
    {X Y Z : Over (Spec (CommRingCat.of k))}
    (H : Poincare X) (P : PicardSystem X.left A) (Q : PicardSystem (X ⨯ X).left B)
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
local notation "p" => (prod.fst : X ⨯ X ⟶ X)
local notation "q" => (prod.snd : X ⨯ X ⟶ X)
local notation "incl" y => prod.lift (𝟙 X) (toBase X ≫ y)
set_option maxHeartbeats 2500000

theorem pull_compare (r : Z ⟶ X ⨯ X) (s : X ⨯ X ⟶ X) (t : Z ⟶ X)
    (e : r ≫ s = t) (a : A) : Nonempty
      ((Scheme.Modules.pullback t.left).obj (P.rep a) ≅
       (Scheme.Modules.pullback r.left).obj (Q.rep (P.pullClass Q s.left a))) := by
  rw [← e,Over.comp_left]
  exact ⟨(Scheme.Modules.pullbackComp r.left s.left).symm.app _ ≪≫
    (Scheme.Modules.pullback r.left).mapIso (P.comparison Q s.left a)⟩

variable [GrpObj X] [GrpObj Y] (φ : X ⟶ Y) [IsMonHom φ] (j : Y ⟶ H.parameter)
    (a : A) (h : Classifies H.bundle P Q (translationFamily P Q a) (φ ≫ j))
open ACSP.TwoLines.FiniteKernel

include h in
theorem kernel_twist {R : Type} [CommRing R] [Algebra k R]
    (u : Z ⟶ X) (v : Z ⟶ base k R) (x : base k R ⟶ X) (hx : x ≫ φ = 1) :
    BaseTwist v.left ((Scheme.Modules.pullback u.left).obj (P.rep a))
      ((Scheme.Modules.pullback (u * (v ≫ x)).left).obj (P.rep a)) := by
  obtain ⟨d,⟨i⟩⟩ := h
  let t := v ≫ x
  let r := prod.lift u t
  let b := P.pullClass Q (p).left a
  let c := P.pullClass Q (q).left d
  let l := P.pullClass Q (p * q).left a
  have ht : t ≫ φ = 1 := by unfold t; rw [Category.assoc,hx,comp_one]
  obtain ⟨_,fr⟩ := normalized_frame H P Q φ j a d i u t ht
  have eq : b + c + (translationFamily P Q a - c) = l := by
    change b + c + (l - b - c) = l
    abel
  have T := (Q.add r.left (b + c) (translationFamily P Q a - c)).some
  rw [eq] at T
  have e := (T.atFrame fr).global
  obtain ⟨i₁⟩ := pull_compare P Q r p u (prod.lift_fst _ _) a
  obtain ⟨i₂⟩ := pull_compare P Q r q t (prod.lift_snd _ _) d
  have m : r ≫ (p * q) = u * t := by rw [comp_mul]; simp [r]
  obtain ⟨i₃⟩ := pull_compare P Q r (p * q) _ m a
  refine ⟨(Scheme.Modules.pullback x.left).obj (P.rep d),?_,
    ⟨(Q.add r.left b c).some.transport i₁ ((Scheme.Modules.pullbackComp v.left x.left).app _ ≪≫ i₂)
      (e ≪≫ i₃.symm)⟩⟩
  intro y
  obtain ⟨U,hy,_,s⟩ := P.line d (x.left y)
  exact ⟨x.left ⁻¹ᵁ U,hy,_,inverseImage_frame x.left s⟩

end
end ACSP.Inversion.ProjectivePair.Cech.PicardSystem
