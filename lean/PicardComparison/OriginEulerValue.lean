import ACSP.CubicIdentityDivisor
import ACSP.DihedralGenusOne
import ACSP.SnapperIndexInputs
import ACSP.CurveZeroDegree
import CubicDilation

/-! # The Euler number of the divisor of the origin

Use the exact sequence from evaluation at the origin. The Euler number
of the structure sheaf vanishes by homogeneity at n = 0. The quotient
has one section and is flasque.
-/
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem Euler
open FirstPull SectionDivisor FiniteDegree
open Arithmetic.HamiltonSplit TateQuotient CurveMap HamiltonCurve
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000
attribute [local instance] hasExtForEuler
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X]
    [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
    {A : Type} [AddCommGroup A] (P : PicardSystem X.left A)
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

omit [CharP k 2] in
theorem point_not_dominant (dim : numericalDimension X = 1) :
    ¬ IsDominant (identityPoint X) := by
  intro dom
  have eq : 𝟙 X = (1 : X ⟶ X) := by
    apply Over.OverMorphism.ext
    apply ext_of_isDominant_of_isSeparated X.hom
      ((Over.w (𝟙 X)).trans (Over.w (1 : X ⟶ X)).symm) (identityPoint X)
    have h : (1 : pt ⟶ X) ≫ 𝟙 X = (1 : pt ⟶ X) ≫ (1 : X ⟶ X) := by
      rw [Category.comp_id,comp_one]
    exact congrArg Over.Hom.left h
  have h := CurveDegree.zero_degree dim
  rw [← eq,Over.id_left,degree_iso] at h
  exact one_ne_zero h

omit [CharP k 2] [IsAlgClosed k] [GrpObj X] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left] in
theorem point_value {z : Spec (CommRingCat.of k) ⟶ X.left} (rat : z ≫ X.hom = 𝟙 _) :
    coherentEuler X.hom 1 ((Scheme.Modules.pushforward z).obj (P.fiberZero z)) = 1 := by
  let M := (Scheme.Modules.pushforward z).obj (P.fiberZero z)
  have : TopCat.Sheaf.IsFlasque ((additiveSheaf X.left).obj M) := PointImage.flasque z (P.fiberZero z)
  have h : Subsingleton (sheafGroup X.hom M 1) :=
    (wholeObject X.left).acyclic ((additiveSheaf X.left).obj M) 0
  have e := ((P.atPoint rat).trans (sectionsEquiv X.hom M)).finrank_eq
  rw [Module.finrank_self] at e
  change coherentEuler X.hom 1 M = 1
  rw [coherentEuler,Finset.sum_range_succ,Finset.sum_range_one,dimension,dimension,
    e.symm,Module.finrank_zero_of_subsingleton]
  norm_num

omit [CharP k 2] in
theorem euler_of_cut (dim : numericalDimension X = 1) (fin : lineFinite X)
    (hom : homogeneous P) (a : A) {s : Γ(P.rep a,⊤)}
    (cut : CutsOut (L := P.rep a) s (identityPoint X)) : chi P a = 1 := by
  let e : functions X.left ≅ P.vanishing (identityPoint_over X) a :=
    kernelIso cut (P.fiberFrame (identityPoint_over X) a) (P.line a) (point_not_dominant dim)
  have free : locallyFreeOne (functions X.left) :=
    fun _ => ⟨⊤,trivial,_,functions_frame _⟩
  obtain ⟨b,⟨i⟩⟩ := P.onto _ free
  have hb := P.zero_of_frame (frame_iso i (functions_frame ⊤))
  subst b
  have z := hom 0 0
  rw [zero_smul,Nat.cast_zero,dim,pow_one,mul_zero] at z
  have ker : locallyFreeOne (P.vanishing (identityPoint_over X) a) :=
    fun _ => ⟨⊤,trivial,_,frame_iso e (functions_frame ⊤)⟩
  have w := additive (PointImage.short (P.evaluate (identityPoint_over X) a))
    (bounded_of_finite fin ker) (bounded_of_finite fin (P.line a))
  change coherentEuler X.hom (numericalDimension X) (P.vanishing (identityPoint_over X) a) +
    coherentEuler X.hom (numericalDimension X)
      ((Scheme.Modules.pushforward (identityPoint X)).obj (P.fiberZero (identityPoint X))) = chi P a at w
  unfold chi at z
  rw [← coherentEuler_iso X.hom _ e,coherentEuler_iso X.hom _ i,z,zero_add,dim,
    point_value P (identityPoint_over X)] at w
  exact w.symm

variable {P} {u : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)}
    {S : PicardProducts X}

theorem origin_value (O : OriginClass u P) (D : DualVariety P S) (idx : SymmetricIndex X)
    (dim : numericalDimension X = 1) (am : ample (P.rep O.base))
    (charts : curveCharts u P.rep O.base) : chi P O.base = 1 := by
  have dg : threeDegree X := by
    unfold threeDegree
    rw [dim,pow_one,odd_cubic u 3 (by decide)]
  have hom := index_homogeneous D idx dg _ am
  obtain ⟨s,cut⟩ := chart_divisor O S charts
  exact euler_of_cut P dim (Finiteness.line_finite X am) hom _ cut

end
end ACSP.Polarization.Snapper
#print axioms ACSP.Polarization.Snapper.origin_value
