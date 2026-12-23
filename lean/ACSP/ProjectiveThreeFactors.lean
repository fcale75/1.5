import ACSP.ProjectiveIndexLaws

namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap Index
open ACSP.Arithmetic.HamiltonSplit TateQuotient CurveMap HamiltonCurve PicardSystem
open OddCohomology Projection
noncomputable section
open scoped Classical
variable {k C J : Type} [Field k] [CharP k 2] [IsAlgClosed k] [AddCommGroup C]
    [Fintype J] [DecidableEq J] {m : ℕ} {i : Fin 3 ⊕ Fin m}
    {E Y Z : Over (Spec (CommRingCat.of k))} [GrpObj E] [GrpObj Y] [GrpObj Z]
    {u : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E)}
    {R : PicardSystem E.left C} {O : OriginClass u R} {w : Omega k}
    (h : projectivePowerIndex O w)
    [IsProper Y.hom] [AlgebraicGeometry.IsIntegral Y.left]
    [IsProper Z.hom] [AlgebraicGeometry.IsIntegral Z.left]
set_option maxHeartbeats 3500000
attribute [local instance] ComplementIndex.groupPic ComplementIndex.ringR

open Polarization

omit [IsAlgClosed k] [CharP k 2] [AlgebraicGeometry.IsIntegral Z.left] in
theorem ample_kernel [IsCommMonObj Z] {B : Over (Spec (CommRingCat.of k))} [GrpObj B]
    (r : Z ⟶ B) [IsMonHom r] (s : B ⟶ Z) [IsMonHom s] (split : s ≫ r = 𝟙 B)
    (amp : HasAmple Z) : HasAmple (equalizer r (1 : Z ⟶ B)) := by
  let _ : GrpObj (equalizer r (1 : Z ⟶ B)) := by
    simpa only [pow_one] using PowerKernel.group r 1
  have := kernel_proper r s split
  have cl : IsClosedImmersion (inclusion r).left :=
    (IsClosedImmersion.iff_isProper_and_mono _).mpr ⟨FiniteDegree.proper_map _,inferInstance⟩
  obtain ⟨_,A,ag,P,a,_,u⟩ := amp
  obtain ⟨_,_,⟨Q⟩⟩ := LineHom.picardGroupFunctor.classes (equalizer r (1 : Z ⟶ B)).left
  exact ⟨_,ample_finite_pull P Q (inclusion r).left a ((ample_iff P _).mpr u)⟩

include h in
theorem projectivePowerIndex.other (p : J × Complement i → (Y ⟶ E)) [∀ t, IsMonHom (p t)]
    (prod : IsLimit (Fan.mk (f := fun _ : J × Complement i => E) Y p)) :
    ∃ D : ComplementIndex (I := J) i Y,
      ∀ b, polarMatrix O D.system w (axis p prod) b (D.ρ (D.data.polar b)) := by
  have := SquareZero.comm_of_points (labels u p prod)
  obtain ⟨give,get⟩ := h p prod (Equiv.refl _) Y
  obtain ⟨V,_⟩ := get (give (𝟙 Y) (by change IsFinite (𝟙 Y.left); infer_instance)
    (by change Etale (𝟙 Y.left); infer_instance) (by change Surjective (𝟙 Y.left); infer_instance))
  exact V.complement_entries

include h in
omit [IsAlgClosed k] in
theorem projectivePowerIndex.selected [IsCommMonObj Z] (amp : HasAmple Z)
    (p : J → (Y ⟶ E)) [∀ t, IsMonHom (p t)]
    (prod : IsLimit (Fan.mk (f := fun _ : J => E) Y p))
    {B : Over (Spec (CommRingCat.of k))} [GrpObj B]
    (r : Z ⟶ B) [IsMonHom r] (s : B ⟶ Z) [IsMonHom s] (split : s ≫ r = 𝟙 B) :
    Nonempty (EllipticIndex O w (axis p prod) (equalizer r (1 : Z ⟶ B))) := by
  let _ : GrpObj (equalizer r (1 : Z ⟶ B)) := by
    simpa only [pow_one] using PowerKernel.group r 1
  have := kernel_proper r s split
  have := integral_retract (inclusion r) (first r s split) (inclusion_first r s split)
  exact ⟨((h p prod (Equiv.refl _) (equalizer r (1 : Z ⟶ B))).2 (ample_kernel r s split amp)).choose⟩

include h in
omit [IsAlgClosed k] in
theorem projectivePowerIndex.whole {I A : Type} [Fintype I] [DecidableEq I] [AddCommGroup A]
    (p : J → (Y ⟶ E)) [∀ t, IsMonHom (p t)]
    (prod : IsLimit (Fan.mk (f := fun _ : J => E) Y p))
    (e : J ≃ I) (f : Y ⟶ Z) [IsMonHom f]
    (fin : IsFinite f.left) (et : Etale f.left) (sur : Surjective f.left)
    (P : PicardSystem Z.left A) (S : PicardProducts Z) :
    ∃ V : EllipticIndex O w (fun j => axis p prod (e.symm j)) Z,
      HasDualDegrees p prod e V P S := by
  obtain ⟨give,get⟩ := h p prod e Z
  obtain ⟨V,d⟩ := get (give f fin et sur)
  exact ⟨V,d f fin et sur P S⟩

end
end ACSP.Inversion.ProjectivePair.Cech
