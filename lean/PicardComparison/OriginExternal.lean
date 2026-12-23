import ShearSquare
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem Euler
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
open CohomologyEulerCharacteristic
noncomputable section
set_option maxHeartbeats 2200000

variable {k : Type} [Field k] [IsAlgClosed k]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
    [IsProper Y.hom] [AlgebraicGeometry.IsIntegral Y.left]
    {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (P : PicardSystem X.left A) (Q : PicardSystem Y.left B)

    {Z : Over (Spec (CommRingCat.of k))} [GrpObj Z]
    [IsProper Z.hom] [AlgebraicGeometry.IsIntegral Z.left]
    {T : Type} [AddCommGroup T] (R : PicardSystem Z.left T)

theorem chi_external (u : Y ⟶ X) (v : Y ⟶ Z) (sq : IsPullback u.left v.left X.hom Z.hom)
    (a : A) (b : T) (va : ∀ q, Subsingleton (sheafCohomology (P.rep a) (q + 1)))
    (vb : ∀ q, Subsingleton (sheafCohomology (R.rep b) (q + 1))) :
    chi Q (P.pullClass Q u.left a + R.pullClass Q v.left b) = chi P a * chi R b := by
  have := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : X.left.IsSeparated := by
    rw [Scheme.isSeparated_iff,← terminal.comp_from X.hom]
    infer_instance
  have := QuasiCompact.compactSpace_of_compactSpace Z.hom
  have : Z.left.IsSeparated := by
    rw [Scheme.isSeparated_iff,← terminal.comp_from Z.hom]
    infer_instance
  have : Y.left.IsSeparated := by
    rw [Scheme.isSeparated_iff,← terminal.comp_from Y.hom]
    infer_instance
  let L := asLineBundle _ (P.line a)
  let N := asLineBundle _ (R.line b)
  let M := (L.pullback u.left).tensor (N.pullback v.left)
  have h := CompactExternalAcyclicEuler.fieldExternal_euler_of_positive_vanishing_of_compact
    sq L N (fun q => (vanishing_coefficient X.hom _ _).mp (va q))
      (fun q => (vanishing_coefficient Z.hom _ _).mp (vb q))
  rw [Over.w] at h
  unfold chi
  erw [← coherentEuler_iso Y.hom _ (externalIso P R Q u.left v.left a b),
    euler_coefficient (Y := Y) (line_of_bundle M),euler_coefficient (Y := X) (P.line a),
    euler_coefficient (Y := Z) (R.line b)]
  exact h

open Filter Polynomial
variable [CharP k 2]

theorem chi_external_ample (u : Y ⟶ X) (v : Y ⟶ Z) (sq : IsPullback u.left v.left X.hom Z.hom)
    (a : A) (b : T) (ax : ample (P.rep a)) (az : ample (R.rep b))
    (ay : HasAmple Y) (ix : SymmetricIndex X) (iz : SymmetricIndex Z)
    (nx : chi P a ≠ 0) (nz : chi R b ≠ 0) :
    chi Q (P.pullClass Q u.left a + R.pullClass Q v.left b) = chi P a * chi R b := by
  obtain ⟨p,hp⟩ := euler_line (P := P) ⟨_,ax⟩ a 0
  obtain ⟨r,hr⟩ := euler_line (P := R) ⟨_,az⟩ b 0
  obtain ⟨q,hq⟩ := euler_line (P := Q) ay (P.pullClass Q u.left a + R.pullClass Q v.left b) 0
  obtain ⟨m,hm⟩ := eventually_atTop.1 ((index_vanishing P ix a ax nx).and
    (index_vanishing R iz b az nz))
  have eq : q = p * r := by
    apply agree_large m
    intro n hn
    rw [eval_mul,hq,hp,hr,add_zero,add_zero,add_zero,smul_add,← map_nsmul,← map_nsmul,
      chi_external P Q R u v sq _ _ (fun j => (hm n hn).1 (j+1) (by omega))
      (fun j => (hm n hn).2 (j+1) (by omega)),Int.cast_mul]
  have e := congrArg (fun s : Polynomial ℝ => s.eval ((1:ℕ):ℝ)) eq
  simp only [eval_mul,hq,hp,hr,one_smul,add_zero] at e
  exact_mod_cast e

end
end ACSP.Polarization.Snapper
