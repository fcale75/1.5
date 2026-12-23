import ACSP.MixedPolarFamily
import ACSP.DualPullHom

/-! # Transposing a family and detecting finiteness through its classifying map -/
namespace ACSP.Polarization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open Arithmetic.HamiltonSplit TateQuotient CurveMap FiniteDegree
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000
variable {k : Type} [Field k] {X Y : Over (Spec (CommRingCat.of k))}
    [GrpObj X] [GrpObj Y] {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {P : PicardSystem X.left A} {Q : PicardSystem Y.left B}
    {S : PicardProducts X} {T : PicardProducts Y}
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
attribute [local instance] DualVariety.grp DualVariety.proper DualVariety.integral
  DualVariety.groupW PicardProducts.c PicardProducts.a
variable (D : DualVariety P S) (E : DualVariety Q T)
variable {Z : Over (Spec (CommRingCat.of k))} {C M N : Type}
    [AddCommGroup C] [AddCommGroup M] [AddCommGroup N]
    (R : PicardSystem Z.left C)
    (U : PicardSystem (X ⨯ Z).left M) (V : PicardSystem (Y ⨯ Z).left N)


theorem DualVariety.universal_class {N : Type} [AddCommGroup N]
    (V : PicardSystem (Y ⨯ E.B).left N) :
    ∃ v : N, ∀ y : pt ⟶ E.B, V.pullClass Q (row Y y).left v = E.cl y := by
  obtain ⟨j,_,hj⟩ := E.closed
  let b := prod.map (𝟙 Y) j
  obtain ⟨v,⟨i⟩⟩ := V.onto _ (pullback_line_class b.left T.universal.line)
  refine ⟨v,?_⟩
  intro y
  obtain ⟨w,rfl⟩ := E.points.surjective y
  have eq : row Y (E.points w) ≫ b = prod.lift (𝟙 Y) (toBase Y ≫ E.points w ≫ j) := by
    apply prod.hom_ext <;> simp [b,row]
  apply (V.pull_iff Q _ _ _).mpr
  let t := row Y (E.points w)
  refine ⟨(Scheme.Modules.pullback t.left).mapIso i.symm ≪≫
    (Scheme.Modules.pullbackComp t.left b.left).app _ ≪≫ ?_⟩
  unfold t
  rw [← Over.comp_left,eq]
  exact (hj w.toAdd).some ≪≫ eqToIso (congrArg Q.rep (E.cl_point w.toAdd).symm)

variable [GrpObj Z] {R : PicardSystem Z.left C} {W : PicardProducts Z}
    (F : DualVariety R W)
    [IsAlgClosed k] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
    [IsProper Y.hom] [IsProper Z.hom] [AlgebraicGeometry.IsIntegral Z.left]

omit [GrpObj X] in
theorem finite_from_columns (f : X ⟶ Y) (h : X ⟶ F.B) [IsFinite h.left]
    (v : N) (matchCols : ∀ x : pt ⟶ X, F.cl (x ≫ h) =
      V.pullClass R (column Z (x ≫ f)).left v - V.pullClass R (column Z (1 : pt ⟶ Y)).left v) :
    IsFinite f.left := by
  obtain ⟨J,ag,⟨L⟩⟩ := LineHom.picardGroupFunctor.classes (Z ⨯ Y).left
  obtain ⟨i,cl,hi⟩ := F.closed
  let swap : Z ⨯ Y ⟶ Y ⨯ Z := prod.lift prod.snd prod.fst
  let v₀ := V.pullClass R (column Z (1 : pt ⟶ Y)).left v
  let a := V.pullClass L swap.left v - R.pullClass L (prod.fst : Z ⨯ Y ⟶ Z).left v₀
  obtain ⟨I,ci,⟨Q⟩⟩ := LineHom.picardGroupFunctor.classes Y.left
  obtain ⟨ψ,hψ,_⟩ := W.universal.universal Q L a
  have := W.universal.sep
  have := W.universal.lft
  have eq : f ≫ ψ = h ≫ i := by
    apply Rigidity.ext_on_points isOpen_univ dense_univ
    intro x _
    rw [← Category.assoc,← Category.assoc x h]
    apply hψ.value_over R W.double
    have e : row Z (x ≫ f) ≫ swap = column Z (x ≫ f) := by
      apply prod.hom_ext <;> simp [row,swap,column]
    have r : L.pullClass R (row Z (x ≫ f)).left a = F.cl (x ≫ h) := by
      unfold a
      rw [map_sub,← V.pull_comp L R,← R.pull_comp L R,← Over.comp_left,← Over.comp_left,e,
        row,prod.lift_fst,Over.id_left,R.pull_id,matchCols]
    change Nonempty (_ ≅ R.rep (L.pullClass R (row Z (x ≫ f)).left a))
    rw [r]
    obtain ⟨w,hw⟩ := F.points.surjective (x ≫ h)
    rw [← hw]
    exact ⟨(hi w.toAdd).some ≪≫ eqToIso (congrArg R.rep (F.cl_point w.toAdd).symm)⟩
  have : IsFinite (f.left ≫ ψ.left) := by rw [← Over.comp_left,eq,Over.comp_left]; infer_instance
  have : IsSeparated ψ.left := by
    have : IsSeparated (ψ.left ≫ W.universal.parameter.hom) := by rw [Over.w]; infer_instance
    exact IsSeparated.of_comp _ W.universal.parameter.hom
  exact IsFinite.of_comp f.left ψ.left

end
end ACSP.Polarization
