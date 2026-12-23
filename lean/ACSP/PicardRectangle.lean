import ACSP.DualVarietyPoints

/-! # Comparing two families on a product via their restrictions -/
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
variable {Z : Over (Spec (CommRingCat.of k))} {C M N : Type}
    [AddCommGroup C] [AddCommGroup M] [AddCommGroup N]
    (R : PicardSystem Z.left C)
    (U : PicardSystem (X ⨯ Z).left M) (V : PicardSystem (Y ⨯ Z).left N)

def row (X : Over (Spec (CommRingCat.of k))) (z : pt ⟶ Z) : X ⟶ X ⨯ Z :=
  prod.lift (𝟙 X) (toBase X ≫ z)

def column (Z : Over (Spec (CommRingCat.of k))) (x : pt ⟶ X) : Z ⟶ X ⨯ Z :=
  prod.lift (toBase Z ≫ x) (𝟙 Z)

omit [GrpObj X] [GrpObj Y] in
theorem change_row (P : PicardSystem X.left A) (Q : PicardSystem Y.left B)
    (f : X ⟶ Y) (v : N) (z : pt ⟶ Z) :
    U.pullClass P (row X z).left (V.pullClass U (prod.map f (𝟙 Z)).left v) =
      Q.pullClass P f.left (V.pullClass Q (row Y z).left v) := by
  rw [← V.pull_comp U P,← V.pull_comp Q P,← Over.comp_left,← Over.comp_left]
  have eq : row X z ≫ prod.map f (𝟙 Z) = f ≫ row Y z := by
    apply prod.hom_ext <;> simp [row,← Category.assoc,comp_toBase]
  rw [eq]

omit [GrpObj X] [GrpObj Y] in
theorem change_column (f : X ⟶ Y) (v : N) (x : pt ⟶ X) :
    U.pullClass R (column Z x).left (V.pullClass U (prod.map f (𝟙 Z)).left v) =
      V.pullClass R (column Z (x ≫ f)).left v := by
  rw [← V.pull_comp U R,← Over.comp_left]
  have eq : column Z x ≫ prod.map f (𝟙 Z) = column Z (x ≫ f) := by
    apply prod.hom_ext <;> simp [column]
  rw [eq]

variable [IsAlgClosed k] [IsProper Z.hom] [IsReduced Z.left]

omit [GrpObj X] in
theorem column_difference (H : Poincare X) (P : PicardSystem X.left A)
    (a b : M) (h : ∀ z : pt ⟶ Z, U.pullClass P (row X z).left a =
        U.pullClass P (row X z).left b) (x y : pt ⟶ X) :
    U.pullClass R (column Z x).left a - U.pullClass R (column Z y).left a =
      U.pullClass R (column Z x).left b - U.pullClass R (column Z y).left b := by
  obtain ⟨f,hf,_⟩ := H.universal R U (a-b)
  obtain ⟨g,hg,_⟩ := H.universal R U 0
  have := H.sep
  have := H.lft
  have eq : f = g := by
    apply Rigidity.ext_on_points isOpen_univ dense_univ
    intro z _
    let d := toBase Z ≫ z
    have e : prod.map (𝟙 X) d = (prod.fst : X ⨯ Z ⟶ X) ≫ row X z := by
      apply prod.hom_ext <;> simp [d,row,← Category.assoc,comp_toBase]
    have u := hf.change_base R U d
    have v := hg.change_base R U d
    rw [e,Over.comp_left,U.pull_comp P U,map_sub,h,sub_self,map_zero] at u
    rw [map_zero] at v
    have same := (H.universal R U 0).unique u v
    have ptid : z ≫ toBase Z = 𝟙 pt := (comp_toBase z).trans (by ext1; rfl)
    simpa only [d,← Category.assoc,ptid,Category.id_comp] using congrArg (fun m => z ≫ m) same
  rw [eq] at hf
  obtain ⟨t,ht⟩ := hf.vertical hg
  have val (u : pt ⟶ X) :
      U.pullClass R (column Z u).left a - U.pullClass R (column Z u).left b = t := by
    rw [← map_sub,ht,← R.pull_comp U R,← Over.comp_left,column,prod.lift_snd,Over.id_left,R.pull_id]
  rw [sub_eq_iff_eq_add.mp (val x),sub_eq_iff_eq_add.mp (val y)]
  abel

end
end ACSP.Polarization
