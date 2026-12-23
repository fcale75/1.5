import ACSP.ThetaPolarMultiple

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
variable [CharP k 2] [IsAlgClosed k] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
variable [IsProper Y.hom] [AlgebraicGeometry.IsIntegral Y.left]

open Inversion.Index OddCohomology

variable {W : Over (Spec (CommRingCat.of k))}

include D in
theorem DualVariety.separate_odd [IsCommMonObj X]
    (a : A) (pr : (invariants k).principal (X := X) (P.rep a))
    (sym : P.pullClass P (inverseMap X) a = a)
    (p : X ⟶ Y) [IsMonHom p] (g : Y ⟶ X) [IsMonHom g]
    (n : ℕ) (pg : p ≫ g = (𝟙 X)^n) (gp : g ≫ p = (𝟙 Y)^n)
    (x : W ⟶ Y) (fixed : x^n = x)
    (kill : x ≫ E.polar (P.pullClass Q g.left a) = 1) : x = 1 := by
  have eq : (x ≫ g) ≫ p = x := by
    rw [Category.assoc,gp,comp_pow,Category.comp_id,fixed]
  have sq : (x ≫ g)^(n^2) = x ≫ g := by
    rw [pow_two,pow_mul,← pow_comp,fixed,← pow_comp,fixed]
  let b := P.pullClass Q g.left a
  have h : (x ≫ g) ≫ D.polar (Q.pullClass P p.left b) = 1 := by
    rw [D.polar_pull E,← Category.assoc,eq,← Category.assoc]
    change (x ≫ E.polar (P.pullClass Q g.left a)) ≫ _ = _
    rw [kill,one_comp]
  have hb : Q.pullClass P p.left b = n^2 • a := by
    unfold b
    rw [← P.pull_comp Q P,← Over.comp_left,pg]
    exact DualVariety.pull_symmetric_multiple (S := S) a sym n
  rw [hb,D.polar_multiple,← Category.assoc,comp_pow,Category.comp_id,sq] at h
  have := D.principal_iso a pr
  have gzero : x ≫ g = 1 := (cancel_mono (D.polar a)).mp (h.trans (one_comp _).symm)
  exact eq.symm.trans (by rw [gzero,one_comp])

end
end ACSP.Polarization
