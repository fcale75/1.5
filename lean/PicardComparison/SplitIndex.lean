import RowProduct
import EulerExternal
import HigherIndex
import DoubleDescent

/-! # Splitting a pair of symmetric classes after a tower of isogenies

For the induction step the isogeny need not preserve a product structure.
We only require that the pulls of the two classes have a common splitting.
-/
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.Index Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem Euler
open FiniteDegree
noncomputable section
set_option maxHeartbeats 3700000
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
local notation "Var" => Over (Spec (CommRingCat.of k))
variable {Y : Over (Spec (CommRingCat.of k))} [GrpObj Y] [IsProper Y.hom] [AlgebraicGeometry.IsIntegral Y.left]
    {B : Type} [AddCommGroup B] {Q : PicardSystem Y.left B} {E : Over (Spec (CommRingCat.of k))}

inductive SplitPair (E Y : Var) [GrpObj Y] {B : Type} [AddCommGroup B]
    (Q : PicardSystem Y.left B) (c j : B) : Prop where
  | product (X Z : Var) [GrpObj X] [GrpObj Z]
      [IsProper X.hom] [IsProper Z.hom]
      [AlgebraicGeometry.IsIntegral X.left] [AlgebraicGeometry.IsIntegral Z.left]
      (px : isPower E X) (pz : isPower E Z)
      (dx : numericalDimension X < numericalDimension Y)
      (dz : numericalDimension Z < numericalDimension Y)
      (u : Y ⟶ X) (v : Y ⟶ Z) (sq : IsPullback u.left v.left X.hom Z.hom)
      (f : Y ⟶ Y) (law : IsogenyTower Y f)
      {A T : Type} [AddCommGroup A] [AddCommGroup T]
      (P : PicardSystem X.left A) (R : PicardSystem Z.left T)
      (a h : A) (b h' : T)
      (aa : ample (P.rep h)) (sa : P.pullClass P (inverseMap X) h = h) (ga : generated P h)
      (ab : ample (R.rep h')) (sb : R.pullClass R (inverseMap Z) h' = h') (gb : generated R h')
      (sy : P.pullClass P (inverseMap X) a = a) (sz : R.pullClass R (inverseMap Z) b = b)
      (ec : Q.pullClass Q f.left c = P.pullClass Q u.left a + R.pullClass Q v.left b)
      (ej : Q.pullClass Q f.left j = P.pullClass Q u.left h + R.pullClass Q v.left h') :
      SplitPair E Y Q c j

theorem SplitPair.index {c j : B} (sp : SplitPair E Y Q c j) (proj : HasAmple Y)
    (scale : ∀ (f : Y ⟶ Y) [IsMonHom f] (a : B),
      chi Q (Q.pullClass Q f.left a) = (FiniteDegree.degree f.left : ℤ) * chi Q a)
    (descent : ∀ (f : Y ⟶ Y), IsogenyTower Y f → ∀ (a : B) (q : ℕ),
      (∀ i, i ≠ q → Subsingleton (sheafCohomology (Q.rep (Q.pullClass Q f.left a)) i)) →
      ∀ i, i ≠ q → Subsingleton (sheafCohomology (Q.rep a) i))
    (ih : ∀ (X : Var) [GrpObj X] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left],
      isPower E X → HasAmple X → numericalDimension X < numericalDimension Y → PairIndex X)
    (p : Polynomial ℝ) (hp : ∀ n : ℕ, p.eval (n:ℝ) = (chi Q (n • j + c) : ℝ))
    (nz : p.eval 0 ≠ 0) (i : ℕ) (ne : i ≠ positiveRoots p) :
    Subsingleton (sheafCohomology (Q.rep c) i) := by
  cases sp with
  | @product X Z _ _ _ _ _ _ px pz dx dz u v sq f law A T _ _ P R a h b h' aa sa ga ab sb gb sy sz ec ej =>
    obtain ⟨_,_,_,_⟩ := law.cover
    obtain ⟨l,hl⟩ := euler_line (P := P) ⟨_,aa⟩ h a
    obtain ⟨r,hr⟩ := euler_line (P := R) ⟨_,ab⟩ h' b
    have eq : Polynomial.C (FiniteDegree.degree f.left : ℝ) * p = l * r := by
      apply external_polynomial P Q R u v sq proj a h b h' aa ab _ _ _ hl hr
      intro n
      rw [Polynomial.eval_mul,Polynomial.eval_C,hp,← Int.cast_natCast,← Int.cast_mul,← scale f,
        map_add,map_nsmul,ej,ec,map_add,map_add,map_nsmul,map_nsmul,nsmul_add,add_add_add_comm]
    obtain ⟨pl,pr,roots⟩ := product_roots p l r _ (degree_pos f.left).ne' nz eq
    have vl := (ih X px ⟨_,aa⟩ dx).index P h aa sa ga a sy l hl pl
    have vr := (ih Z pz ⟨_,ab⟩ dz).index R h' ab sb gb b sz r hr pr
    apply descent f law c (positiveRoots p) _ i ne
    intro j hj
    rw [ec]
    exact concentrated_external P Q R u v sq a b _ _ vl vr j (roots ▸ hj)

end
end ACSP.Polarization.Snapper
#print axioms ACSP.Polarization.Snapper.SplitPair.index
