import GeneratedEval
import IteratedBound

/-! # A fixed twist generates every 2-power of a class scaled by two

For E = ([2]^n)_* O, both E and its dual have uniformly bounded regularity.
The projection formula gives the same one-sided bound for E twisted by
L^(2^n). Tensor the generating sections with those of the twisted dual,
then evaluate. This uses no division by the degree, even in characteristic two.
-/
namespace ACSP.PicardDual
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence ModSh
noncomputable section
set_option maxHeartbeats 1600000
variable {X : Scheme.{0}} {H L : X.Line}
variable (f : X ⟶ X) [IsFinite f] [Flat f] [Surjective f]

omit [Flat f] [Surjective f] in
theorem pushed_line (pol : H.Polarized)
    (e : f.picMap (X.pic H) = (4:ℕ) • X.pic H)
    (t : f.picMap (X.pic L) = (2:ℕ) • X.pic L) :
    ∃ d : ℤ, ∀ n : ℕ,
      ((X.𝒪.self.fwd (iterate f n)).twist (L^((2:ℕ)^n))).Regular H d := by
  obtain ⟨b,hb,r⟩ := linear_bound pol L
  refine ⟨b+b,?_⟩
  intro n
  let g := iterate f n
  have := iterate_finite f n
  have pull : (g.lineMap H).Isomorphic (H ^ ((4:ℤ)^n)) := by
    rw [← X.pic_eq, ← Scheme.Hom.picMap_pic,
      ← Nat.cast_ofNat (n := 4) (R := ℤ), ← Nat.cast_pow, zpow_natCast, X.pic_pow]
    exact iterate_pull f e n
  have pullL : (g.lineMap (L^((2:ℕ)^n))).Isomorphic (L^((4:ℕ)^n)) := by
    rw [← X.pic_eq, ← Scheme.Hom.picMap_pic, X.pic_pow, map_nsmul,
      iterate_pull f t n, ← mul_smul, ← mul_pow, X.pic_pow]
    rfl
  have le : b + b * (((4:ℕ)^n):ℤ) ≤ (4:ℤ)^n * (b+b) := by
    push_cast
    have h : 1 ≤ (4:ℤ)^n := one_le_pow₀ (by decide)
    nlinarith [mul_le_mul_of_nonneg_left h hb]
  have reg := (r ((4:ℕ)^n)).fwd g (L^((4:ℕ)^n)).fp.qc pull (by positivity) le
  have iso := (X.𝒪.self.fwdTwist g (L^((2:ℕ)^n))).trans
    (((X.𝒪.self.twistIso pullL).trans (twistSelf _)).fwd g)
  exact reg.of_equiv iso.symm

theorem both_generated (pol : H.Polarized)
    (e : f.picMap (X.pic H) = (4:ℕ) • X.pic H)
    (t : f.picMap (X.pic L) = (2:ℕ) • X.pic L) :
    ∃ K : X.Line, ∀ n : ℕ, (K * L^((2:ℕ)^n)).GloballyGenerated ∧
      (K * (L^((2:ℕ)^n))⁻¹).GloballyGenerated := by
  obtain ⟨b,r⟩ := push_bound f pol e
  obtain ⟨c,_,gen⟩ := pol.regular_generated
  obtain ⟨u,p⟩ := pushed_line f pol e t
  obtain ⟨v,q⟩ := pushed_line f pol e (L := L⁻¹)
    (by rw [X.pic_inv,map_neg,t,smul_neg])
  let a := max u v + c
  refine ⟨H^(b+c) * H^a,?_⟩
  intro n
  have := iterate_surjective f n
  have w := (r n).vb
  have d := gen w.dual.fp (r n).regular_dual (b+c) le_rfl
  have aux (M : X.Line) {j : ℤ} (le : j+c ≤ a)
      (s : ((X.𝒪.self.fwd (iterate f n)).twist M).Regular H j) :
      (H^(b+c) * H^a * M).GloballyGenerated := by
    have g := gen (w.twist M).fp s a le
    have h := g.of_equiv ((X.𝒪.self.fwd (iterate f n)).twistTwist M (H^a))
    rw [mul_assoc]
    exact generated_eval w (nonzero_push _) d h
  rw [← inv_pow]
  exact ⟨aux _ (by dsimp [a]; omega) (p n),aux _ (by dsimp [a]; omega) (q n)⟩

end
end ACSP.PicardDual
#print axioms ACSP.PicardDual.both_generated
