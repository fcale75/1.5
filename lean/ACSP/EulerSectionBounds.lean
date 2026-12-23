import ACSP.EulerLargeTwist
import ACSP.EulerPolynomialScale

namespace ACSP.Polarization.Euler
open AlgebraicGeometry CategoryTheory Filter
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem FiniteDegree
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
variable {k : Type} [Field k] {X Y : Over (Spec (CommRingCat.of k))}
    [GrpObj X] [GrpObj Y] {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (P : PicardSystem X.left A) (Q : PicardSystem Y.left B)
    [CharP k 2] [IsAlgClosed k] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
    [IsProper Y.hom] [AlgebraicGeometry.IsIntegral Y.left]

/-- Compare sections upstairs and downstairs, allowing a fixed shift in
each direction. The inequalities need only hold for powers of one bundle. -/
def sectionBounds (a : A) (b : B) (d : ℕ) : Prop :=
  ∃ l r : ℕ, (∀ n : ℕ, d * sections Q (n • b) ≤ sections P ((n+l) • a)) ∧
    (∀ n : ℕ, sections P (n • a) ≤ d * sections Q ((n+r) • b))

variable (cx : ClassicalCohomology X) (cy : ClassicalCohomology Y)
    (u : B →+ A) (h : B) (amp : ample (Q.rep h)) (pull : ample (P.rep (u h)))
    (c : ℤ) (square : ∀ b, chi P (u b)^2 = c * chi Q b ^ 2)

omit [GrpObj X] [GrpObj Y] [CharP k 2] [IsAlgClosed k] [IsProper X.hom]
    [AlgebraicGeometry.IsIntegral X.left] [IsProper Y.hom] [AlgebraicGeometry.IsIntegral Y.left] in
include square in
theorem polynomial_square (b : B) {p q : Polynomial ℝ}
    (hp : represents P (u h) (u b) p) (hq : represents Q h b q) (n : ℕ) :
    p.eval (n:ℝ) ^ 2 = (c:ℝ) * q.eval (n:ℝ) ^ 2 := by
  rw [hp n,hq n,← map_nsmul,← map_add]
  exact_mod_cast square (n • h + b)

include cx cy square amp pull in
theorem determine_constant (d : ℕ) (bounds : sectionBounds P Q (u h) h d)
    (nonzero : ∃ n : ℕ, chi P (n • u h) ≠ 0) : c = (d:ℤ)^2 := by
  obtain ⟨p,hp⟩ := cx.polynomial P (u h) pull (u 0)
  obtain ⟨q,hq⟩ := cy.polynomial Q h amp 0
  have sq := polynomial_square P Q u h c square 0 hp hq
  obtain ⟨n,hn⟩ := nonzero
  have ne : p.eval (n:ℝ) ≠ 0 := by
    rw [hp n,map_zero,add_zero,Ne,Int.cast_eq_zero]
    exact hn
  have pn : p ≠ 0 := by rintro rfl; simp at ne
  have qn : q ≠ 0 := by
    rintro rfl
    have t := sq n
    simp [ne] at t
  have pu := large_sections cx pull hp pn
  have qv := large_sections cy amp hq qn
  simp only [map_zero,add_zero] at pu qv
  obtain ⟨l,r,lo,hi⟩ := bounds
  suffices (c:ℝ) = (d:ℝ)^2 by exact_mod_cast this
  apply square_constant qn sq l r
  · filter_upwards [qv,(tendsto_add_atTop_nat l).eventually pu] with t e f
    rw [e,f]
    exact ⟨by positivity,by exact_mod_cast lo t⟩
  · filter_upwards [pu,(tendsto_add_atTop_nat r).eventually qv] with t e f
    rw [e,f]
    exact ⟨by positivity,by exact_mod_cast hi t⟩

include cx cy square amp pull in
theorem scale_of_sections (d : ℕ) (bounds : sectionBounds P Q (u h) h d)
    (nonzero : ∃ n : ℕ, chi P (n • u h) ≠ 0) (b : B) :
    chi P (u b) = d * chi Q b := by
  have e := determine_constant P Q cx cy u h amp pull c square d bounds nonzero
  obtain ⟨p,hp⟩ := cx.polynomial P (u h) pull (u b)
  obtain ⟨q,hq⟩ := cy.polynomial Q h amp b
  have sq := polynomial_square P Q u h c square b hp hq
  rw [e,Int.cast_pow,Int.cast_natCast] at sq
  have z := scale_at_zero (Nat.cast_nonneg d) sq (large_nonnegative cx pull hp)
    (large_nonnegative cy amp hq)
  have pn := hp 0
  have qn := hq 0
  simp only [Nat.cast_zero,zero_smul,zero_add] at pn qn
  rw [pn,qn] at z
  exact_mod_cast z

end
end ACSP.Polarization.Euler
