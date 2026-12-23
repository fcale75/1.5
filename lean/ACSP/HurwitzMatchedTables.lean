import ACSP.HurwitzConjugateInflation

/-!
# Generator comparisons required by the three even rank calculations

The smaller field has degree two or four over the binary field.
Its matrices are tested on the expanded basis. To pass to the
coefficient field it suffices to compare the two generators.
There are no rank or fixed-space hypotheses in these tests.
-/
namespace ACSP.Hurwitz.FiniteModel
open Module Words Presentation groupCohomology
noncomputable section
variable {k : Type} [Field k] (V : Rep.{0} k H)

open Machine BaseField BinaryMinor

inductive OtherTable (p : ℕ) (square : Bool) : Prop where
  | basis {L : Type} [Field L] [Algebra F L] [Algebra L k]
      {W : Rep.{0} L H} [Module F W] [IsScalarTower F L W]
      {n r : ℕ} (u : Basis (Fin r) F L) (b : Basis (Fin n) L W) (c : Basis (Fin n) k V)
      (size : count p = n*r) (deg : Formula.degree p = r)
      (formula : OtherFormula (expanded u b) p square) (compat : Extension.Compatible b c)

inductive FirstTable (p : ℕ) (e : V →ₗ[k] k) : Prop where
  | basis {L : Type} [Field L] [Algebra F L] [Algebra L k]
      {W : Rep.{0} L H} [Module F W] [IsScalarTower F L W]
      {n r : ℕ} (u : Basis (Fin r) F L) (b : Basis (Fin n) L W) (c : Basis (Fin n) k V)
      (hn : 0 < n) (size : count p = n*r) (deg : Formula.degree p = r)
      (formula : FullFormula (expanded u b) p) (compat : Extension.Compatible b c)
      (origin : c.coord ⟨0,hn⟩ = e)

theorem other_table {p : ℕ} (hp : p = 3 ∨ p = 5) {square : Bool}
    (h : OtherTable V p square) : AllPrincipal V := by
  cases h with
  | basis u b c size deg formula compat =>
    obtain ⟨rank,_,free⟩ := Extension.other_extension b c u p hp square size deg formula compat
    exact principal_of_rank V c free rank

theorem first_table {p : ℕ} (hp : p = 3 ∨ p = 5) (e : V →ₗ[k] k)
    (h : FirstTable V p e) : finrank k (H1 V) = 1 ∧ Detected V e := by
  cases h with
  | basis u b c hn size deg formula compat origin =>
    obtain ⟨_,_,dim,ker⟩ := Extension.even_extension b c u hn p hp size deg formula compat
    rw [origin] at ker
    exact ⟨dim,detected_of_kernel V e ker⟩


end
end ACSP.Hurwitz.FiniteModel
