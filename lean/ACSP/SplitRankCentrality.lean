import ACSP.HyperbolicTorus

/-! # Verifying split rank at the two places in the centrality theorem -/
namespace ACSP.Arithmetic.FiniteIsometries
open Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section
variable {F D I : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] [Fintype I] [DecidableEq I]
    (B : QuaternionModel F D) (d : I → Fˣ) (σ : F →+* ℝ)

def PositiveRank {K : Type} [Field K] (s : F →+* K) : Prop :=
  Nonempty (ScalarPoints.SplitLine (s B.a) (s B.b) (localDiagonal d s))

omit [NumberField F] [DecidableEq I] in
theorem rank_of_pair {K : Type} [Field K] (s : F →+* K)
    (p : HasPair B d s) : PositiveRank B d s := by
  obtain ⟨x,y,h⟩ := p
  exact ⟨ScalarPoints.hyperbolicLine (a := s B.a) (b := s B.b)
    (d := localDiagonal d s) (x := x) (y := y) h⟩

omit [NumberField F] in
theorem real_positive_rank {i j : I} (neg : σ (d i).val < 0) (pos : 0 < σ (d j).val) :
    PositiveRank B d σ :=
  rank_of_pair B d σ (real_pair B d σ neg pos)

theorem finite_positive_rank (norm : B.NormTheorem) {i j : I} (ne : i ≠ j)
    (v : HeightOneSpectrum (𝓞 F)) : PositiveRank B d (algebraMap F (v.adicCompletion F)) := by
  obtain ⟨x,y,h,_⟩ := hyperbolic d v norm ne
  exact rank_of_pair B d _ ⟨x,y,h⟩

/-- The external centrality theorem, used only with one real place and one
finite place of positive split rank. -/
def CentralityAtRankTwo : Prop :=
  PositiveRank B d σ → ∀ v : HeightOneSpectrum (𝓞 F),
    PositiveRank B d (algebraMap F (v.adicCompletion F)) → CentralAway (diagonal B d) v

theorem CentralityAtRankTwo.pairs (c : CentralityAtRankTwo B d σ) : CentralityWithPair B d σ :=
  fun h v p => c (rank_of_pair B d σ h) v (rank_of_pair B d _ p)

theorem central_at_finite_place (norm : B.NormTheorem) {i j : I}
    (neg : σ (d i).val < 0) (pos : 0 < σ (d j).val)
    (c : CentralityAtRankTwo B d σ) (v : HeightOneSpectrum (𝓞 F)) :
    CentralAway (diagonal B d) v := by
  have ne : i ≠ j := by rintro rfl; exact (not_lt_of_ge pos.le) neg
  exact c (real_positive_rank B d σ neg pos) v (finite_positive_rank B d norm ne v)

end
end ACSP.Arithmetic.FiniteIsometries
