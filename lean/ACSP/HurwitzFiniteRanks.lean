import ACSP.HurwitzCoefficientRanks

/-! # The relation ranks at 3 and 5

For a field with the indicated binary basis, assume the two specified
generator formulas on the multiples of the point masses. The two
extra equations use the coefficient of the mass at zero.
-/
namespace ACSP.Hurwitz.BaseField
open Words Machine Presentation BinaryMinor Module groupCohomology
noncomputable section

variable {k : Type} [Field k] [Algebra F k] {V : Rep.{0} k H}
    [Module F V] [IsScalarTower F k V]

theorem three (c : Basis (Fin 2) F k) (b : Basis (Fin 14) k V)
    (h : FullFormula (expanded c b) 3) :
    (matrix V b).rank = 13 ∧
    finrank k ((stack V).prod (originPair V (b.coord 0))).range = 15 ∧
    finrank k (H1 V) = 1 ∧
    (differenceAtZero V (b.coord 0)).ker = (cob V).range :=
  even c b (by decide) 3 (.inl rfl) rfl rfl h

theorem three_simple (c : Basis (Fin 2) F k) (b : Basis (Fin 13) k V)
    (h : SimpleFormula (expanded c b) 3) :
    (matrix V b).rank = 13 ∧ finrank k (H1 V) = 0 :=
  simple c b 3 (.inl rfl) rfl rfl h

theorem five (c : Basis (Fin 4) F k) (b : Basis (Fin 63) k V)
    (h : FullFormula (expanded c b) 5) :
    (matrix V b).rank = 62 ∧
    finrank k ((stack V).prod (originPair V (b.coord 0))).range = 64 ∧
    finrank k (H1 V) = 1 ∧
    (differenceAtZero V (b.coord 0)).ker = (cob V).range :=
  even c b (by decide) 5 (.inr rfl) rfl rfl h

theorem five_simple (c : Basis (Fin 4) F k) (b : Basis (Fin 62) k V)
    (h : SimpleFormula (expanded c b) 5) :
    (matrix V b).rank = 62 ∧ finrank k (H1 V) = 0 :=
  simple c b 5 (.inr rfl) rfl rfl h

end
end ACSP.Hurwitz.BaseField
