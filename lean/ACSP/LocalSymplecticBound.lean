import ACSP.SymplecticSplitting

/-! # The local symplectic bound at every odd rational prime -/
namespace ACSP.Sp.RankOne
open Kernel TopologicalSpace Arithmetic.FiniteIsometries
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem symbol_injective {K : Type} [Field K] [CharZero K]
    [TopologicalSpace K] [IsTopologicalRing K] [PolishSpace K]
    [MeasurableSpace (GroupSp I K)] [BorelSpace (GroupSp I K)] (i : I) :
    Function.Injective (symbol (K := K) i) :=
  (detects_iff i).mpr (plane_splitting i)

theorem local_symplectic_order (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
    (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    Nat.card (LocalH2 (GroupSp I ℚ_[p])) ∣ p - 1 := by
  let : MeasurableSpace (GroupSp I ℚ_[p]) := borel _
  have : BorelSpace (GroupSp I ℚ_[p]) := ⟨rfl⟩
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  exact local_order_of_injective i hp (symbol_injective i)

theorem symplectic_bound (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    SymplecticBound I :=
  ⟨2,fun p _ hp => local_symplectic_order I p hp.ne'⟩

end
end ACSP.Sp.RankOne
