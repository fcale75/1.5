import ACSP.DihedralCompletedChart

/-! # Choosing the auxiliary order and integral splitting simultaneously -/
namespace ACSP.Hermitian.Orders
open Module Submodule Matrix
open scoped Matrix
noncomputable section
variable {D : Type} [DivisionRing D] [StarRing D] [Algebra ℚ D]
    {p : ℕ} [Fact p.Prime]
open NumberField IsDedekindDomain Topology Arithmetic QuaternionModel
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable (B : QuaternionModel ℚ D) (v : HeightOneSpectrum (𝓞 ℚ))
local notation "Kᵥ" => v.adicCompletion ℚ
local notation "ι" => algebraMap ℚ (v.adicCompletion ℚ)

open Auxiliary.EmbeddingPrime FiniteIsometries
variable {r : ℕ}

theorem integral_chart (A : AuxiliaryOrder D r) [Fact A.p.Prime]
    (C : SplitChart B v A.p) :
    ∃ (T : AuxiliaryOrder.IntegralSplit A) (Y : SplitChart B v A.p),
      ∀ x : A.S, scalarMatrix A.p (T.matrix x) = Y.rational x := by
  obtain ⟨c,T,hT⟩ := A.splitting_in_basis B C.rational C.conjugate
  exact ⟨T,C.change c,hT⟩

theorem auxiliary_chart [Fact r.Prime] [Fact (2 < r)] (hd : B.definite)
    (ram : ∀ v : HeightOneSpectrum (𝓞 ℚ), B.divisionAt v → (r : 𝓞 ℚ) ∈ v.asIdeal)
    (bound : ℕ) :
    ∃ A : AuxiliaryOrder D r, bound < A.p ∧
      letI : Fact A.p.Prime := ⟨A.prime⟩
      ∃ (T : AuxiliaryOrder.IntegralSplit A)
        (Y : SplitChart B (place (algebraMap ℚ ℚ_[A.p])) A.p),
        ∀ x : A.S, scalarMatrix A.p (T.matrix x) = Y.rational x := by
  obtain ⟨b,hb⟩ := eventually_at_embeddings
    (P := fun w => Nonempty (HamiltonSplit.Integral B w))
    ((splittings B).mono fun _ h _ => h)
  obtain ⟨A,h⟩ := auxiliary_order B hd ram (max bound b)
  let : Fact A.p.Prime := ⟨A.prime⟩
  obtain ⟨gt,good⟩ := max_lt_iff.mp h
  obtain ⟨C⟩ := hb A.p good (algebraMap ℚ ℚ_[A.p])
  obtain ⟨e,ct,ci,_⟩ := PrimeTopology.padic (algebraMap ℚ ℚ_[A.p])
  exact ⟨A,gt,integral_chart B _ A (SplitChart.transport C e ct ci)⟩

end
end ACSP.Hermitian.Orders
