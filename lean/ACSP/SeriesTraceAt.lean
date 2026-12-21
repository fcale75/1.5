import ACSP.LocalCyclicFactor
import ACSP.LocalTraceReduction

/-! # Local comparison at the auxiliary primes before reduction -/
namespace ACSP.TwoLines
open Matrix Picard Picard.GLTwo ClassSet Balls OddDivision Filter Topology
noncomputable section
variable {T A G W K k : Type} [Group T] [TopologicalSpace T] [Group A] [Group G]
    [Group W] [NormedField K] [IsUltrametricDist K] [Field k]
    {Δ : Subgroup T} {Γ U : Subgroup A} {v : OddPlace T k Δ}
    {inc : GL (Fin 2) v.P →* A} {f : Classes Γ U → K}
    {ρ : G →* GL (Fin 2) (order K)} {j : W →* G} {I : Subgroup W}
    (Q : SimpleQuotient (regular A K) (pullClass Γ U K f))

def SeriesTraceAt (Q : SimpleQuotient (regular A K) (pullClass Γ U K f)) (v : OddPlace T k Δ) [TopologicalSpace v.P] (inc : GL (Fin 2) v.P →* A)
    (ρ : G →* GL (Fin 2) (order K)) (j : W →* G) (I : Subgroup W) : Prop :=
  ∀ L : SimpleQuotient (Q.σ.comp inc) (imageVector Q),
    ∀ y, y ≠ 0 → ∀ B : Series v.O L.σ y,
    ∃ α β : W →* Kˣ, (∀ g, (ρ (j g)).val.trace.val = (α g).val + (β g).val) ∧
      ∃ w ∈ I, ∃ s : v.Pˣ, s.val = 1 + (Fintype.card v.F : v.P) ∧
        GLTwo.quotient B.χ s = α w / β w

variable [CharZero K] [TopologicalSpace A] [IsTopologicalGroup A]
    [TopologicalSpace v.P] [IsTopologicalRing v.P] [T2Space v.P]
    [TotallyDisconnectedSpace v.P] [CompactSpace v.O]

set_option maxHeartbeats 800000 in
theorem SeriesTraceAt.transfer (σ : order K →+* k) (op : IsOpen (U : Set A))
    (ct : Continuous inc) (unif : v.π.val = (Fintype.card v.F : v.P))
    (lim : Tendsto (fun n : ℕ => v.π.val^n) atTop (𝓝 0))
    (h : SeriesTraceAt Q v inc ρ j I) :
    Nonempty (LocalTransfer v f inc σ ((GeneralLinearGroup.map σ).comp ρ) j I) := by
  obtain ⟨L⟩ := exists_simple (Q.σ.comp inc) (imageVector Q) Q.nz
  refine ⟨{ unif := unif
            lim := lim
            V := _
            τ := L.σ
            x := L.N.mkQ (generator (Q.σ.comp inc) (imageVector Q))
            nx := L.nz
            factor := local_relations Q inc L
            sm := smooth_local_quotient Q inc L op ct
            irr := L.irreducible
            compatibility := ?_ }⟩
  intro y ny B
  obtain ⟨α,β,tr,r⟩ := h L y ny B
  exact reduced_pair (ρ := ρ.comp j) (α := α) (β := β) σ (GLTwo.quotient B.χ) tr r

theorem transfer_at (σ : order K →+* k) (op : IsOpen (U : Set A))
    (nz : f ≠ 0) (ct : Continuous inc) (unif : v.π.val = (Fintype.card v.F : v.P))
    (lim : Tendsto (fun n : ℕ => v.π.val^n) atTop (𝓝 0))
    (h : ∀ Q : SimpleQuotient (regular A K) (pullClass Γ U K f), SeriesTraceAt Q v inc ρ j I) :
    Nonempty (LocalTransfer v f inc σ ((GeneralLinearGroup.map σ).comp ρ) j I) := by
  have nf : pullClass Γ U K f ≠ 0 := fun e => nz (pullClass_injective (e.trans (map_zero _).symm))
  obtain ⟨Q⟩ := exists_simple (regular A K) _ nf
  exact SeriesTraceAt.transfer Q σ op ct unif lim (h Q)

end
end ACSP.TwoLines
