import ACSP.DivisionRadius
import ACSP.CoefficientInvariants
import ACSP.DivisionBall

/-! # A smooth admissible irreducible representation of Dˣ is finite dimensional

A sufficiently small ball fixes a given nonzero vector. Conjugation
preserves the ball, so it fixes the entire irreducible representation. -/
namespace ACSP.ClassSet
open Filter Topology Picard Weil
noncomputable section
variable {D k E : Type} [NormedDivisionRing D] [IsUltrametricDist D] [ProperSpace D]
    [Field k] [AddCommGroup E] [Module k E] [Nontrivial E]
    {τ : Dˣ →* E ≃ₗ[k] E}

theorem division_finite (sm : Smooth τ) (ad : Admissible τ)
    (ir : ∀ W, Stable τ W → W ≠ ⊥ → W = ⊤) : FiniteDimensional k E := by
  obtain ⟨x,nx⟩ := exists_ne (0:E)
  have near : {g : Dˣ | τ g x = x} ∈ 𝓝 (1:Dˣ) := by
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp (sm x) 1] with g hg
    exact hg.trans (by simp)
  rw [Units.isEmbedding_val₀.isInducing.nhds_eq_comap,Filter.mem_comap] at near
  obtain ⟨W,nW,sub⟩ := near
  obtain ⟨a,ha,small⟩ := Metric.mem_nhds_iff.mp nW
  have mem : x ∈ fixedBall τ ⊤ 1 a := by
    refine ⟨by trivial,fun g hg => ?_⟩
    have h : τ g x = x := sub (show g.val ∈ W from small (by
      rw [Metric.mem_ball,dist_eq_norm]; exact hg))
    simp [h]
  have full := ir _ (fixedBall_stable τ ⊤ 1 (fun _ _ _ => by trivial) a)
    ((Submodule.ne_bot_iff _).mpr ⟨x,mem,nx⟩)
  obtain ⟨b,pos,lt⟩ := exists_between (lt_min ha zero_lt_one)
  obtain ⟨ba,low⟩ := lt_min_iff.mp lt
  let U := unitBall D b pos low
  have cp : IsCompact (U : Set Dˣ) :=
    (compact_principal_units D).of_isClosed_subset U.isClosed
      (fun _ h => lt_of_le_of_lt h low)
  have eq : fixedSpace τ U.toSubgroup = ⊤ := by
    apply top_unique
    intro y hy g hg
    have m : y ∈ fixedBall τ ⊤ 1 a := full.symm ▸ hy
    simpa using m.2 g (lt_of_le_of_lt hg ba)
  have fin := ad U cp
  rw [eq] at fin
  exact Module.Finite.of_surjective (Submodule.subtype (⊤ : Submodule k E))
    (fun y => ⟨⟨y,trivial⟩,rfl⟩)

end
end ACSP.ClassSet
