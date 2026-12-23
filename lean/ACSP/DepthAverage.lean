import ACSP.DepthContraction
import ACSP.BorelShears

/-! # Exact averaging on principal subgroups for smooth representations -/
namespace ACSP.Sp.Parameter.Depth
open Matrix Weil
open scoped Matrix
noncomputable section
variable {I P : Type} [Fintype I] [DecidableEq I] [NontriviallyNormedField P]
    {O : Subring P} {c s : Pˣ} {t : P}
open Filter Topology
attribute [local instance] Sp.symplectic_topology
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V] {r : ℕ}

theorem quotient_order {B : Type} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [CompactSpace B] (unit : (r:k) ≠ 0)
    (lim : ∀ x : B, Tendsto (fun n : ℕ => x^(r^n)) atTop (𝓝 1))
    (N : OpenNormalSubgroup B) :
    (Nat.card (B ⧸ N.toOpenSubgroup.toSubgroup) : k) ≠ 0 := by
  let H := N.toOpenSubgroup.toSubgroup
  have : H.Normal := N.isNormal'
  have : Finite (B ⧸ H) := H.quotient_finite_of_isOpen N.toOpenSubgroup.isOpen
  apply Frequency.order_unit
  intro b
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective H b
  obtain ⟨m,hm⟩ := ((lim x).eventually
    (N.toOpenSubgroup.isOpen.eventually_mem H.one_mem)).exists
  refine ⟨r^m,by rw [Nat.cast_pow]; exact pow_ne_zero _ unit,?_⟩
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr hm

theorem average_of_smooth [ProperSpace P] [TotallyDisconnectedSpace P]
    (int : Integral O) {π : Pˣ} (mem : π.val ∈ O) (small : ‖π.val‖ < 1)
    (dvd : (⟨π.val,mem⟩ : O) ∣ (r:O)) (unit : (r:k) ≠ 0)
    (ρ : GroupSp I P →* V ≃ₗ[k] V) (sm : ∀ x, IsLocallyConstant (fun g => ρ g x)) :
    Average O π ρ := by
  rintro (_ | m) pos x
  · exact (lt_irrefl 0 pos).elim
  let B := subgroup I int (O.pow_mem mem (m+1)) (pow_ne_zero _ π.ne_zero)
  have : CompactSpace B := subgroup_compact int _ _ I
  have : TotallyDisconnectedSpace (Matrix (I ⊕ I) (I ⊕ I) P) :=
    inferInstanceAs (TotallyDisconnectedSpace ((I ⊕ I) → (I ⊕ I) → P))
  have lim (b : B) : Tendsto (fun n : ℕ => b^(r^n)) atTop (𝓝 1) := by
    rw [tendsto_subtype_rng]
    exact principal_limit int dvd small (g := b.val) (m := m) b.property
  let σ := ρ.comp B.toSubgroup.subtype
  have orb := Frequency.finite_of_smooth (ρ := σ) (χ := 1) (x := x)
    ((sm x).comp_continuous continuous_subtype_val) (IsLocallyConstant.const 1)
    (quotient_order unit lim)
  obtain ⟨y,fix,eq⟩ := Frequency.average σ 1 orb
  refine ⟨y,fun g hg => ?_,fun S h => eq S (fun b => ?_)⟩
  · simpa [σ] using fix ⟨g,hg⟩
  · simpa [Frequency.twist,σ] using h b.val b.property

end
end ACSP.Sp.Parameter.Depth
