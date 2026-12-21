import ACSP.LocalCyclicIndex
import ACSP.InertiaExtension
import ACSP.HerbrandOrbits
import ACSP.ParityComparison
/-! # Units are norms when inertia acts trivially

Every norm has valuation divisible by the degree, since inertia fixes
the extension. This one congruence already has the full norm index.
-/
namespace ACSP.LocalIndex
open LocalInertia
noncomputable section
attribute [local instance] LocalInertia.closureNorm LocalInertia.ultra
variable {K : Type} [NontriviallyNormedField K] [CharZero K]
    [IsUltrametricDist K] [ProperSpace K]
local notation "Ω" => AlgebraicClosure K
variable (M : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K M] [IsGalois K M]
local notation "N" => Units.map (Algebra.norm K (S := M))

theorem unramified_power (fix : ∀ x : M, ∀ g ∈ inertia K, g x.val = x.val)
    (x : Mˣ) : ∃ a : Kˣ, ‖((N) x).val‖ = ‖(a ^ Module.finrank K M).val‖ := by
  obtain ⟨a,ha⟩ := LocalInertia.value x.val.val (fix x.val)
  have nz : a ≠ 0 := by
    intro e
    rw [e,norm_zero,eq_comm,norm_eq_zero] at ha
    exact x.ne_zero (Subtype.ext ha)
  refine ⟨Units.mk0 a nz,?_⟩
  rw [Units.val_pow_eq_pow_val,norm_pow]
  change ‖Algebra.norm K x.val‖ = ‖a‖ ^ Module.finrank K M
  rw [← norm_base,IsScalarTower.algebraMap_apply K M Ω,Algebra.norm_eq_prod_automorphisms,
    map_prod,norm_prod]
  have eq (s : Gal(M/K)) : ‖algebraMap M Ω (s x.val)‖ = ‖a‖ := by
    obtain ⟨g,rfl⟩ := AlgEquiv.restrictNormalHom_surjective Ω s
    exact (congrArg norm (g.restrictNormal_commutes M x.val)).trans
      ((norm_act g x.val.val).trans ha.symm)
  simp only [eq,Finset.prod_const,Finset.card_univ,← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank]

theorem unramified_norm [IsCyclic Gal(M/K)] {p : ℕ} [Fact p.Prime] (small : ‖(p : K)‖ < 1)
    (fix : ∀ x : M, ∀ g ∈ inertia K, g x.val = x.val)
    (w : Kˣ →* Multiplicative ℤ) (onto : Function.Surjective w)
    (val_eq : ∀ {a b : Kˣ}, ‖a.val‖ = ‖b.val‖ → w a = w b) :
    w.ker ≤ (N).range := by
  let d := Module.finrank K M
  let H := (powMonoidHom d : Multiplicative ℤ →* Multiplicative ℤ).range.comap w
  have hi : H.index = d := (Subgroup.index_comap_of_surjective _ onto).trans
    (Herbrand.powers_index d)
  have le : (N).range ≤ H := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨a,ha⟩ := unramified_power M fix x
    exact ⟨w a,(map_pow w a d).symm.trans (val_eq ha).symm⟩
  have ni : (N).range.index = d := cyclic_index K M small
  have : (N).range.FiniteIndex := ⟨ni.symm ▸ Module.finrank_pos.ne'⟩
  have same : (N).range = H := by
    by_contra ne
    exact (Subgroup.index_strictAnti (lt_of_le_of_ne le ne)).ne (hi.trans ni.symm)
  rw [same]
  intro a ha
  exact ⟨1,(map_one _).trans (MonoidHom.mem_ker.mp ha).symm⟩

end
end ACSP.LocalIndex
