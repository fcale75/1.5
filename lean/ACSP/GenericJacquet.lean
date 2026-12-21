import ACSP.OrbitExclusions

/-! # Jacquet sums from principal series outside finitely many character conditions -/
namespace ACSP.Picard.CosetInduction
noncomputable section
variable {G T K : Type} [Group G] [CommGroup T] [Field K]
    [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace T]
    (U J : Subgroup G) (τ : T →* G) (ct : Continuous τ)
    (normal : ∀ a u, u ∈ U → τ a * u * (τ a)⁻¹ ∈ U)
    (op : IsOpen (J : Set G))

variable [IsAlgClosed K] [CharZero K]
include normal ct op

theorem jacquet_zero_avoiding (s : Finset (T × K))
    (inf : letI := torusOnCosets U J τ normal
           ∀ p ∈ s, ∀ x : Quotient (MulAction.orbitRel U (G ⧸ J)),
             Function.Injective (fun n : ℕ => p.1 ^ n • x))
    (b : (G ⧸ J) →₀ K)
    (test : ∀ (χ : T →* Kˣ), IsLocallyConstant χ →
      (∀ p ∈ s, (χ p.1).val ≠ p.2) → ∀ v : Principal.space U τ χ,
      (∀ h ∈ J, Principal.series U τ χ h v = v) → valueOnCosets U J τ v b = 0) :
    Finsupp.mapDomain (doubleLabel U J) b = 0 := by
  let _ := torusOnCosets U J τ normal
  apply OrbitCharacters.detect_avoiding s inf
  intro χ avoid f act
  obtain ⟨v,fix,eq⟩ := principal_of_orbit U J τ normal op χ f act
  have zero : valueOnCosets U J τ v b = 0 := by
    by_cases h : v = 0
    · subst v
      simp [valueOnCosets,Finsupp.linearCombination_apply]
    exact test χ (character_smooth U τ ct v h) avoid v fix
  change (Finsupp.mapDomain (doubleLabel U J) b).sum (fun i c => c * f i) = 0
  rw [Finsupp.sum_mapDomain_index (by simp) (by intros; exact add_mul _ _ _)]
  rw [valueOnCosets,Finsupp.linearCombination_apply,Finsupp.sum] at zero
  refine Eq.trans ?_ zero
  apply Finset.sum_congr rfl
  intro i _
  rw [eq,QuotientGroup.out_eq',smul_eq_mul]

theorem jacquet_formula_avoiding (s : Finset (T × K))
    (inf : letI := torusOnCosets U J τ normal
           ∀ p ∈ s, ∀ x : Quotient (MulAction.orbitRel U (G ⧸ J)),
             Function.Injective (fun n : ℕ => p.1 ^ n • x))
    (b : (G ⧸ J) →₀ K) (a : Fin 3 → T)
    (test : ∀ (χ : T →* Kˣ), IsLocallyConstant χ →
      (∀ p ∈ s, (χ p.1).val ≠ p.2) → ∀ v : Principal.space U τ χ,
      (∀ h ∈ J, Principal.series U τ χ h v = v) →
      valueOnCosets U J τ v b = (∑ j, (χ (a j)).val) * v.val 1) :
    Finsupp.mapDomain (doubleLabel U J) b =
      ∑ j, Finsupp.single (doubleLabel U J (QuotientGroup.mk (τ (a j)))) (1:K) := by
  let d := fun j => Finsupp.single (QuotientGroup.mk (τ (a j)) : G ⧸ J) (1:K)
  have zero : Finsupp.mapDomain (doubleLabel U J) (b - ∑ j, d j) = 0 := by
    apply jacquet_zero_avoiding U J τ ct normal op s inf
    intro χ lc avoid v fix
    rw [map_sub,map_sum,sub_eq_zero,test χ lc avoid v fix,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    unfold d
    rw [value_point U J τ v fix,one_mul]
    simpa only [one_mul,mul_one] using (v.property.2 1 U.one_mem (a j) 1).symm
  change Finsupp.lmapDomain K K (doubleLabel U J) _ = 0 at zero
  rw [map_sub,sub_eq_zero,map_sum] at zero
  simpa only [d,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single] using zero

end
end ACSP.Picard.CosetInduction
