import ACSP.TorusOnCosets

/-! # Recovering the upper unipotent orbit sums by testing principal series

No restriction on the conductor or regularity of the smooth inducing
character is needed. Only the value at the identity is tested. -/
namespace ACSP.Picard.CosetInduction
noncomputable section
variable {G T K : Type} [Group G] [CommGroup T] [Field K]
    [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace T]
    (U J : Subgroup G) (τ : T →* G) (ct : Continuous τ)
    (normal : ∀ a u, u ∈ U → τ a * u * (τ a)⁻¹ ∈ U)
    (op : IsOpen (J : Set G))

def valueOnCosets {χ : T →* Kˣ} (v : Principal.space U τ χ) :
    ((G ⧸ J) →₀ K) →ₗ[K] K :=
  Finsupp.linearCombination K (fun i => v.val i.out)

omit [TopologicalSpace T] in
theorem value_point {χ : T →* Kˣ} (v : Principal.space U τ χ)
    (fix : ∀ h ∈ J, Principal.series U τ χ h v = v) (g : G) (c : K) :
    valueOnCosets U J τ v (Finsupp.single (QuotientGroup.mk g) c) = c * v.val g := by
  let x := (QuotientGroup.mk g : G ⧸ J)
  have mem : g⁻¹ * x.out ∈ J := QuotientGroup.eq.mp (QuotientGroup.out_eq' x).symm
  have e := congrFun (congrArg Subtype.val (fix _ mem)) g
  change v.val (g * (g⁻¹*x.out)) = v.val g at e
  rw [mul_inv_cancel_left] at e
  rw [valueOnCosets,Finsupp.linearCombination_single]
  exact congrArg (c * ·) e

variable [IsAlgClosed K] [CharZero K]
include normal ct op

theorem jacquet_zero (b : (G ⧸ J) →₀ K)
    (test : ∀ (χ : T →* Kˣ), IsLocallyConstant χ → ∀ v : Principal.space U τ χ,
      (∀ h ∈ J, Principal.series U τ χ h v = v) → valueOnCosets U J τ v b = 0) :
    Finsupp.mapDomain (doubleLabel U J) b = 0 := by
  let _ := torusOnCosets U J τ normal
  apply OrbitCharacters.detect T
  intro χ f act
  obtain ⟨v,fix,eq⟩ := principal_of_orbit U J τ normal op χ f act
  have zero : valueOnCosets U J τ v b = 0 := by
    by_cases h : v = 0
    · subst v
      simp [valueOnCosets,Finsupp.linearCombination_apply]
    exact test χ (character_smooth U τ ct v h) v fix
  rw [Finsupp.sum_mapDomain_index (by simp) (by intros; exact add_mul _ _ _)]
  rw [valueOnCosets,Finsupp.linearCombination_apply,Finsupp.sum] at zero
  refine Eq.trans ?_ zero
  apply Finset.sum_congr rfl
  intro i _
  rw [eq,QuotientGroup.out_eq',smul_eq_mul]

theorem jacquet_formula (b : (G ⧸ J) →₀ K) (a : Fin 3 → T)
    (test : ∀ (χ : T →* Kˣ), IsLocallyConstant χ → ∀ v : Principal.space U τ χ,
      (∀ h ∈ J, Principal.series U τ χ h v = v) →
      valueOnCosets U J τ v b = (∑ j, (χ (a j)).val) * v.val 1) :
    Finsupp.mapDomain (doubleLabel U J) b =
      ∑ j, Finsupp.single (doubleLabel U J (QuotientGroup.mk (τ (a j)))) (1:K) := by
  let d := fun j => Finsupp.single (QuotientGroup.mk (τ (a j)) : G ⧸ J) (1:K)
  have zero : Finsupp.mapDomain (doubleLabel U J) (b - ∑ j, d j) = 0 := by
    apply jacquet_zero U J τ ct normal op
    intro χ lc v fix
    rw [map_sub,map_sum,sub_eq_zero,test χ lc v fix,Finset.sum_mul]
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
