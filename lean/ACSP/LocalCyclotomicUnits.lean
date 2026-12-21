import ACSP.LocalCyclotomicOrbit

/-! # The cyclotomic character maps inertia onto the p-adic units -/
namespace ACSP.LocalInertia
open Filter Topology IsUltrametricDist FiniteIdeles
noncomputable section
attribute [local instance] ACSP.LocalInertia.closureNorm ACSP.LocalInertia.ultra
variable {p : ℕ} [Fact p.Prime]

def powerCharacter (K : Type) [Field K] [CharZero K] (p : ℕ) [Fact p.Prime] :
    Galois K →* ℤ_[p]ˣ :=
  (cyclotomicCharacter (AlgebraicClosure K) p).comp
    (MulSemiringAction.toRingAut (Galois K) (AlgebraicClosure K))

theorem power_continuous {K : Type} [Field K] [CharZero K] :
    Continuous (powerCharacter K p) :=
  cyclotomicCharacter.continuous p K (AlgebraicClosure K)

def χ (p : ℕ) [Fact p.Prime] : Galois ℚ_[p] →* ℤ_[p]ˣ := powerCharacter ℚ_[p] p

theorem χ_continuous : Continuous (χ p) := power_continuous

theorem inertia_closed {K : Type} [NontriviallyNormedField K] [CompleteSpace K]
    [IsUltrametricDist K] : IsClosed (inertia K : Set (Galois K)) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro g hg
  change ¬ ∀ x : AlgebraicClosure K, ‖x‖ ≤ 1 → ‖g x - x‖ < 1 at hg
  push Not at hg
  obtain ⟨x,hx,ge⟩ := hg
  filter_upwards [near_action g x] with h he
  intro hit
  exact ge.not_gt (he ▸ (show ‖h x - x‖ < 1 from hit x hx))

variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [CharZero K]
local notation "Ω" => AlgebraicClosure K
local notation "G" => Gal(AlgebraicClosure K/K)

omit [CompleteSpace K] [IsUltrametricDist K] in
theorem χ_mod {n : ℕ} {x : Ω} (hx : IsPrimitiveRoot x (p^n)) (g : G) (u : ℤ_[p]ˣ) :
    (powerCharacter K p g).val.toZModPow n = u.val.toZModPow n ↔ g x = x ^ (u.val.toZModPow n).val := by
  have spec : g x = x ^ ((powerCharacter K p g).val.toZModPow n).val :=
    cyclotomicCharacter.spec p (MulSemiringAction.toRingAut G Ω g) x hx.pow_eq_one
  rw [spec]
  exact ⟨fun h => by rw [h],fun h => ZMod.val_injective _
    (hx.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h)⟩

omit [CompleteSpace K] [IsUltrametricDist K] in
theorem χ_closed (u : ℤ_[p]ˣ) (n : ℕ) :
    IsClosed {g : G | (powerCharacter K p g).val.toZModPow n = u.val.toZModPow n} := by
  obtain ⟨x,hx⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (p^n)
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro g hg
  filter_upwards [near_action g x] with h he
  intro hit
  exact hg ((χ_mod hx g u).mpr (he.symm.trans ((χ_mod hx h u).mp hit)))

theorem power_onto (small : ‖(p : K)‖ < 1)
    (uniform : ∀ x : K, ‖x‖ < 1 → ‖x‖ ≤ ‖(p : K)‖) (u : ℤ_[p]ˣ) : ∃ g ∈ inertia K, powerCharacter K p g = u := by
  let S := fun n : ℕ => {g : G | (powerCharacter K p g).val.toZModPow n = u.val.toZModPow n}
  have finite (s : Finset ℕ) : ((inertia K : Set G) ∩ ⋂ n ∈ s, S n).Nonempty := by
    let n := s.sup id
    obtain ⟨x,hx⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (p^(n+1))
    let a := Units.map (PadicInt.toZModPow (n+1)).toMonoidHom u
    obtain ⟨g,hg,act⟩ := cyclotomic_transitive small uniform hx
      (hx.pow_of_coprime _ (ZMod.val_coe_unit_coprime a))
    have e := (χ_mod hx g u).mpr act
    refine ⟨g,hg,Set.mem_iInter₂.mpr fun m hm => ?_⟩
    have le : m ≤ n+1 := Nat.le_succ_of_le (Finset.le_sup (f := id) hm)
    change (powerCharacter K p g).val.toZModPow m = u.val.toZModPow m
    rw [← PadicInt.cast_toZModPow m (n+1) le,e,PadicInt.cast_toZModPow _ _ le]
  obtain ⟨g,hg,h⟩ := inertia_closed.isCompact.inter_iInter_nonempty S (χ_closed (K := K) u) finite
  exact ⟨g,hg,Units.ext (PadicInt.ext_of_toZModPow.mp (Set.mem_iInter.mp h))⟩

theorem χ_onto (u : ℤ_[p]ˣ) : ∃ g ∈ inertia ℚ_[p], χ p g = u :=
  power_onto Padic.norm_p_lt_one (fun _ h => small_value h) u

end
end ACSP.LocalInertia
