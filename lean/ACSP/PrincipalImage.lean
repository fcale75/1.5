import ACSP.MinimalPrincipal

/-! # The first nontrivial image of the principal norm-one group -/
namespace ACSP.OddDivision
open ClassSet Hermitian IsUltrametricDist
noncomputable section
variable {D : Type} [NormedDivisionRing D] [IsUltrametricDist D]
open scoped commutatorElement
open Filter Topology
variable [StarRing D] {K : Type} [Field K] [Algebra K D] (B : QuaternionModel K D)
    {G : Type} [Group G] (π : Dˣ →* G)

omit [IsUltrametricDist D] in
theorem reverse_norm_one {d : Dˣ} (one : B.normUnits d = 1) :
    ∃ b : Dˣ, b*d = d⁻¹*b := by
  obtain ⟨y,ny,sy,e⟩ := Isotropic.pureFactor B d.val
  have eq : star d.val = (d⁻¹).val :=
    mul_left_cancel₀ d.ne_zero ((norm_one_eq B one).trans d.mul_inv.symm)
  rw [star_mul,sy,eq,mul_neg,neg_inj] at e
  exact ⟨Units.mk0 y ny,Units.ext e.symm⟩

omit [StarRing D] [Algebra K D] in
theorem principal_period (op : IsOpen (π.ker : Set Dˣ)) {p : ℕ}
    (odd : Odd p) (small : ‖(p:D)‖ < 1) {a : Dˣ} (ha : a ∈ principalUnits D) :
    ∃ n : ℕ, Odd n ∧ π a ^ n = 1 := by
  obtain ⟨n,h⟩ := ((principal_limit small ha).eventually
    (op.mem_nhds (show (1:Dˣ) ∈ π.ker from π.ker.one_mem))).exists
  exact ⟨p^n,odd.pow,by rw [← map_pow]; exact h⟩

theorem principal_image [NormedStarGroup D] [ProperSpace D] (op : IsOpen (π.ker : Set Dˣ))
    (two : ‖(2:D)‖ = 1) {d : Dˣ} (one : B.normUnits d = 1)
    (hd : d ∈ principalUnits D) (bad : π d ≠ 1) :
    ∃ a : Dˣ, a ∈ principalUnits D ∧ π a ≠ 1 ∧
      (∃ b : Dˣ, b*a = a⁻¹*b) ∧
      (∀ y ∈ principalUnits D, Commute (π a) (π y)) ∧
      ∃ g u : Dˣ, (g ∈ principalUnits D ∨ ∃ t : Dˣ, g = t^2) ∧ u ∈ principalUnits D ∧
        π a = ⁅π g,π u⁆ := by
  obtain ⟨a,na,ha,ne,min⟩ := minimal_principal B π op one hd bad
  have nz : a ≠ 1 := fun e => ne (e ▸ map_one π)
  have comm (g u : Dˣ) : B.normUnits ⁅g,u⁆ = 1 := by
    rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm,mul_comm]
  refine ⟨a,ha,ne,reverse_norm_one B na,?_,?_⟩
  · intro y hy
    rw [← commutatorElement_eq_one_iff_commute,← map_commutatorElement]
    exact min _ (comm _ _) (bracket_bound ha hy nz)
  obtain ⟨g,u,hg,hu,lt⟩ := principal_bracket B two nz ha (norm_one_eq B na)
  refine ⟨g,u,hg,hu,?_⟩
  have norm : ‖(⁅g,u⁆ : Dˣ).val‖ = 1 := by
    have e := norm_one_eq B (comm g u)
    exact norm_unitary (⟨_,Unitary.mem_iff.mpr ⟨mul_eq_one_comm.mp e,e⟩⟩ : unitary D)
  have eq := min (a*⁅g,u⁆⁻¹) (by rw [map_mul,na,map_inv,comm,inv_one,one_mul]) (by
    rw [Units.val_mul,show a.val * (⁅g,u⁆⁻¹ : Dˣ).val - 1 =
      (a.val - (⁅g,u⁆ : Dˣ).val) * (⁅g,u⁆⁻¹ : Dˣ).val by rw [sub_mul,Units.mul_inv],
      norm_mul,Units.val_inv_eq_inv_val,norm_inv,norm,inv_one,mul_one]
    exact lt)
  rwa [map_mul,map_inv,map_commutatorElement,mul_inv_eq_one] at eq

end
end ACSP.OddDivision
