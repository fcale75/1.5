import ACSP.WildTraceOperators

/-! # The Jacquet test as equality of two finite sums on U \\ G / J

Push the Hecke coefficients forward by summing over each U-orbit.
The kernel consists exactly of unipotent differences. -/
namespace ACSP.Picard.CosetInduction
noncomputable section
variable {G k : Type} [Group G] [Field k] (U J : Subgroup G)

def doubleLabel (x : G ⧸ J) : Quotient (MulAction.orbitRel U (G ⧸ J)) := Quotient.mk _ x

theorem differences_iff (x : (G ⧸ J) →₀ k) :
    x ∈ differences (perm J k) U ↔ Finsupp.lmapDomain k k (doubleLabel U J) x = 0 := by
  let d := Finsupp.lmapDomain k k (doubleLabel U J)
  let M := differences (perm J k) U
  constructor
  · have van (u : U) (v : (G ⧸ J) →₀ k) : d (perm J k u.val v) = d v := by
      induction v using Finsupp.induction_linear with
      | zero => rw [map_zero]
      | add a b ha hb => rw [map_add,map_add,ha,hb,map_add]
      | single i c =>
        have h : doubleLabel U J (u.val • i) = doubleLabel U J i :=
          Quotient.sound (MulAction.orbitRel_apply.mpr ⟨u,rfl⟩)
        rw [basis]
        simp only [d,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,h]
    have sub : M ≤ LinearMap.ker d := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨u,y⟩,rfl⟩
      simp only [MonoidHom.comp_apply,Subgroup.subtype_apply,MonoidHom.one_apply,
        Units.val_one,one_smul]
      exact LinearMap.mem_ker.mpr (show d (perm J k u.val y - y) = 0 by
        rw [map_sub,van,sub_self])
    exact fun h => LinearMap.mem_ker.mp (sub h)
  let f : Quotient (MulAction.orbitRel U (G ⧸ J)) → Jac (perm J k) U :=
    Quotient.lift (fun i => M.mkQ (Finsupp.single i 1)) (by
      intro i j h
      obtain ⟨u,rfl⟩ := MulAction.orbitRel_apply.mp h
      have e := killed (perm J k) U u.val u.property (Finsupp.single j 1)
      rw [basis] at e
      exact e)
  have eq (y : (G ⧸ J) →₀ k) : Finsupp.linearCombination k f (d y) = M.mkQ y := by
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add,map_add,ha,hb,map_add]
    | single i c =>
      simp only [d,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,Finsupp.linearCombination_single]
      change c • M.mkQ (Finsupp.single i 1) = _
      rw [← map_smul,Finsupp.smul_single,smul_eq_mul,mul_one]
  intro zero
  have h := eq x
  rw [show d x = 0 from zero,map_zero] at h
  exact (Submodule.Quotient.mk_eq_zero M).mp h.symm

end
end ACSP.Picard.CosetInduction

namespace ACSP.Picard.Sim.Ball
open CosetInduction Filter
noncomputable section
variable {t : ℕ} [Fact t.Prime] {I k Z : Type} [Fintype I] [Field k] [CommRing Z]
    (C : SmoothCenter (GroupAt ℚ_[t] I) k Z)
local notation "G" => GroupAt ℚ_[t] I
local notation "U" => upper ℚ_[t] I
local notation "K" => fullLevel t I

theorem jacquet_test_iff (z : Z) (g : Fin 3 → G) :
    JacquetTest C z g ↔
    ∃ᶠ n in atTop, Finsupp.mapDomain (doubleLabel (U) (K n))
      (coefficients (K n) C (full_open n) z) =
      ∑ j, Finsupp.single (doubleLabel (U) (K n) (QuotientGroup.mk (g j))) (1:k) := by
  have eq (n : ℕ) (j : Fin 3) : perm (K n) k (g j) (origin t I k n) =
      Finsupp.single (QuotientGroup.mk (g j)) 1 := by
    rw [origin,basis]
    change Finsupp.single (QuotientGroup.mk (g j * 1)) (1:k) = _
    rw [mul_one]
  simp only [JacquetTest,differences_iff,map_sub,sub_eq_zero,map_sum,eq,
    Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]

end
end ACSP.Picard.Sim.Ball
