import ACSP.DualFixedLine
import ACSP.WildSwanTrace
import ACSP.TameCommutator

/-! # Inertia and its subgroups have the same fixed dimensions on the dual -/
namespace ACSP.LocalInertia
open Matrix Module
open scoped commutatorElement
noncomputable section
variable {K k : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [Field k] [CharZero k]
local notation "G" => Gal(AlgebraicClosure K/K)
variable (τ : Gal(AlgebraicClosure K/K) →* GL (Fin 2) k)
    {S : Set (Gal(AlgebraicClosure K/K))}
    (ht : ∀ g ∈ wild K, IsOfFinOrder (τ g))
    (sub : S ⊆ inertia K)

omit [CharZero k] [CompleteSpace K] [IsUltrametricDist K] in
theorem fixedColumns_full :
    fixedColumns τ S = ⊤ ↔ ∀ g ∈ S, τ g = 1 := by
  constructor
  · intro h g hg
    refine Units.ext (mulVec_injective (funext fun v => ?_))
    rw [Units.val_one,one_mulVec]
    have hv : v ∈ fixedColumns τ S := by rw [h]; trivial
    exact hv g hg
  intro h
  exact top_unique fun x _ g hg => by rw [h g hg,Units.val_one,one_mulVec]

omit [CharZero k] [CompleteSpace K] [IsUltrametricDist K] in
theorem dual_fixedColumns_full : fixedColumns (dualTwo.comp τ) S = ⊤ ↔ fixedColumns τ S = ⊤ := by
  simp only [fixedColumns_full,MonoidHom.comp_apply,dualTwo_one]

include ht sub in
theorem dual_fixedColumns_nonzero (ne : fixedColumns τ S ≠ ⊥) :
    fixedColumns (dualTwo.comp τ) S ≠ ⊥ := by
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  by_cases full : fixedColumns τ S = ⊤
  · rw [(dual_fixedColumns_full τ).mpr full]
    exact top_ne_bot
  rw [fixedColumns_full] at full
  push Not at full
  obtain ⟨g,hg,ng⟩ := full
  let C := (τ g).val - 1
  have nz : C.adjugateᵀ ≠ 0 := by
    intro z
    have e : C.adjugate = 0 := by simpa using congrArg Matrix.transpose z
    have m := adjugate_adjugate C (by decide)
    rw [e,Fintype.card_fin,Nat.sub_self,pow_zero,one_smul] at m
    apply ng
    apply Units.ext
    apply sub_eq_zero.mp
    change C = 0
    exact m.symm.trans (by simp)
  obtain ⟨v,hv⟩ : ∃ v, C.adjugateᵀ *ᵥ v ≠ 0 := by
    by_contra! all
    exact nz (mulVec_injective (funext fun v => by rw [all,zero_mulVec]))
  refine (Submodule.ne_bot_iff _).mpr ⟨_,?_,hv⟩
  intro h hh
  have tors := ht _ (inertia_commutator (sub hg) (sub hh))
  rw [map_commutatorElement] at tors
  have m : C.adjugate * (τ h).val = C.adjugate :=
    common_adjugate nx (hx g hg) (hx h hh) ng (comm_of_fixed nx (hx g hg) (hx h hh) tors)
  have b : C.adjugate * ((τ h)⁻¹).val = C.adjugate := by
    calc
      _ = C.adjugate * (τ h).val * ((τ h)⁻¹).val := by rw [m]
      _ = _ := by rw [mul_assoc,Units.mul_inv,mul_one]
  change ((τ h)⁻¹).valᵀ *ᵥ C.adjugateᵀ *ᵥ v = _
  rw [mulVec_mulVec,← transpose_mul,b]

include ht sub in
theorem dual_fixedColumns_le :
    finrank k (fixedColumns τ S) ≤ finrank k (fixedColumns (dualTwo.comp τ) S) := by
  by_cases full : fixedColumns τ S = ⊤
  · rw [(dual_fixedColumns_full τ).mpr full,full]
  by_cases emp : fixedColumns τ S = ⊥
  · rw [emp,finrank_bot]
    exact Nat.zero_le _
  have h := Submodule.finrank_lt full
  rw [finrank_pi,Fintype.card_fin] at h
  exact le_trans (Nat.le_of_lt_succ h) (Nat.one_le_iff_ne_zero.mpr
    (mt Submodule.finrank_eq_zero.mp (dual_fixedColumns_nonzero τ ht sub emp)))

include ht sub in
theorem dual_fixedColumns_dim :
    finrank k (fixedColumns (dualTwo.comp τ) S) = finrank k (fixedColumns τ S) := by
  have ht' : ∀ g ∈ wild K, IsOfFinOrder (dualTwo.comp τ g) := by
    intro g hg
    obtain ⟨m,pos,eq⟩ := isOfFinOrder_iff_pow_eq_one.mp (ht g hg)
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m,pos,by
      rw [MonoidHom.comp_apply,← _root_.map_pow,eq,map_one]⟩
  have h := dual_fixedColumns_le (dualTwo.comp τ) ht' sub
  rw [show dualTwo.comp (dualTwo.comp τ) = τ from MonoidHom.ext fun g => dualTwo_twice (τ g)] at h
  exact le_antisymm h (dual_fixedColumns_le τ ht sub)

end
end ACSP.LocalInertia
