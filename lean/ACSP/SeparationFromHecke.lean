import ACSP.BettiSeparation

/-! # Localized vanishing supplies the finite relation -/
namespace ACSP.Picard.Sim.Ball.PullSystem
open Filter Weil Generation
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime] [Fintype I]
    {B : ℕ → Type} [∀ q, AddCommGroup (B q)] [∀ q, Module k (B q)]
    (S : PullSystem t I k B)
local notation "G" => GroupAt ℚ_[t] I
local notation "T" => Torus ℚ_[t] I


open CosetInduction
attribute [local instance] SpectralData.ringZ
variable [Nonempty I] (P : SpectralData t I k)

theorem separation_of_hecke (van : Descent.heckeVanishing S P) :
    S.separation P.ν := by
  intro χ lc gen
  have freq := van _ (normalized_regular P.μ P.ν χ lc gen)
    (normalized_ramified P.μ P.ν χ gen)
  apply freq.mono
  intro q h x V _ _ σ sm irr y A eq fix
  subst χ
  obtain ⟨z,hz,n,H,kill⟩ := h x
  let w := coefficients (fullLevel t I q) P.center (full_open q) z
  obtain ⟨g,_,hg⟩ := A.witness
  refine ⟨w.support,inferInstance,fun j => j.val.out,fun j => w j.val,n,H,kill,g,?_⟩
  have e := finite_formula (fullLevel t I q) (full_open q) P.center σ sm z fix
    (fun i => i.out) (fun i => QuotientGroup.out_eq' i)
  rw [P.principal σ sm irr y A z y,← Finset.sum_attach] at e
  have p := congrArg A.f e
  rw [map_sum,map_smul] at p
  have r := congrFun p g
  simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,A.equiv] at r
  exact ne_of_eq_of_ne r.symm (mul_ne_zero hz hg)

theorem distinct_of_hecke (tk : (t:k) ≠ 0) (van : Descent.heckeVanishing S P) :
    S.separatesDistinct := by
  intro m χ lc dist
  apply S.separation_of_hecke P van χ lc
  let _ : (LocalInertia.weilWild t).Normal := LocalInertia.weil_normal
  let _ : CompactSpace (LocalInertia.weilWild t) := LocalInertia.weil_compact
  apply ramified_generic_of_distinct _ ((splitParameter P.ν).reciprocity m) lc dist
  intro i U
  obtain ⟨n,h⟩ := LocalInertia.weil_powers U
  rw [Subgroup.index_eq_card] at h
  rw [h,Nat.cast_pow]
  exact pow_ne_zero _ tk

end
end ACSP.Picard.Sim.Ball.PullSystem
