import ACSP.ResidualUpperBreak
import ACSP.ResidualHeckeCriterion

/-! # Passage from a local parameter to the last break of a residual representation -/
namespace ACSP.LocalGroups.HeckeDataAt
open NumberField IsDedekindDomain Matrix Filter FiniteIdeles QuadraticForms
open Hecke.Wild LocalInertia Arithmetic.FiniteIsometries Hermitian OddDivision
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section
variable {F k : Type} [Field F] [NumberField F] [Field k] [CharP k 2]
    {v : HeightOneSpectrum (𝓞 F)}
local notation "K" => PadicAlgCl 2
local notation "R" => quadraticReciprocity F
local notation "L" => v.adicCompletion F

variable {S : HeckeDataAt v} {e : K ≃+* ℂ} {π : order (PadicAlgCl 2) →+* k}
    {ρ : Galois F →* GL (Fin 2) K} {d : ℚ}

theorem residualMatch.upper_break (m : S.residualMatch e π) (h : S.atGood e ρ)
    (odd : (2 : 𝓞 F) ∉ v.asIdeal) (b : WildUpperBreak S.localData.wildAction d) :
    ∃ σ : Galois F →* GL (Fin 2) k, IsLocallyConstant σ ∧ ReductionAtPrimes π ρ σ ∧
      UpperBreak (σ.comp ((R).decomposition v)) d := by
  obtain ⟨σ,lc,good,bad⟩ := m
  refine ⟨σ,lc,?_,?_⟩
  · filter_upwards [S.almost,good] with q hq red
    intro deg
    obtain ⟨tr,det⟩ := h.values hq
    have hv := red deg
    rw [← tr,← det,e.symm_apply_apply,e.symm_apply_apply] at hv
    exact hv
  have eq (g : wild L) : S.localData.wildAction g = 1 ↔ σ ((R).decomposition v g.val) = 1 := by
    have hp := below_prime v
    obtain ⟨n,hn,per⟩ := S.localData.formula.odd_order hp (odd_below odd)
      (FrobeniusPlaces.norm_natural hp (below_mem v)) g
    obtain ⟨m,hm,pow⟩ := odd_order_mod lc odd (g := (R).decomposition v g.val)
      ⟨g.val,g.property,rfl⟩
    let j := GeneralLinearGroup.map (n := Fin 2) e.symm.toRingHom
    have p : S.wildOverTwo e g ^ n = 1 := by
      change j (S.localData.wildAction g) ^ n = 1
      rw [← _root_.map_pow,show S.localData.wildAction g ^ n = 1 from per,map_one]
    constructor
    · intro a
      apply (bad g).reduce_identity hm pow
      change j (S.localData.wildAction g) = 1
      rw [a,map_one]
    intro a
    have id := (bad g).lift_identity hn p a
    apply Units.ext
    ext i l
    apply e.symm.injective
    exact congrArg (fun x => x.val i l) (show j (S.localData.wildAction g) = j 1 by rw [map_one]; exact id)
  obtain ⟨E,u,n,fd,gal,mem,pos,small,mx,_,lt,⟨g,hg,ne⟩,stop,ratio⟩ := b
  exact ⟨E,u,n,fd,gal,mem,pos,small,mx,lt,⟨g.val,hg,mt (eq g).mpr ne⟩,
    fun x hx => (eq ⟨x,hx.1⟩).mp (stop _ hx),ratio⟩

end
end ACSP.LocalGroups.HeckeDataAt
