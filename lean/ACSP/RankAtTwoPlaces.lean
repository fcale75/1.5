import ACSP.FiniteHyperbolic
import ACSP.FiniteCharacterOrbits
import ACSP.FiniteIsometries

/-! # The rank hypothesis for centrality with one finite place inverted

A hyperbolic pair at the distinguished real embedding and one at v
give two independent contributions to the rank over S.
-/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain Kernel
attribute [local instance] Kernel.conjugation
noncomputable section

theorem CentralAway.orbits {ι R : Type} [Group R] {L : LocalGroups ι}
    {ρ : R →* L.H} {v : ι} (h : CentralAway ρ v) : FiniteOrbitsAway ρ v := by
  have := (L.factor v).normal
  obtain ⟨U,cp,c⟩ := h
  apply AbelianAway.orbits
  refine ⟨U,cp,?_⟩
  intro a x
  have eq : a • x = x := by
    apply Subtype.ext
    change a * x.val * a⁻¹ = x.val
    rw [Subgroup.mem_center_iff.mp (c x.property) a,mul_inv_cancel_right]
  rw [eq,mul_inv_cancel]
  exact Subgroup.one_mem _

namespace FiniteIsometries
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation
variable {F D I : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] [Fintype I] [DecidableEq I]
    (B : QuaternionModel F D) (d : I → Fˣ) (σ : F →+* ℝ)

def HasPair {K : Type} [Field K] (s : F →+* K) : Prop :=
  ∃ x y : I → B.Local s, ((B.localModel s).hermitian (localDiagonal d s)).HyperbolicPair x y

omit [NumberField F] in
theorem real_pair {i j : I} (neg : σ (d i).val < 0) (pos : 0 < σ (d j).val) :
    HasPair B d σ := by
  have ne : i ≠ j := by rintro rfl; exact (not_lt_of_ge pos.le) neg
  let f := algebraMap ℝ (B.Local σ)
  let r := Real.sqrt (-(σ (d i).val) / σ (d j).val)
  let H := (B.localModel σ).hermitian (localDiagonal d σ)
  let e := Pi.basisFun (B.Local σ) I
  have pair (l : I) : H.h (e l) (e l) = f (σ (d l).val) := by
    rw [pair_axis]
    simp [e,Pi.basisFun_apply,f,localDiagonal]
  have orth : H.h (e i) (f r • e j) = 0 := by
    rw [H.mul_right,pair_axis]
    simp [e,Pi.basisFun_apply,ne.symm]
  have opp : H.h (f r • e j) (f r • e j) = -H.h (e i) (e i) := by
    have rr : r*r = -(σ (d i).val) / σ (d j).val :=
      Real.mul_self_sqrt (div_nonneg (neg_nonneg.mpr neg.le) pos.le)
    have st : star (f r) = f r := (B.localModel σ).star_scalar _
    rw [H.mul,H.mul_right,pair,pair,st,← map_mul,← map_mul,
      mul_left_comm,rr,mul_div_cancel₀ _ pos.ne',map_neg]
  let c := f ((σ (d i).val + σ (d i).val)⁻¹)
  have unit : c * (H.h (e i) (e i) + H.h (e i) (e i)) = 1 := by
    have nz : σ (d i).val + σ (d i).val ≠ 0 := (add_neg neg neg).ne
    unfold c
    rw [pair,← map_add f,← map_mul f,inv_mul_cancel₀ nz,map_one]
  exact ⟨_,_,H.hyperbolic_of_opposite orth opp unit⟩

def CentralityWithPair : Prop :=
  HasPair B d σ → ∀ v : HeightOneSpectrum (𝓞 F),
    HasPair B d (algebraMap F (v.adicCompletion F)) → CentralAway (diagonal B d) v

theorem orbits_with_pair (norm : B.NormTheorem) {i j : I}
    (neg : σ (d i).val < 0) (pos : 0 < σ (d j).val)
    (central : CentralityWithPair B d σ) (v : HeightOneSpectrum (𝓞 F)) :
    FiniteOrbitsAway (diagonal B d) v := by
  have ne : i ≠ j := by rintro rfl; exact (not_lt_of_ge pos.le) neg
  obtain ⟨x,y,h,_⟩ := hyperbolic d v norm ne
  exact (central (real_pair B d σ neg pos) v ⟨x,y,h⟩).orbits

end FiniteIsometries
end
end ACSP.Arithmetic
