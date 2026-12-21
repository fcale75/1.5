import ACSP.HeckePathTrace
import ACSP.HeckeCorrespondenceSum
import ACSP.PrincipalHeckeVanishing

/-! # The full Hecke algebra acts by geometric correspondences

The trace for a double coset was constructed by summing over lifts.
Linearity and the action on the direct limit prove the ring laws.
The localization is therefore defined without a separate hypothesis
specifying a module structure on singular cohomology. -/
namespace ACSP.Picard.Sim.Ball
open Singular Labels CosetInduction Filter LocalLevel PullSystem.Descent
noncomputable section
variable {Γ I X D k : Type} [Group Γ] [MulAction Γ X] [TopologicalSpace D]
    [MulAction Γ D] [Field k] {t : ℕ} [Fact t.Prime] {τ : Γ →* GroupAt ℚ_[t] I}
    {q : ℕ} [Fintype I]
local notation "G" => GroupAt ℚ_[t] I
local notation "K" => fullLevel t I q
variable {a : GroupAt ℚ_[t] I}
open Copies
set_option maxHeartbeats 1100000

namespace Correspondence
variable {Z : Type} [TopologicalSpace Z]
local notation "E" => Mark τ X q a × D
local notation "Y" => Base τ X D q
local notation "W" => Middle τ X D q a
variable [T2Space D] [LocallyCompactSpace D] [ContinuousConstSMul Γ D]
    [∀ j, ProperlyDiscontinuousSMul Γ (Copies τ X D j)]
    [∀ j, IsCancelSMul Γ (Copies τ X D j)]

local notation "H" => HeckeFunction (fullLevel t I q) k
local notation "R" => Subring.center (HeckeFunction (fullLevel t I q) k)

def weighted (f : H) : Module.End k (H1 Y k) :=
  ∑ c ∈ f.doubleWeights.support, f.doubleWeights c • pushPull (q := q) c.out

variable [ContractibleSpace D] (tk : (t:k) ≠ 0)

include tk in
theorem weighted_eq (f : H) :
    weighted (τ := τ) (X := X) (D := D) f = singularHecke f := by
  let T := cohomology τ X D k
  have d : T.Descent := Copies.descent tk
  apply LinearMap.ext
  intro x
  apply d.inj q
  have inc (b : H) :
      T.inc q (singularHecke b x) = orbitMap T q x b.weights := by
    rw [singularHecke_eq b d]
    change T.inc q (d.operate q b.operator x) = _
    rw [d.apply_operate]
    exact congrArg (orbitMap T q x) (HeckeFunction.operator_origin b)
  rw [inc,expand_weights,weighted,LinearMap.sum_apply,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [LinearMap.smul_apply,map_smul,map_smul,push_second,DoubleCoset.out_eq',inc]

def action (tk : (t:k) ≠ 0) (q : ℕ) :
    HeckeFunction (fullLevel t I q) k →+* Module.End k (H1 (Base τ X D q) k) :=
  let d : (cohomology τ X D k).Descent := Copies.descent tk
  d.convolutionAction q

theorem action_formula (f : H) :
    action (τ := τ) (X := X) (D := D) tk q f = weighted f := by
  rw [weighted_eq tk,singularHecke_eq _ (Copies.descent tk)]
  rfl

def localized (tk : (t:k) ≠ 0) (q : ℕ)
    (n : Ideal (Subring.center (HeckeFunction (fullLevel t I q) k))) [n.IsMaximal] : Prop :=
  let ρ := (action (τ := τ) (X := X) (D := D) tk q).comp (Subring.center _).subtype
  letI := Module.compHom (H1 (Base τ X D q) k) ρ
  Subsingleton (LocalizedModule n.primeCompl (H1 (Base τ X D q) k))

theorem localized_iff (n : Ideal (R)) [n.IsMaximal] :
    localized (τ := τ) (X := X) (D := D) tk q n ↔
    centralLocalized (τ := τ) (X := X) (D := D) q n := by
  let ρ := (action (τ := τ) (X := X) (D := D) tk q).comp (Subring.center _).subtype
  have eq (z : R) : ρ z = singularHecke z.val := by
    rw [← weighted_eq tk,← action_formula tk]
    rfl
  constructor
  · exact fun h => ⟨ρ,eq,h⟩
  rintro ⟨σ,h,van⟩
  have same : σ = ρ := RingHom.ext fun z => (h z).trans (eq z).symm
  subst σ
  exact van

end Correspondence
end
end ACSP.Picard.Sim.Ball
