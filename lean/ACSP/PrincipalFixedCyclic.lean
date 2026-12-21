import ACSP.BallSingularCenter
import ACSP.PrincipalAveraging

/-! # Cyclicity of principal invariants over the Hecke algebra

If v is nonzero in an irreducible representation, evaluation at v
maps compact induction onto the representation. Averaging a preimage
of any other fixed vector realizes it by a single Hecke operator. -/
namespace ACSP.Picard.Sim.Ball
open CosetInduction ClassSet Weil Generation
noncomputable section
variable {I k V : Type} [Field k] [AddCommGroup V] [Module k V] {t : ℕ} [Fact t.Prime]
    (q : ℕ) (σ : GroupAt ℚ_[t] I →* V ≃ₗ[k] V)
local notation "G" => GroupAt ℚ_[t] I
local notation "J" => fullLevel t I q
local notation "M" => ((G) ⧸ J) →₀ k
local notation "H" => hecke (J) k
local notation "Zq" => Subring.center (H)
local notation "δ" => origin t I k q
local notation "L" => fixedSpace σ (J)

theorem fixedProof (v : L) : ∀ a ∈ J, σ a v.val = v.val := v.property

def fixedEvaluation : (L) →ₗ[k] ((M) →ₗ[k] V) where
  toFun v := evaluate σ (fixedProof q σ v)
  map_add' v w := by
    apply from_origin σ
    · exact evaluate_equivariant σ _
    · intro g x
      simp only [LinearMap.add_apply,evaluate_equivariant,map_add]
    rw [LinearMap.add_apply,origin_eval,origin_eval,origin_eval]
    rfl
  map_smul' c v := by
    apply from_origin σ
    · exact evaluate_equivariant σ _
    · intro g x
      simp only [LinearMap.smul_apply,evaluate_equivariant,map_smul]
    rw [LinearMap.smul_apply,origin_eval,origin_eval]
    rfl

def fixedOperator (u : H) : Module.End k (L) :=
  ((LinearMap.applyₗ (u.val (δ))).comp (fixedEvaluation q σ)).codRestrict (L) (by
    intro v g hg
    change σ g (evaluate σ (fixedProof q σ v) (u.val (δ))) = _
    rw [← evaluate_equivariant,← u.property,origin_fixed t I k q g hg]
    rfl)

theorem fixedOperator_apply (u : H) (v : L) :
    (fixedOperator q σ u v).val = evaluate σ (fixedProof q σ v) (u.val (δ)) := rfl

theorem fixedEvaluation_comp (u : H) (v : L) :
    fixedEvaluation q σ (fixedOperator q σ u v) = (fixedEvaluation q σ v).comp u.val := by
  apply from_origin σ
  · exact evaluate_equivariant σ _
  · intro g x
    rw [LinearMap.comp_apply,u.property]
    exact evaluate_equivariant σ _ g _
  exact origin_eval σ (fixedProof q σ (fixedOperator q σ u v))

theorem fixedOperator_mul (u w : H) (v : L) :
    fixedOperator q σ (u*w) v = fixedOperator q σ w (fixedOperator q σ u v) := by
  apply Subtype.ext
  change _ = fixedEvaluation q σ (fixedOperator q σ u v) (w.val (δ))
  rw [fixedEvaluation_comp]
  rfl

variable (tk : (t:k) ≠ 0) (irr : ∀ W, Stable σ W → W ≠ ⊥ → W = ⊤)

include irr in
theorem fixedEvaluation_onto (v : L) (nv : v ≠ 0) :
    Function.Surjective (fixedEvaluation q σ v) := by
  apply LinearMap.range_eq_top.mp
  apply irr
  · intro g x hx
    obtain ⟨m,rfl⟩ := hx
    exact ⟨perm (J) k g m,evaluate_equivariant σ (fixedProof q σ v) g m⟩
  · apply (Submodule.ne_bot_iff _).mpr
    exact ⟨v.val,⟨δ,origin_eval σ (fixedProof q σ v)⟩,fun e => nv (Subtype.ext e)⟩

include irr tk in
theorem fixedOperator_cyclic [Fintype I] (v : L) (nv : v ≠ 0) (w : L) :
    ∃ u : H, fixedOperator q σ u v = w := by
  obtain ⟨m,hm⟩ := fixedEvaluation_onto q σ irr v nv w.val
  change evaluate σ (fixedProof q σ v) m = w.val at hm
  obtain ⟨b,hb,fix⟩ := lift_full (ρ := perm (J) k) tk q
    (CosetInduction.smooth (J) (full_open q)) (evaluate σ (fixedProof q σ v)) m
    (fun g hg => by rw [evaluate_equivariant,hm]; exact w.property g hg)
  let f : HeckeFunction (J) k := ⟨b,fix⟩
  refine ⟨f.operator,Subtype.ext ?_⟩
  rw [fixedOperator_apply,origin,HeckeFunction.operator_origin]
  exact hb.trans hm

end
end ACSP.Picard.Sim.Ball
