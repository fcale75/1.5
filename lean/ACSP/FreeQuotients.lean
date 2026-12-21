import ACSP.QuotientLimit
import ACSP.SimilitudeCosets

/-!
# Properness at one level and freeness at all levels

A compact set has compact image at level zero. Thus proper
discontinuity at that level suffices throughout the tower. Any
point stabilizer is finite and fixes both cosets, so the split
torsion calculation makes the action free.
-/
namespace ACSP.Picard.Sim.Ball
open Singular
noncomputable section
variable {Γ I : Type} [Group Γ] {t : ℕ} [Fact t.Prime] {τ : Γ →* GroupAt ℚ_[t] I}
    {X k : Type} [MulAction Γ X] [Field k] {q : ℕ}
local notation "G" => GroupAt ℚ_[t] I
open Labels Topology Filter
variable {m n : ℕ} {a b : GroupAt ℚ_[t] I}
variable {D : Type} [TopologicalSpace D] [MulAction Γ D]

theorem Copies.proper [ProperlyDiscontinuousSMul Γ (Copies τ X D 0)] (q : ℕ) :
    ProperlyDiscontinuousSMul Γ (Copies τ X D q) := by
  let h : Admits q 0 (1 : G) := Admits.refine (Nat.zero_le q)
  let f : C(Copies τ X D q,Copies τ X D 0) := h.lift
  constructor
  intro K L cp cl
  apply (finite_disjoint_inter_image (Γ := Γ) (cp.image f.continuous) (cl.image f.continuous)).subset
  rintro γ ⟨y,⟨x,hx,rfl⟩,hy⟩
  exact ⟨f (γ • x),⟨f x,⟨x,hx,rfl⟩,(h.lift_act γ x).symm⟩,_,hy,rfl⟩

end
end ACSP.Picard.Sim.Ball

namespace ACSP.Picard.Sim.Cosets
open Ball Ball.Labels
noncomputable section
variable {I T B D : Type} [Group T] [Group B] {t : ℕ} [Fact t.Prime]
    {Γ : Subgroup B} {δ : Γ →* T} {r : B →* GroupAt ℚ_[t] I} {K : Subgroup T}
    [TopologicalSpace D] [MulAction Γ D]
local notation "G" => GroupAt ℚ_[t] I

theorem Free.cancel (free : Free δ r K) (q : ℕ) :
    let _ : MulAction Γ (T ⧸ K) := left δ K
    ProperlyDiscontinuousSMul Γ (Copies (r.comp Γ.subtype) (T ⧸ K) D q) →
    IsCancelSMul Γ (Copies (r.comp Γ.subtype) (T ⧸ K) D q) := by
  intro act proper
  apply isCancelSMul_iff_eq_one_of_smul_eq.mpr
  rintro γ ⟨z,d⟩ e
  obtain ⟨x,g,rfl⟩ := every z
  have eq := congrArg Prod.fst e
  have he : (QuotientGroup.mk (r γ.val * g) : G ⧸ fullLevel t I q) = QuotientGroup.mk g :=
    congrArg Labels.localCoset eq
  apply free q x g γ (congrArg Labels.away eq) _ (Copies.stabilizer_order _ _ e)
  rw [mul_assoc]
  exact QuotientGroup.eq.mp he.symm

end
end ACSP.Picard.Sim.Cosets
