import ACSP.SplitLevel

/-!
# The position condition before choosing a split level

It suffices to put the full product of special linear groups in the
Levi up to small conjugacy. Commutation with the other auxiliary
factor follows from the projections, also after conjugation.
-/
namespace ACSP
open Sp Shear Matrix Depth Detection Topology

namespace Detection
variable {Γ E G J L : Type*} [Group Γ] [Group E] [Group G] [TopologicalSpace G] [Group L]
    {F B R : J → Type*} [∀ i, Group (F i)] [∀ i, Group (B i)] [∀ i, Group (R i)]
    {j : Γ →* E} {p : E →* G} {φ : ∀ i, F i →* E} {η : ∀ i, B i →* G}
    {l : ∀ i, Factor (R i) (B i)} {s : E} {ι : L →* G} {P Q : J → Prop}

theorem FamilyPosition.mono (pos : FamilyPosition j p φ η l s ι P) (h : ∀ i, P i → Q i) :
    FamilyPosition j p φ η l s ι Q := by
  intro U hU
  obtain ⟨O,ho,acc,mem⟩ := pos U hU
  refine ⟨O,ho,acc,?_⟩
  intro g hg
  obtain ⟨a,ha,rest⟩ := mem g hg
  exact ⟨a,h a ha,rest⟩

end Detection

namespace Depth
variable {P I G W B : Type*} [Field P] [Group G] [Fintype I] [Group W] [Group B]
    [TopologicalSpace P] [IsTopologicalRing P] [TopologicalSpace B]
    (O : Subring P) (t : ℕ) {η : B →* G}

def Admissible (bases : (Split P I →* B) → Prop) (n : ℕ) (f : Standard O I t n →* B) : Prop :=
  ∃ σ : Split P I →* B, bases σ ∧ ∃ Y : I → Mat P, (∀ i, IsUnit (Y i)) ∧
    f = σ.comp (splitMap O t n Y)

theorem position_at_level (J : Factors P G I) (split : I → Factor (GroupSp (Fin 3) P) G)
    (es : ∀ i, (split i).incl = J.j i) (w : Factor W G)
    (aw : ∀ i g, (split i).proj (w.incl g) = 1)
    {bases : (Split P I →* B) → Prop} {U : Set G}
    (pos : ∃ (σ : Split P I →* B) (b : G), b ∈ U ∧ Continuous σ ∧ bases σ ∧
      ∀ x, η (σ x) = b * inLevi J x * b⁻¹)
    (n : ℕ) (Y : I → Mat P) (units : ∀ i, IsUnit (Y i)) :
    ∃ (f : Standard O I t n →* B) (b : G), b ∈ U ∧ Continuous f ∧ Admissible O t bases n f ∧
      (∀ x, η (f x) = b * (standard O I t n).embed J Y x * b⁻¹) ∧
      ∀ a ∈ w.incl.range, ∀ x, Commute a (η (f x)) := by
  obtain ⟨σ,b,hb,c,base,act⟩ := pos
  refine ⟨σ.comp (splitMap O t n Y),b,hb,c.comp (split_cont O t n Y),
    ⟨σ,base,Y,units,rfl⟩,?_,?_⟩
  · intro x
    rw [MonoidHom.comp_apply,act,embed_eq]
  rintro _ ⟨g,rfl⟩ x
  rw [MonoidHom.comp_apply,act]
  have cm := apart_levi J split es (a := b⁻¹ * w.incl g * b)
    (fun i => by rw [map_mul,map_mul,map_inv,aw,mul_one,inv_mul_cancel]) (splitMap O t n Y x)
  have e := cm.map (MulAut.conj b)
  simpa only [MulAut.conj_apply,mul_inv_cancel_left,← mul_assoc,mul_inv_cancel,
    one_mul,mul_inv_cancel_right] using e

end Depth
end ACSP
