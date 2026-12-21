import ACSP.UnitaryPower

/-!
# Roots controlled by the reflection, independently of the subgroup

Suppose a is a product of two involutions with second factor s.
Take the small (2m)-th root b in the span of the powers of a.
Then s b s = b⁻¹, so b² = (b s b⁻¹) s. The image of the first
factor is given by the same continuous formula for every subgroup.
This avoids differentiating a family of embeddings.
-/
namespace ACSP.LocalPower.Product
open Filter Topology Set
noncomputable section

variable {K E G T : Type*} [NontriviallyNormedField K] [NormedAddCommGroup E]
    [NormedSpace K E] (P : Product K E) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalSpace T]

theorem reflected_square {H : Type*} [Group H] {b s : H}
    (inv : s * s = 1) (rev : s * b * s = b⁻¹) : b * s * b⁻¹ = b ^ 2 * s := by
  rw [← rev,pow_two,← mul_assoc,← mul_assoc,mul_assoc b s s,inv,_root_.mul_one]

variable [CharZero K] [CompleteSpace E] [CompleteSpace K] [FiniteDimensional K E]
    {m : ℕ} {X : E} {S : G} {ι : G → T} {σ : E → T}

theorem reflection_root (hm : 0 < m) (hX : P.mul X X = P.one) (invS : S * S = 1)
    (emb : IsInducing ι) (ct : ContinuousAt σ X) (base : σ X = ι S)
    {U : Set G} (hU : U ∈ 𝓝 1) :
    ∀ᶠ z in 𝓝 P.one, ∀ {R H : Type} [Ring R] [Algebra K R] [Group H]
      (Q : P.Unitary R H) (φ : H →* G) (s a : H),
      Q.image s = X → s * s = 1 → s * a * s = a⁻¹ → Q.image a = z →
      φ s = S → (∀ b, σ (Q.image (b * s * b⁻¹)) = ι (φ (b * s * b⁻¹))) →
      ∃ r : H, r ^ m = a ∧ φ r ∈ U := by
  have near : {g : G | g * S ∈ U} ∈ 𝓝 S :=
    (continuous_id.mul continuous_const).continuousAt.preimage_mem_nhds
      (show U ∈ 𝓝 (S * S) by rw [invS]; exact hU)
  rw [emb.nhds_eq_comap,mem_comap] at near
  obtain ⟨D,hD,sub⟩ := near
  let f := fun y => P.mul (P.mul y y) X
  have ft : Tendsto f (𝓝 P.one) (𝓝 X) := by
    have fc : Continuous f :=
      (P.mul.continuous.comp (P.mul.continuous.clm_apply continuous_id)).clm_apply
        continuous_const
    have fe : f P.one = X := by unfold f; rw [P.one_mul,P.one_mul]
    simpa only [fe] using fc.tendsto P.one
  have close : (σ ∘ f) ⁻¹' D ∈ 𝓝 P.one := (ct.tendsto.comp ft) (base.symm ▸ hD)
  filter_upwards [P.unitary_root (Nat.mul_pos (by decide : 0 < 2) hm) hX close] with z hz
  intro R H _ _ _ Q φ s a hs inv rev ha eq compat
  obtain ⟨b,pb,sb,nb⟩ := hz Q s a hs inv rev ha
  refine ⟨b ^ 2,(pow_mul b 2 m).symm.trans pb,?_⟩
  have good : φ (b * s * b⁻¹) * S ∈ U := by
    apply sub
    change ι (φ (b * s * b⁻¹)) ∈ D
    rw [← compat,reflected_square inv sb,pow_two,Unitary.image,map_mul Q.rep,map_mul Q.rep,
      Q.mul,Q.mul,show Q.ι (Q.rep s) = X from hs]
    exact nb
  rw [reflected_square inv sb,map_mul,eq,mul_assoc,invS,_root_.mul_one] at good
  exact good

end
end ACSP.LocalPower.Product
