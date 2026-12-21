import ACSP.ResidualSpace
import ACSP.ResidueDual

/-!
# Transport of a space of functions by conjugation and Frobenius
-/
namespace ACSP.Balls
open ClassSet Weil
noncomputable section
variable {T K k : Type} [Group T] [Group K] [Field k]

def twist (θ : T ≃* T) (α γ : k →+* k) [RingHomInvPair α γ] [RingHomInvPair γ α] :
    (T → k) ≃ₛₗ[α] (T → k) where
  toFun b t := α (b (θ t))
  invFun b t := γ (b (θ.symm t))
  left_inv b := by funext t; simp only [θ.apply_symm_apply,RingHomInvPair.comp_apply_eq]
  right_inv b := by funext t; simp only [θ.symm_apply_apply,RingHomInvPair.comp_apply_eq]
  map_add' b c := by ext t; exact map_add α _ _
  map_smul' a b := by ext t; exact map_mul α _ _

variable (θ : T ≃* T) (α γ : k →+* k) [RingHomInvPair α γ] [RingHomInvPair γ α]
    {W : Submodule k (T → k)} {j : K →* T}

theorem twist_translation (b : T → k) (h : T) :
    twist θ α γ (right k (θ h) b) = right k h (twist θ α γ b) := by
  ext t
  change α (b (θ t * θ h)) = α (b (θ (t*h)))
  rw [map_mul]

theorem twist_functions [TopologicalSpace T] [IsTopologicalGroup T] {Δ : Subgroup T}
    (ct : Continuous θ) (rat : ∀ δ ∈ Δ, θ δ ∈ Δ) (le : W ≤ functions k Δ) :
    W.map (twist θ α γ).toLinearMap ≤ functions k Δ := by
  rintro _ ⟨b,hb,rfl⟩
  refine ⟨((le hb).1.comp_continuous ct).comp α,?_⟩
  intro δ h t
  change α (b (θ (δ*t))) = α (b (θ t))
  rw [map_mul,(le hb).2 _ (rat _ h)]

theorem SimpleSpace.twisted (H : SimpleSpace (action k j) W) (u : K ≃* K)
    (comm : ∀ g, θ (j g) = j (u g)) :
    SimpleSpace (action k j) (W.map (twist θ α γ).toLinearMap) := by
  let e := twist θ α γ
  have eq (g : K) (b : T → k) : e (action k j (u g) b) = action k j g (e b) := by
    change e (right k (j (u g)) b) = right k (j g) (e b)
    rw [← comm]
    exact twist_translation θ α γ b _
  have := H.finite
  refine ⟨Module.Finite.of_surjective (e.toLinearMap.submoduleMap W)
    (e.toLinearMap.submoduleMap_surjective W),?_,Submodule.map_ne_bot_iff.mpr H.ne,?_,?_⟩
  · rintro g _ ⟨b,hb,rfl⟩
    exact ⟨_,H.stable (u g) b hb,eq g b⟩
  · rintro _ ⟨b,hb,rfl⟩ ne
    have nb : b ≠ 0 := fun h => ne (by rw [h,map_zero])
    obtain ⟨t,s,nes⟩ := H.varies b hb nb
    refine ⟨θ.symm t,θ.symm s,?_⟩
    change α (b (θ (θ.symm t))) ≠ α (b (θ (θ.symm s)))
    rw [θ.apply_symm_apply,θ.apply_symm_apply]
    exact α.injective.ne nes
  · intro L sub st nz
    let A := L.comap e.toLinearMap
    have al : A ≤ W := by
      intro b hb
      obtain ⟨c,hc,he⟩ := sub (show e b ∈ L from hb)
      exact e.injective he ▸ hc
    have sa : Stable (action k j) A := by
      intro h b hb
      obtain ⟨g,rfl⟩ := u.surjective h
      change e (action k j (u g) b) ∈ L
      rw [eq]
      exact st g _ hb
    have nzA : A ≠ ⊥ := by
      intro zero
      obtain ⟨b,hb,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
      obtain ⟨x,rfl⟩ := e.surjective b
      have h : x ∈ A := hb
      rw [zero,Submodule.mem_bot] at h
      exact ne (by rw [h,map_zero])
    exact le_antisymm sub (Submodule.map_le_iff_le_comap.mpr (H.simple A al sa nzA).ge)

end
end ACSP.Balls
