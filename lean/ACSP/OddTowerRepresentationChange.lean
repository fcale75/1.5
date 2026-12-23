import ACSP.OddTowerAllBases
import ACSP.RationalCoordinates
import ACSP.Restriction

/-! Pullback on characters modulo invariants for an isomorphism of
arithmetic completions over the same adelic group. -/
namespace ACSP.Arithmetic
open Kernel Detection
noncomputable section
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
variable {E D G k : Type} [Group E] [Group D] [Group G] [Field k]
    [TopologicalSpace E] [TopologicalSpace D] [IsTopologicalGroup E] [IsTopologicalGroup D]
    {π : E →* G} {δ : D →* G}
set_option maxHeartbeats 2000000

theorem characterChange (e : D ≃ₜ* E) (h : ∀ x, π (e x) = δ x)
    (onto : Function.Surjective π) (onto' : Function.Surjective δ) :
    ∃ f : X D δ.ker k →ₗ[k] X E π.ker k, Function.Injective f ∧
      ∀ g x, f (Kernel.adelic k onto' (ker_inner δ) g x) = Kernel.adelic k onto (ker_inner π) g (f x) := by
  have a : ∀ d, π (e.toMonoidHom d) = MonoidHom.id G (δ d) := h
  have b : ∀ y, δ (e.symm.toMonoidHom y) = MonoidHom.id G (π y) := by
    intro y
    change δ (e.symm y) = π y
    rw [← h,ContinuousMulEquiv.apply_symm_apply]
  let f := restrictX k (φ := e.symm.toMonoidHom) e.symm.continuous b
  let g := restrictX k (φ := e.toMonoidHom) e.continuous a
  have inv : Function.LeftInverse g f := by
    intro x
    obtain ⟨u,rfl⟩ := (invariants D δ.ker k).mkQ_surjective x
    apply congrArg (invariants D δ.ker k).mkQ
    apply Subtype.ext
    funext d
    apply congrArg u.val
    exact Subtype.ext (e.symm_apply_apply d.val)
  refine ⟨f,inv.injective,?_⟩
  intro z x
  obtain ⟨y,rfl⟩ := onto z
  obtain ⟨u,rfl⟩ := (invariants D δ.ker k).mkQ_surjective x
  conv => lhs; rw [← show δ (e.symm y) = π y from b y,adelic_apply]
  rw [adelic_apply]
  exact congrArg (invariants E π.ker k).mkQ
    (restriction_action (φ := e.symm.toMonoidHom) e.symm.continuous b y u)

theorem change_tensor {J Y L : Type} [Group L] [AddCommGroup Y] [Module k Y]
    (e : D ≃ₜ* E) (h : ∀ x, π (e x) = δ x)
    (onto : Function.Surjective π) (onto' : Function.Surjective δ)
    (i : L →* G) (ω : J → L →* Y ≃ₗ[k] Y)
    (old : Weil.tensorEmbedding ((Kernel.adelic k onto (ker_inner π)).comp i) ω) :
    Weil.tensorEmbedding ((Kernel.adelic k onto' (ker_inner δ)).comp i) ω := by
  obtain ⟨f,inj,eq⟩ := characterChange (k := k) e h onto onto'
  obtain ⟨M,T,faith,act⟩ := old
  refine ⟨M,T.comp f,faith.comp inj,?_⟩
  intro g x j
  simp only [LinearMap.comp_apply,MonoidHom.comp_apply,eq]
  exact act g (f x) j

end
end ACSP.Arithmetic
