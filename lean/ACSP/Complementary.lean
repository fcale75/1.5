import ACSP.Fiber
import ACSP.Translation
import ACSP.WeilComparison

/-!
# The characteristic in Lemma 4.7

V is the rank-at-most-one representation. Y is its quotient at a nonzero
central character. On Y the action α of the complementary group is
compared with the Weil operators ω on its double cover. The group H
consists of the center and the modulations. The comparison uses
translations, so no finite multiplicity assumption is needed.
-/
namespace ACSP.Shear
open Matrix Frequency Cover

variable {P k G H V Y : Type*} [Field P] [NeZero (2 : P)] [Field k] [IsAlgClosed k]
    [Group G] [Group H] [AddCommGroup V] [Module k V] [AddCommGroup Y] [Module k Y]
    {ψ : P → kˣ} (ρ : G →* V ≃ₗ[k] V) (A : Pairing G ψ)
    (μ : H →* Y ≃ₗ[k] Y) (π : V →ₗ[k] Y) (i : H →* G)

omit [IsAlgClosed k] in
theorem pass_relations (equiv : ∀ h x, π (ρ (i h) x) = μ h (π x)) (χ : H →* kˣ)
    {x y : V} (e : (relations (ρ.comp i) χ).mkQ x = (relations (ρ.comp i) χ).mkQ y) :
    (relations μ χ).mkQ (π x) = (relations μ χ).mkQ (π y) := by
  have sub : relations (ρ.comp i) χ ≤ (relations μ χ).comap π := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨h,v⟩,rfl⟩
    change π (ρ (i h) v - (χ h : k) • v) ∈ relations μ χ
    rw [map_sub,map_smul,equiv]
    exact Submodule.subset_span ⟨(h,π v),rfl⟩
  apply (Submodule.Quotient.eq _).mpr
  rw [← map_sub]
  exact sub ((Submodule.Quotient.eq _).mp e)

variable {E L T : Type*} [Group E] [Group L] [TopologicalSpace E] [TopologicalSpace L]
    [IsTopologicalGroup E] {p : E →* L} {σ : E}

theorem complementary (ℓ : ℕ) [CharP k ℓ]
    (comm : ∀ a b, Commute (ρ a) (ρ b)) (per : LocalPeriods ρ)
    (add : ∀ a b, ψ (a+b) = ψ a * ψ b) (nt : ∃ y, ψ y ≠ 1) (low : Low ρ A)
    (r : Fin 3) {c : P} (nc : c ≠ 0)
    (rows : ∀ j a, ∃ h, i h = A.shear (row r j a))
    (onto : Function.Surjective π) (equiv : ∀ h x, π (ρ (i h) x) = μ h (π x))
    (central : π.ker ≤ relations ρ (A.char (single r r c)))
    (x : V) (freq : Occurs ρ (A.char (single r r c)) x)
    (τ : T → Y ≃ₗ[k] Y)
    (shifts : ∀ χ y, Occurs μ χ y →
      ∃ b, Shift μ ((A.char (single r r c)).comp i) τ χ b)
    (cover : DoubleCover p σ) (α : L →* Y ≃ₗ[k] Y) (ω : E →* Y ≃ₗ[k] Y)
    (sα : ∀ y, IsLocallyConstant (fun h => α h y))
    (sω : ∀ y, IsLocallyConstant (fun g => ω g y))
    (neg : ∀ y, ω σ y = -y)
    (cov : ∀ a b, α (p a) * ω b * (α (p a))⁻¹ = ω (a*b*a⁻¹))
    (S : Set E) (gen : Subgroup.normalClosure (p '' S) = ⊤)
    (upper : ∀ a ∈ S, ∃ B : Mat P, B.IsSymm ∧ B r r = 0 ∧
      ∀ v, α (p a) (π v) = π (ρ (A.shear B) v))
    (intertwine : ∀ a ∈ S, ∀ u, Commute (α (p a) * (ω a)⁻¹) (τ u))
    (at_zero : ∀ a ∈ S, ∀ y : Y,
      let W := relations μ ((A.char (single r r c)).comp i)
      W.mkQ (ω a y) = W.mkQ y) :
    ℓ = 2 ∧ ∀ a, α (p a) = ω a := by
  have cm (a b : H) : Commute (μ a) (μ b) := by
    apply LinearEquiv.ext
    intro y
    obtain ⟨v,rfl⟩ := onto y
    rw [LinearEquiv.mul_apply,LinearEquiv.mul_apply,← equiv,← equiv,← equiv,← equiv,
      ← LinearEquiv.mul_apply,(comm _ _).eq,LinearEquiv.mul_apply]
  have pp : LocalPeriods μ := by
    intro a y
    obtain ⟨v,rfl⟩ := onto y
    obtain ⟨n,hn,fix⟩ := per (i a) v
    exact ⟨n,hn,by rw [← equiv,map_pow,fix]⟩
  have same : ∀ a, α (p a) = ω a := by
    apply comparison α ω cover sα sω cov S gen
    intro a ha
    apply compare_operator μ _ τ cm pp shifts _ _ (intertwine a ha)
    intro y
    obtain ⟨v,rfl⟩ := onto y
    obtain ⟨B,sym,off,act⟩ := upper a ha
    rw [at_zero a ha,act]
    exact pass_relations ρ μ π i equiv _
      (axis ρ A comm per add nt low r nc i rows B sym off v)
  have nz : π x ≠ 0 := fun z => freq ((Submodule.Quotient.mk_eq_zero _).mpr
    (central (LinearMap.mem_ker.mpr z)))
  exact ⟨force_two α ω ℓ same ((cover.ker σ).mpr (Or.inr rfl)) neg _ nz,same⟩

end ACSP.Shear
